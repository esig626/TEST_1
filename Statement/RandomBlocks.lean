import Statement

/-! Capped rejection sampling from a finite tape of independent fair bits. -/
set_option autoImplicit false
namespace MinimaxTesting.Random
open Finset

abbrev Tape (b R : ℕ) := Fin R → Fin b → Fin 2

theorem tape_size (b R : ℕ) : Fintype.card (Tape b R) = 2^(R*b) := by
  simp [Tape, Nat.mul_comm R b, pow_mul]

theorem width {T : ℕ} (hT : 0 < T) :
    T ≤ 2^(Nat.clog 2 T) ∧ 2^(Nat.clog 2 T) < 2*T := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  by_cases h : T = 1
  · simp [h]
  have h1 : 1 < T := by omega
  have hp := Nat.pow_pred_clog_lt_self 2 h1
  rw [Nat.pred_eq_sub_one] at hp
  have he := Nat.sub_add_cancel (Nat.clog_pos (show 1 < 2 by decide) h1)
  calc
    _ = 2^(Nat.clog 2 T - 1 + 1) := by rw [he]
    _ < _ := by rw [pow_succ]; omega

/-- First accepted block and the number of blocks tested. The whole tape is
equiprobable, including unused bits after an early return. -/
def draw (T b : ℕ) : (R : ℕ) → Tape b R → Option ℕ × ℕ
  | 0, _ => (none, 0)
  | R+1, x =>
    let a := (finFunctionFinEquiv (x 0)).val
    if a < T then (some a, 1) else
      let s := draw T b R (fun i => x i.succ)
      (s.1, s.2 + 1)

theorem draw_spec (T b R : ℕ) (x : Tape b R) :
    let s := draw T b R x
    s.2 ≤ R ∧ s.2 * b ≤ R*b ∧ (s.1 = none → s.2 = R) ∧
    ∀ t, s.1 = some t → t < T := by
  induction R with
  | zero => simp [draw]
  | succ R ih =>
    simp only [draw]
    split
    · rename_i ha
      refine ⟨by omega, Nat.mul_le_mul_right _ (by omega), by simp, ?_⟩
      exact fun t ht => (Option.some.inj ht) ▸ ha
    · obtain ⟨h,_,hf,ht⟩ := ih (fun i => x i.succ)
      exact ⟨Nat.succ_le_succ h, Nat.mul_le_mul_right _ (Nat.succ_le_succ h),
        fun e => congrArg Nat.succ (hf e), ht⟩

/-- Number of tapes per accepted value, which we need only for the proof. -/
def copies (T b : ℕ) : ℕ → ℕ
  | 0 => 0
  | R+1 => 2^(R*b) + (2^b-T) * copies T b R

theorem copies_pos (T b : ℕ) {R : ℕ} (hR : 0 < R) : 0 < copies T b R := by
  cases R with
  | zero => omega
  | succ R => rw [copies]; positivity

/-- Split a block into the accepted prefix and the rejected suffix. -/
private theorem block_sum {T b : ℕ} (h : T ≤ 2^b) (f : ℕ → ℕ) (r : ℕ) :
    (∑ y : Fin b → Fin 2, let a := (finFunctionFinEquiv y).val
      if a < T then f a else r) =
      (∑ j ∈ range T, f j) + (2^b-T) * r := by
  let g := fun j => if j < T then f j else r
  calc
    _ = ∑ j : Fin (2^b), g j.val := finFunctionFinEquiv.sum_comp (fun j => g j.val)
    _ = ∑ j ∈ range (2^b), g j := Fin.sum_univ_eq_sum_range g _
    _ = _ := by
      conv_lhs => rw [← Nat.add_sub_of_le h, sum_range_add]
      congr 1
      · exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
      · simp [g]

/-- Count all tapes, separately accounting for failure. Indicators recover the
cardinality of any event on the output. -/
theorem draw_sum {T b : ℕ} (h : T ≤ 2^b) (R : ℕ) (f : Option ℕ → ℕ) :
    (∑ x : Tape b R, f (draw T b R x).1) =
    (2^b-T)^R * f none + copies T b R * ∑ t ∈ range T, f (some t) := by
  induction R with
  | zero => simp [draw, copies, Tape]
  | succ R ih =>
    let e : (Fin b → Fin 2) × Tape b R ≃ Tape b (R+1) :=
      Fin.consEquiv (fun _ => Fin b → Fin 2)
    rw [← e.sum_comp (fun x => f (draw T b (R+1) x).1), Fintype.sum_prod_type, sum_comm]
    have one (x : Tape b R) :
        (∑ y : Fin b → Fin 2, f (draw T b (R+1) (e (y,x))).1) =
          (∑ t ∈ range T, f (some t)) + (2^b-T) * f (draw T b R x).1 := by
      rw [← block_sum h (fun t => f (some t))]
      refine sum_congr rfl fun y _ => ?_
      change f (draw T b (R+1) (Fin.cons y x)).1 = _
      simp only [draw, Fin.cons_zero, Fin.cons_succ]
      split <;> rfl
    simp_rw [one]
    rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_univ, tape_size, smul_eq_mul,
      copies, pow_succ]
    ring

theorem draw_partition {T b : ℕ} (h : T ≤ 2^b) (R : ℕ) :
    2^(R*b) = (2^b-T)^R + copies T b R * T := by
  simpa only [sum_const, card_univ, tape_size, smul_eq_mul, mul_one, card_range] using draw_sum h R (fun _ => 1)

/-- The rejection count divided by the tape size is at most `2^(-R)`. -/
theorem rejection_bound {T b : ℕ} (h : 2^b ≤ 2*T) (R : ℕ) :
    2^R * (2^b - T)^R ≤ 2^(R*b) := by
  rw [← mul_pow, Nat.mul_comm R b, pow_mul]
  have hb := Nat.zero_le (2^b)
  exact Nat.pow_le_pow_left (by omega) _

end MinimaxTesting.Random
