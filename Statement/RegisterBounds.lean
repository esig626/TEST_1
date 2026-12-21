import Statement
import Statement.WorkState

/-! Arithmetic invariants for the materialized optimizer register. -/
set_option autoImplicit false

namespace MinimaxTesting.Work.Register
open MW MW.GainInt
variable {M Q t : ℕ} {u : Register M}

def totalWeight (u : Register M) : ℕ := ∑ i, u.weights.get i

def factor (M Q : ℕ) := 2 * M^2 * Q^4

/-- Bounds after exactly t completed advances. -/
structure Safe (Q t : ℕ) (u : Register M) : Prop where
  pos : 0 < totalWeight u
  weight : totalWeight u ≤ M * factor M Q ^ t
  positive : 0 < u.den
  denom : u.den ≤ factor M Q ^ (t * (t+1) / 2)
  numer : u.num ≤ t * M * Q * u.den

theorem safe_init (hM : 0 < M) (Q : ℕ) : Safe Q 0 (init M) := by
  have h : totalWeight (init M) = M := by
    simp [totalWeight, init, ofFn_read]
  constructor
  · exact hM.trans_eq h.symm
  · simp [h]
  · exact Nat.zero_lt_one
  · simp [init]
  · exact Nat.zero_le _

theorem get_le (u : Register M) (i : Fin M) : u.weights.get i ≤ totalWeight u :=
  Finset.single_le_sum (f := u.weights.get) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Per-stage bounds are uniform over the next vector. -/
theorem stage (hM : 0 < M) (hQ : 0 < Q) (hu : Safe Q t u) (b : Vector ℕ M) :
    let a := u.weights.get
    let d := totalWeight u
    let D := d * M * Q^2
    let v := advance Q u b
    (∀ i, numerator Q d a b.get i ≤ M^2 * Q^3) ∧
      score Q d a b.get ≤ M * Q * D ∧
      D ≤ factor M Q ^ (t+1) ∧
      0 < totalWeight v ∧ totalWeight v ≤ d * factor M Q := by
  intro a d D v
  have hd : 0 < d := hu.pos
  have hd' : (d:ℝ) ≠ 0 := by positivity
  let w : Weights M :=
    ⟨fun i => (a i:ℝ) / d, fun _ => by positivity, by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_self hd'⟩
  have ha (i : Fin M) : (a i:ℝ) = d * w.val i := (mul_div_cancel₀ _ hd').symm
  let z : Fin M → ℝ := fun i => b.get i
  have hb (i : Fin M) : (b.get i:ℝ) = (↑(1:ℕ):ℝ) * z i := by simp [z]
  obtain ⟨hn, _, hp, hw, _⟩ := transition hM hQ a b.get w z
    (fun _ => Nat.cast_nonneg _) hd Nat.zero_lt_one ha hb
  have he : totalWeight v = ∑ i, update Q d a b.get i := by
    simp only [totalWeight, v, advance, ofFn_read]
    rfl
  rw [he]
  refine ⟨hn, ?_, ?_, hp, hw⟩
  · calc
      score Q d a b.get ≤ ∑ i, a i * (M^2 * Q^3) :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hn i)
      _ = d * (M^2 * Q^3) := by rw [← Finset.sum_mul]; rfl
      _ = M * Q * D := by unfold D; ring
  · calc
      D ≤ M * factor M Q ^ t * M * Q^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu.weight)
      _ = factor M Q ^ t * (M^2 * Q^2) := by ring
      _ ≤ factor M Q ^ t * factor M Q := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (by omega : M^2 ≤ 2 * M^2) (Nat.pow_le_pow_right hQ (by decide)))
      _ = _ := (pow_succ _ _).symm

theorem safe_advance (hM : 0 < M) (hQ : 0 < Q) (hu : Safe Q t u) (b : Vector ℕ M) :
    Safe Q (t+1) (advance Q u b) := by
  obtain ⟨_, hs, hD, hp, hw⟩ := stage hM hQ hu b
  let D := totalWeight u * M * Q^2
  let c := score Q (totalWeight u) u.weights.get b.get
  refine ⟨hp, hw.trans ?_, Nat.mul_pos hu.positive
    (Nat.mul_pos (Nat.mul_pos hu.pos hM) (pow_pos hQ 2)), ?_, ?_⟩
  · rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hu.weight
  · have h : (t+1) * (t+1+1) / 2 = t * (t+1) / 2 + (t+1) := by
      rw [show (t+1) * (t+1+1) = t * (t+1) + (t+1)*2 by ring]
      omega
    rw [h, pow_add]
    exact Nat.mul_le_mul hu.denom hD
  · change u.num * D + u.den * c ≤ (t+1) * M * Q * (u.den * D)
    calc
      _ ≤ t * M * Q * u.den * D + u.den * (M * Q * D) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hu.numer) (Nat.mul_le_mul_left _ hs)
      _ = _ := by ring

/-- Complete or interrupted computation with arbitrary vectors at successful steps. -/
def steps (Q : ℕ) (b : ℕ → Vector ℕ M) : ℕ → Register M
  | 0 => init M
  | t+1 => advance Q (steps Q b t) (b t)

theorem safe_steps (hM : 0 < M) (hQ : 0 < Q) (b : ℕ → Vector ℕ M) (t : ℕ) :
    Safe Q t (steps Q b t) := by
  induction t with
  | zero => exact safe_init hM Q
  | succ _ ih => exact safe_advance hM hQ ih _

end MinimaxTesting.Work.Register
