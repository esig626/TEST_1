import Statement
import Statement.IntervalRow

/-! Padded selection for short integer rows. Unlike an alphabet row,
these rows can use a sum over all preceding indices for each prefix. -/
set_option autoImplicit false
namespace MinimaxTesting.Interval
open Tapes
variable {C B R D : ℕ} {ι : Type}

/-- Sample an explicitly indexed integer row with the common tape width. -/
def pick (w : Fin C → ℕ) (x : Random.Tape B R) : Option (Fin C) :=
  let q := Random.accumulated w
  let b := Nat.clog 2 (q C)
  if h : b ≤ B then index C (Random.sample C q b R (cut h x)).value else none

def select (e : Fin C ≃ ι) (w : ι → ℕ) (x : Random.Tape B R) : Option ι :=
  (pick (fun i => w (e i)) x).map e

noncomputable section

theorem pick_spec (w : Fin C → ℕ) (f : Fin C → ℝ) (z : ℝ)
    (hd : 0 < D) (hw : ∀ i, (w i:ℝ) = D * f i)
    (hz : ∑ i, f i = z) (hp : 0 < z) (hb : (D:ℝ) * z ≤ ↑(2^B:ℕ)) (R : ℕ) :
    (∀ x : Random.Tape B R, ∀ i, pick w x = some i → 0 < f i) ∧
    ∀ F : Fin C → ℝ, mean (fun x : Random.Tape B R => reward F (pick w x)) =
      Cap.retain R D z * ∑ i, (f i / z) * F i := by
  let q := Random.accumulated w
  have hq : Random.IsPrefix w q := Random.accumulated_spec w
  have ht : (q C:ℝ) = D * z := by
    rw [hq.total, Nat.cast_sum, ← hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hw i
  have hpos : 0 < q C := by
    rw [← Nat.cast_pos (α := ℝ), ht]
    positivity
  have hle : Nat.clog 2 (q C) ≤ B :=
    Nat.clog_le_of_le_pow (by exact_mod_cast ht.trans_le hb)
  let a : Row B C := ⟨w, q, Nat.clog 2 (q C), hq, hpos, hle⟩
  have he (x : Random.Tape B R) : pick w x = index C (a.call x).value := by
    simp only [pick, show Random.accumulated w = q from rfl, dite_eq_left hle]
    rfl
  constructor
  · intro x i hi
    rw [he] at hi
    rcases (call_spec a x).2 with ⟨_,h⟩ | ⟨j,_,h,hj⟩
    · simp [h] at hi
    rw [hi] at h
    obtain rfl := Option.some.inj h
    have hr : (0:ℝ) < w i := by exact_mod_cast (show 0 < w i from hj)
    rw [hw] at hr
    exact pos_of_mul_pos_right hr (by positivity)
  · intro F
    simp_rw [he]
    rw [row_mean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Cap.retain_weight hq hpos R D f z ht hw i]

theorem select_spec [Fintype ι] (e : Fin C ≃ ι) (w : ι → ℕ) (f : ι → ℝ) (z : ℝ)
    (hd : 0 < D) (hw : ∀ i, (w i:ℝ) = D * f i)
    (hz : ∑ i, f i = z) (hp : 0 < z) (hb : (D:ℝ) * z ≤ ↑(2^B:ℕ)) (R : ℕ) :
    (∀ x : Random.Tape B R, ∀ i, select e w x = some i → 0 < f i) ∧
    ∀ F : ι → ℝ, mean (fun x : Random.Tape B R => reward F (select e w x)) =
      Cap.retain R D z * ∑ i, (f i / z) * F i := by
  obtain ⟨ha,hm⟩ := pick_spec (fun i => w (e i)) (fun i => f (e i)) z hd
    (fun i => hw (e i)) ((e.sum_comp f).trans hz) hp hb R
  constructor
  · intro x i hi
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ha x j hj
  · intro F
    have he (y : Option (Fin C)) : reward F (y.map e) = reward (fun i => F (e i)) y := by
      cases y <;> rfl
    simp_rw [select, he]
    rw [hm, ← e.sum_comp (fun i => (f i / z) * F i)]

end
end MinimaxTesting.Interval
