import Statement
import Statement.ConvolutionPrefix

/-! Integer numerators of corrected cumulative probabilities. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
open Convolution
noncomputable section

/-- The scaled mass is a natural number. Zero masses are allowed. -/
def Scaled (D : ℕ) (x : ℝ) : Prop := ∃ k : ℕ, (k : ℝ) = (D : ℝ) * x

variable {C D E s : ℕ} {x y : ℝ}

theorem Scaled.zero (D : ℕ) : Scaled D 0 := ⟨0, by simp⟩

theorem Scaled.nat (k : ℕ) : Scaled 1 (k : ℝ) := ⟨k, by simp⟩

theorem Scaled.mul (hx : Scaled D x) (hy : Scaled E y) : Scaled (D*E) (x*y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i*j, by rw [Nat.cast_mul,hi,hj,Nat.cast_mul,mul_mul_mul_comm]⟩

theorem Scaled.sub (hx : Scaled D x) (hy : Scaled D y) (h : y ≤ x) : Scaled D (x-y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hji : j ≤ i := by
    have ht : (j:ℝ) ≤ i := by rw [hi,hj]; exact mul_le_mul_of_nonneg_left h (by positivity)
    exact_mod_cast ht
  exact ⟨i-j, by rw [Nat.cast_sub hji,hi,hj,mul_sub]⟩

theorem Scaled.sum {α : Type} (S : Finset α) {f : α → ℝ}
    (h : ∀ i, Scaled D (f i)) : Scaled D (∑ i ∈ S, f i) := by
  choose w hw using h
  exact ⟨∑ i ∈ S, w i, by simp only [Nat.cast_sum,hw,Finset.mul_sum]⟩

theorem Scaled.bound (hx : Scaled D x) {B : ℕ} (h : x ≤ (B : ℝ)) :
    ∃ k : ℕ, (k : ℝ) = (D : ℝ) * x ∧ k ≤ D*B := by
  obtain ⟨i,hi⟩ := hx
  have ht : (i:ℝ) ≤ D * (B:ℝ) := by rw [hi]; exact mul_le_mul_of_nonneg_left h (by positivity)
  exact ⟨i,hi,by exact_mod_cast ht⟩

/-- Convert a whole categorical row to integer weights, preserving the ratios
even at zero total (using real zero division there). -/
theorem row {α : Type} (S : Finset α) {f : α → ℝ} (hD : 0 < D)
    (h : ∀ i, Scaled D (f i)) {B : ℕ} (hb : (∑ i ∈ S, f i) ≤ (B : ℝ)) :
    ∃ w : α → ℕ, (∀ i, (w i : ℝ) = D * f i) ∧
      (∑ i ∈ S, w i) ≤ D*B ∧
      (0 < ∑ i ∈ S, w i ↔ 0 < ∑ i ∈ S, f i) ∧
      ∀ i, (w i : ℝ) / (∑ j ∈ S, w j : ℕ) = f i / (∑ j ∈ S, f j) := by
  choose w hw using h
  have ht : ((∑ i ∈ S, w i : ℕ) : ℝ) = D * (∑ i ∈ S, f i) := by
    simp only [Nat.cast_sum,hw,Finset.mul_sum]
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  refine ⟨w,hw,?_,?_,fun i => ?_⟩
  · have hi := ht.le.trans (mul_le_mul_of_nonneg_left hb hd.le)
    exact_mod_cast hi
  · rw [← Nat.cast_pos (α := ℝ), ht, mul_pos_iff_of_pos_left hd]
  · rw [hw i, ht, mul_div_mul_left _ _ hd.ne']

def denom (s C : ℕ) : ℕ := 2^s+2*C

theorem denom_pos (s C : ℕ) : 0 < denom s C := by unfold denom; positivity

def Dyadic (s C : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ j ≤ C, ∃ A : ℕ, A ≤ 2^s ∧ a j = (A:ℝ) / 2^s

theorem delta_nonneg (s : ℕ) : 0 ≤ (1/2:ℝ)^s := by positivity

variable {a : ℕ → ℝ}

theorem endpoint_eq {A j : ℕ} (ha : a j = (A:ℝ) / 2^s) :
    ((A+2*j : ℕ) : ℝ) = (denom s C : ℝ) * Prefix.endpoint C ((1/2:ℝ)^s) a j := by
  rw [Prefix.endpoint, ha, div_pow, one_pow, denom]
  push_cast
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  field_simp

theorem endpoint_scaled (h : Dyadic s C a) {j : ℕ} (hj : j ≤ C) :
    Scaled (denom s C) (Prefix.endpoint C ((1/2:ℝ)^s) a j) := by
  obtain ⟨A,_,ha⟩ := h j hj
  exact ⟨A+2*j, endpoint_eq ha⟩

theorem law_scaled (w : Weights C) (ha : Prefix.close w ((1/2:ℝ)^s) a)
    (h : Dyadic s C a) (i : Fin C) :
    Scaled (denom s C) ((Prefix.law w (delta_nonneg s) ha).val i) :=
  (endpoint_scaled h (show i.val+1 ≤ C from i.isLt)).sub
    (endpoint_scaled h i.isLt.le) (sub_nonneg.mp (Prefix.mass_bounds w (delta_nonneg s) ha i).1)

end
end MinimaxTesting.Counts
