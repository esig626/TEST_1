import Statement
import Statement.DensityBounds

/-! One common scalar quantizer for all coordinates of a likelihood vector. -/
set_option autoImplicit false
namespace MinimaxTesting.Power
noncomputable section

def grid (β : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => if t ≤ x then t else 0
  | d+1, t, x => if t ≤ x then t else grid β d (t*β) x

theorem grid_measurable (β : ℝ) (d : ℕ) (t : ℝ) : Measurable (grid β d t) := by
  induction d generalizing t with
  | zero =>
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  | succ d ih =>
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const (ih (t*β))

theorem grid_finite (β : ℝ) (d : ℕ) (t x : ℝ) :
    grid β d t x = 0 ∨ ∃ k : ℕ, k ≤ d ∧ grid β d t x = t * β^k := by
  induction d generalizing t with
  | zero => by_cases h : t ≤ x <;> simp [grid,h]
  | succ d ih =>
    rw [grid]
    split
    · exact Or.inr ⟨0, Nat.zero_le _, by simp⟩
    rcases ih (t*β) with he|⟨k,hk,he⟩
    · exact Or.inl he
    · exact Or.inr ⟨k+1, Nat.succ_le_succ hk, by rw [he,pow_succ]; ring⟩

theorem grid_bounds {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hs : β*x ≤ t) :
    grid β d t x ∈ Set.Icc (0 : ℝ) x ∧ (β*x ≤ grid β d t x ∨ x ≤ t * β^d) := by
  induction d generalizing t with
  | zero =>
    by_cases h : t ≤ x
    · simp [grid,h,ht,hs]
    · simp [grid,h,hx,le_of_not_ge h]
  | succ d ih =>
    rw [grid]
    split
    · next h => exact ⟨⟨ht,h⟩, Or.inl hs⟩
    next h =>
      have hh := ih (mul_nonneg ht hβ.1) (by
        rw [mul_comm β]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hβ.1)
      rw [pow_succ, show t * (β^d*β) = t*β*β^d by ring]
      exact hh

theorem grid_products {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (d : ℕ) {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) t) :
    let y := ∏ i, grid β d t (x i)
    y ∈ Set.Icc (0 : ℝ) (∏ i, x i) ∧ β^n * (∏ i, x i) ≤ y + β^d * t^n := by
  have hh (i) := grid_bounds hβ d ht (hx i).1
    ((mul_le_of_le_one_left (hx i).1 hβ.2).trans (hx i).2)
  have h0 := Finset.prod_nonneg (s := Finset.univ) (fun i _ => (hh i).1.1)
  refine ⟨⟨h0, Finset.prod_le_prod₀ (fun i _ => (hh i).1.1) (fun i _ => (hh i).1.2)⟩, ?_⟩
  have hp := hβ.1
  by_cases ha : ∀ i, β * x i ≤ grid β d t (x i)
  · have hu := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg hp (hx i).1) (fun i _ => ha i)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hu
    exact le_add_of_le_of_nonneg hu (by positivity)
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have hs := (hh i).2.resolve_left hi.not_ge
  have hg : (∏ j, x j) ≤ β^d * t^n := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ.erase i)
      (fun j _ => (hx j).1) (fun j _ => (hx j).2)
    have he : t^n = t * ∏ _j ∈ Finset.univ.erase i, t := by
      rw [Finset.mul_prod_erase _ (fun _ : Fin n => t) (Finset.mem_univ i),
        Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [← Finset.mul_prod_erase _ x (Finset.mem_univ i), he,
      ← mul_assoc, mul_comm (β^d) t]
    exact mul_le_mul hs h (Finset.prod_nonneg fun j _ => (hx j).1) (by positivity)
  exact le_add_of_nonneg_of_le h0 ((mul_le_of_le_one_left
    (Finset.prod_nonneg fun j _ => (hx j).1) (pow_le_one₀ hp hβ.2)).trans hg)

end
end MinimaxTesting.Power
