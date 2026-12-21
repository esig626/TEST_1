import Statement
import Statement.CountsTable
import Statement.RandomLookup

/-! Integer cumulative queries for conditional letter selection. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
open MinimaxTesting.Convolution
noncomputable section

variable {C D s d : ℕ} {a : ℕ → ℝ}

theorem Scaled.floor_eq {x : ℝ} (hx : Scaled D x) :
    (⌊(D:ℝ)*x⌋₊ : ℝ) = D*x := by
  obtain ⟨k,hk⟩ := hx
  rw [← hk, Nat.floor_natCast]

/-- Recover the integer reply and add the cumulative correction. -/
def numerator (s : ℕ) (a : ℕ → ℝ) (j : ℕ) := ⌊(2:ℝ)^s * a j⌋₊ + 2*j

/-- The prefix for a bin occupying the half-open interval [l,r). -/
def binPrefix (s : ℕ) (a : ℕ → ℝ) (l r j : ℕ) :=
  numerator s a (min r (max l j)) - numerator s a l

theorem numerator_eq (h : Dyadic s C a) {j : ℕ} (hj : j ≤ C) :
    (numerator s a j : ℝ) = denom s C * Prefix.endpoint C ((1/2:ℝ)^s) a j ∧
      numerator s a j ≤ denom s C := by
  obtain ⟨A,hA,ha⟩ := h j hj
  have he : numerator s a j = A+2*j := by
    rw [numerator, ha, mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]
  rw [he]
  exact ⟨endpoint_eq ha,Nat.add_le_add hA (Nat.mul_le_mul_left _ hj)⟩

theorem numerator_prefix (w : Weights C) (ha : Prefix.close w ((1/2:ℝ)^s) a)
    (h : Dyadic s C a) :
    let v := Prefix.law w (delta_nonneg s) ha
    Random.IsPrefix (fun i => ⌊(denom s C:ℝ)*v.val i⌋₊) (numerator s a) := by
  refine ⟨by simp [numerator,ha.1],fun i => ?_⟩
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,(numerator_eq h (show i.val+1 ≤ C from i.isLt)).1,
    (numerator_eq h i.isLt.le).1,(law_scaled w ha h i).floor_eq]
  change _ = _ + _ * (Prefix.endpoint C _ a (i.val+1) - Prefix.endpoint C _ a i.val)
  ring

theorem interval (w : Weights C) (ha : Prefix.close w ((1/2:ℝ)^s) a)
    (h : Dyadic s C a) (c : Fin C → Option (Bin d)) (k : Bin d) {l r : ℕ}
    (hl : l ≤ r) (hr : r ≤ C) (hc : ∀ i, c i = some k ↔ l ≤ i.val ∧ i.val < r) :
    let v := Prefix.law w (delta_nonneg s) ha
    let D := denom s C
    let u := fun i => ⌊(D:ℝ)*part v c k i⌋₊
    let q := binPrefix s a l r
    Random.IsPrefix u q ∧ (q C:ℝ) = D * grouped v c k ∧
      (∀ i, (u i:ℝ) = D * part v c k i) ∧ q C ≤ D := by
  intro v D u q
  have hfull := numerator_prefix w ha h
  have hu (i : Fin C) : (u i:ℝ) = D * part v c k i :=
    (part_scaled (law_scaled w ha h) c k i).floor_eq
  have hq : Random.IsPrefix u q := by
    refine ⟨by simp [q,binPrefix,min_eq_right hl],fun i => ?_⟩
    by_cases hw : l ≤ i.val ∧ i.val < r
    · have hu' : u i = ⌊(denom s C:ℝ) * v.val i⌋₊ := by
        simp [u,D,part,hc,hw]
      have hn := hfull.mono hw.1 i.isLt.le
      rw [hu']
      unfold q binPrefix
      rw [max_eq_right hw.1, min_eq_right hw.2.le, max_eq_right (by omega : l ≤ i.val+1),
        min_eq_right hw.2, hfull.step i]
      unfold v
      omega
    · have hu' : u i = 0 := by
        simp [u,part,hc,hw]
      have he : min r (max l (i.val+1)) = min r (max l i.val) := by omega
      simp [q,binPrefix,he,hu']
  refine ⟨hq,?_,hu,?_⟩
  · rw [hq.total,Nat.cast_sum,grouped,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hu i
  · have hle := (numerator_eq h hr).2
    unfold q binPrefix
    rw [min_eq_left (by omega : r ≤ max l C)]
    exact (Nat.sub_le _ _).trans hle

/-- A T18 lookup can be restricted from C slots to the L contiguous
letters of the selected bin, with the original total and an offset l. -/
theorem shorten {l L : ℕ} {u : Fin C → ℕ} (hr : l+L ≤ C)
    (hq : Random.IsPrefix u (binPrefix s a l (l+L))) :
    let q := fun j => numerator s a (l+j) - numerator s a l
    let index := fun i : Fin L => (⟨l+i.val, by omega⟩ : Fin C)
    Random.IsPrefix (fun i => u (index i)) q ∧ q L = binPrefix s a l (l+L) C := by
  intro q index
  have he (j : ℕ) (hj : j ≤ L) : binPrefix s a l (l+L) (l+j) = q j := by
    unfold binPrefix q
    rw [max_eq_right (Nat.le_add_right _ _), min_eq_right (Nat.add_le_add_left hj _)]
  refine ⟨⟨by simp [q],fun i => ?_⟩,?_⟩
  · rw [← he _ i.isLt, ← he _ i.isLt.le]
    exact hq.step (index i)
  · unfold q binPrefix
    rw [min_eq_left (by omega : l+L ≤ max l C)]

end
end MinimaxTesting.Counts
