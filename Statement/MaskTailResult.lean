import Statement
import Statement.MaskNormalized

/-! Combined replay target for the I15 finite intersection and tail estimates. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Mask
open Agreement
noncomputable section

universe u

/-- Exact conditional pair count, unrestricted moments, and error after normalizing
the actual scores by the positive coefficient of two informative observations. -/
theorem tail_estimates {F : Type u} [Fintype F] [Nonempty F] {M : ℕ} [NeZero M]
    (hM : 4 * Fintype.card F ^ 6 ≤ M) (P : Law (F → F))
    (hP : SamePairs P.val (uniform (F → F))) {p : ℝ} (hp : p = 0 ∨ 1 ≤ p) :
    let q := Fintype.card F
    (∀ {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (l : ℕ),
      let D := words hM hρ
      let c := (q.choose 2 : ℝ) * (1 / (q : ℝ)^2)^l
      (∀ x : F → F, (∑ y : Fin l → F → F, (∏ j, P.val (y j)) *
        (((survivors D.sets (D.sets x) y).card.choose 2 : ℕ) : ℝ)) = c) ∧
      moment D P p (l+1) ∈ Set.Icc (0 : ℝ) c ∧
      moment D P p (l+2) ≤ (1/2) * (1 / (q : ℝ)^2)^l ∧
      moment D P p (l+2) ≤ 1/2) ∧
    (∀ [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
      {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm : 2 ≤ m), m^2 ≤ q →
      let ρ := wordRate n q m
      let D := words hM (wordRate_mem hn (Fintype.card_pos (α := F)) hm)
      let w := bin (1-ρ) (ρ/q) n 2
      let hn0 : 0 < n := by omega
      1 / (1 + m * q^2) ≤ 1 - ρ ∧
      0 < w ∧ score (row D P hn0) p / w - moment D P p 2 ∈ Set.Icc (0 : ℝ) (9/m)) := by
  intro q
  constructor
  · intro ρ hρ l
    exact ⟨fun x => surviving_pairs hM hρ P hP x l, moment_bounds hM hρ P hP hp l,
      moment_geometric hM hρ P hP hp l, moment_half hM hρ P hP hp l⟩
  · intro _ _ n hn m hm hmq
    exact ⟨wordRate_blank hn (Fintype.card_pos (α := F)) hm,
      normalized_remainder hM P hP hn hm hmq hp⟩

end
end MinimaxTesting.Mask
