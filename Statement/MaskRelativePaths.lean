import Statement
import Statement.MaskRelative
import Statement.AgreementScale
import Statement.Imports.Residues

/-! Relative precision obstruction in all sufficiently large cells of either grid. -/

set_option autoImplicit false
open Filter
open scoped Classical

namespace MinimaxTesting.Mask
open Agreement
noncomputable section

variable {n M q t k a : ℕ}

/-- The public design, rate, alphabet size and positive lower bounds can be given
before the adaptive procedure is selected. Both errors concern the same scalar
output and the same actual input law. -/
def RelativeHard (n M k t : ℕ) (ε : ℝ) : Prop :=
  ∃ (_ : NeZero M) (hn : 0 < n) (F : Type) (_ : Fintype F) (_ : Field F)
    (D : Design (F → F) M (Fintype.card F)),
    D.rate = wordRate n (Fintype.card F) (multiplier t) ∧
    Fintype.card F ^ 8 ≤ M ∧ M ≤ Fintype.card F ^ 16 ∧
    ∀ [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)],
    (∀ P : Law (F → F),
      let E := row D P hn
      (∀ i j, 1 / (1+(M : ℝ)) ≤ E.letterOverlap E.meanLaw i j) ∧
      (1 / (1+(M : ℝ)))^n * (1 - (M : ℝ)⁻¹) ≤ E.minimaxRisk) ∧
    (∀ A : Probe (Query (F → F) M) ℝ k,
      ∃ P : Law (F → F),
        let E := row D P hn
        let y := A.run (maskOracle D P hn)
        SamePairs P.val (uniform (F → F)) ∧
        ε * E.minimaxRisk < |y - E.minimaxRisk| ∧
        ε * E.powerConverse E.meanLaw ((M : ℝ)+2) <
          |y - E.powerConverse E.meanLaw ((M : ℝ)+2)|)

private theorem shared_scale (hn : 2 ≤ n) (hh : multiplier t ^ 2 ≤ q)
    (hq : 0 < q) (hlo : q^8 ≤ M) :
    1 / (1+(M : ℝ)) ≤ 1 - wordRate n q (multiplier t) := by
  have hm : multiplier t ≤ q := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hh
  have h : multiplier t * q^2 ≤ M := by
    calc
      _ ≤ q*q^2 := Nat.mul_le_mul_right _ hm
      _ = q^3 := by ring
      _ ≤ q^8 := Nat.pow_le_pow_right hq (by decide)
      _ ≤ M := hlo
  refine le_trans ?_ (wordRate_blank hn hq (multiplier_ge t))
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (by exact_mod_cast h) _)

/-- A finite obstruction with explicit field, label, sample and query bounds. -/
theorem relative_field (F : Type) [Fintype F] [Field F] (hn : 2 ≤ n)
    (hlo : Fintype.card F ^ 8 ≤ M) (hhi : M ≤ Fintype.card F ^ 16)
    (hM : 4 * Fintype.card F ^ 6 ≤ M) (ht : 2 ≤ t) (hq : 4*t^2 ≤ Fintype.card F)
    (hh : multiplier t ^ 2 ≤ Fintype.card F)
    (hk : 2 * (k + Fintype.card F ^ 4 + 1)^2 * (48*t.factorial)^3 ≤ Fintype.card F ^ t) :
    RelativeHard n M k t (1 / (128 * (t.factorial : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hm : multiplier t ≤ Fintype.card F :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hh
  have hqM : Fintype.card F ≤ M := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hlo
  have hl : 128 * t.factorial ≤ M := by unfold multiplier at hm; omega
  let _ : NeZero M := ⟨by have := Nat.factorial_pos t; omega⟩
  let D := relativeDesign hM hn t
  refine ⟨inferInstance, hn0, F, inferInstance, inferInstance, D, rfl, hlo, hhi, ?_⟩
  intro _ _
  constructor
  · intro P E
    have hrate : 1 / (1+(M : ℝ)) ≤ 1 - D.rate :=
      shared_scale hn hh Fintype.card_pos hlo
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by have := Nat.factorial_pos t; omega)
    refine ⟨fun i j => hrate.trans (row_overlap D P hn0 i j), ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrate n)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hM'))).trans (risk_floor D P hn0)
  intro A
  let U := uniformWords F
  let w := scale n (Fintype.card F) t
  let y := A.run (maskOracle D U hn0)
  obtain ⟨P,hr,hP,hw,hu,hp,hgap⟩ := relative_trace hM hn ht hq hh hk A
  by_cases he : 3 * tolerance t < |y / w - (row D U hn0).minimaxRisk / w|
  · exact ⟨U, fun _ _ _ _ => rfl, misses_relative _ hw hu hl he⟩
  refine ⟨P, hP, ?_⟩
  change A.run (maskOracle D P hn0) = y at hr
  rw [hr]
  refine misses_relative _ hw hp hl ?_
  have ha := abs_sub_le ((row D U hn0).minimaxRisk / w) (y / w)
    ((row D P hn0).minimaxRisk / w)
  rw [abs_sub_comm _ (y / w)] at ha
  change 8 * tolerance t ≤
    |(row D U hn0).minimaxRisk / w - (row D P hn0).minimaxRisk / w| at hgap
  change 3 * tolerance t < |y / w - (row D P hn0).minimaxRisk / w|
  linarith [tolerance_pos t]

def degree (a : ℕ) := 16 * (2*a) + 1

/-- A label threshold depending only on the polynomial degree. -/
def labelFloor (a : ℕ) : ℕ :=
  (2 * (fieldFloor a + multiplier (degree a)^2))^8

/-- Every sufficiently large M, including cells outside the two ceiling grids. -/
theorem relative_large (ha : 1 ≤ a) (hn : 2 ≤ n)
    (hM : labelFloor a ≤ M) (hk : k ≤ M^a) :
    RelativeHard n M k (degree a) (1 / (128 * ((degree a).factorial : ℝ))) := by
  obtain ⟨r,hr,hr',hlo,hhi⟩ := prime_scale (L := fieldFloor a + multiplier (degree a)^2)
    (by unfold fieldFloor; omega) hM
  let _ : Fact r.Prime := ⟨hr⟩
  have hs : fieldFloor a ≤ r := by omega
  have hm : multiplier (degree a)^2 ≤ r := by omega
  obtain ⟨ht,hq,hroom,_,_,hc⟩ := scale_budget ha hs hlo hhi hk
  apply relative_field (ZMod r) (t := degree a) hn
  all_goals first | assumption | rwa [ZMod.card]

/-- For every degree the same positive tolerance works on every sufficiently
large cell of each path. The threshold in n can depend on the growth rate. -/
theorem relative_paths (a : ℕ) (b : Bool) {γ : ℝ} (hγ : 0 < γ) :
    let t := degree (3*a+1)
    ∀ᶠ n in atTop, RelativeHard n (Realization.size b γ n)
      ((n + Realization.size b γ n)^a) t (1 / (128 * (t.factorial : ℝ))) := by
  intro t
  have ht := Realization.size_tendsto hγ b
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (labelFloor (3*a+1))),
    ht.eventually (eventually_ge_atTop 1), path_budget a b hγ] with n hn hM hpos hk
  exact relative_large (a := 3*a+1) (by omega) hn hM
    (hk.trans (Nat.pow_le_pow_right hpos (Nat.le_succ _)))

/-- Joint replay target. An explicit relative gap on a matched transcript yields
the same-input obstruction at the stated tolerance, uniformly in the sample size. -/
theorem relative_obstruction :
    (∀ {X : Type*} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M),
      let T := E.powerConverse E.meanLaw ((M : ℝ)+2)
      T ≤ E.minimaxRisk ∧ |E.minimaxRisk - T| ≤ E.minimaxRisk / ((M : ℝ)+2)) ∧
    (∀ (F : Type) [Fintype F] [Field F] {n M t k : ℕ} [NeZero M]
      [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
      (hM : 4 * Fintype.card F ^ 6 ≤ M) (hn : 2 ≤ n), 2 ≤ t →
      4 * t ^ 2 ≤ Fintype.card F → multiplier t ^ 2 ≤ Fintype.card F →
      2 * (k + Fintype.card F ^ 4 + 1)^2 * (48*t.factorial)^3 ≤ Fintype.card F ^ t →
      ∀ A : Probe (Query (F → F) M) ℝ k,
      let w := scale n (Fintype.card F) t
      let D := relativeDesign hM hn t
      let U := uniformWords F
      let hn' : 0 < n := by omega
      let r (P : Law (F → F)) := (row D P hn').minimaxRisk / w
      ∃ P : Law (F → F), A.run (maskOracle D P hn') = A.run (maskOracle D U hn') ∧
        SamePairs P.val U.val ∧ 0 < w ∧ r U ≤ 1 ∧ r P ≤ 1 ∧
        8 * (1 / (128 * (t.factorial : ℝ))) ≤ |r U - r P|) ∧
    (∀ (F : Type) [Fintype F] [Field F] {n M t k : ℕ}, 2 ≤ n →
      Fintype.card F ^ 8 ≤ M → M ≤ Fintype.card F ^ 16 →
      4 * Fintype.card F ^ 6 ≤ M → 2 ≤ t → 4*t^2 ≤ Fintype.card F →
      multiplier t ^ 2 ≤ Fintype.card F →
      2 * (k + Fintype.card F ^ 4 + 1)^2 * (48*t.factorial)^3 ≤ Fintype.card F ^ t →
      RelativeHard n M k t (1 / (128 * (t.factorial : ℝ)))) ∧
    (∀ a n M k : ℕ, 1 ≤ a → 2 ≤ n → labelFloor a ≤ M → k ≤ M^a →
      RelativeHard n M k (degree a) (1 / (128 * ((degree a).factorial : ℝ)))) ∧
    (∀ (a : ℕ) (b : Bool) (γ : ℝ), 0 < γ →
      let t := degree (3*a+1)
      ∀ᶠ n in atTop, RelativeHard n (Realization.size b γ n)
        ((n + Realization.size b γ n)^a) t (1 / (128 * (t.factorial : ℝ)))) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ => relative_large, fun a b _ => relative_paths a b⟩
  · intro X _ n M E
    exact relative_accuracy E
  · intro F _ _ n M t k _ _ _ hM hn
    exact relative_trace hM hn
  · intro F _ _ n M t k
    exact relative_field F

end
end MinimaxTesting.Mask
