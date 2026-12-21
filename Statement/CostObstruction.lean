import Statement
import Statement.AgreementBundle
import Statement.MaskResult
import Statement.AgreementObstruction
import Statement.MaskTailResult
import Statement.MaskRelativePaths
import Statement.AgreementCoarse

/-! Joint replay of the deterministic exact scalar precision results. Each
proposition below reproduces the type of the indicated component. -/
set_option autoImplicit false
open scoped Classical BigOperators
namespace MinimaxTesting
noncomputable section
universe u v w

namespace Agreement
open Module Finset

/-- Statement.AgreementBundle, agreement_bundle. -/
def WordResults : Prop :=
    (∀ {F : Type u} {A : Type v} [Fintype F] [Fintype A] [Nontrivial F] [Nonempty A]
      {W : A → F → F} {t : ℕ}, UniformThrough W t →
      (∀ {s : Finset F}, s.Nonempty →
        coefficient W s ≤ 1 / (Fintype.card F - 1 : ℝ) ^ t) ∧
      ∀ f : (F → F) → ℝ,
        (𝔼 θ, ((𝔼 a, f (scramble θ (W a))) - 𝔼 x, f x) ^ 2) ≤
          1 / (Fintype.card F - 1 : ℝ)^t * (𝔼 x, f x ^ 2)) ∧
    ∀ {F : Type u} [Fintype F] [Field F] {q t : ℕ}, Fintype.card F = q →
      2 ≤ t → 4 * t ^ 2 ≤ q →
    let U := uniform (F → F)
    (∀ θ : F → Equiv.Perm F,
      let W := word θ (t := t)
      let V := (id : (F → F) → F → F)
      UniformThrough W t ∧
      (∑ a, if count W a = q then uniform _ a else 0) = 1 / (q : ℝ) ^ t ∧
      pairZero W = partialMass q t +
        (-1 : ℝ) ^ t * (((q-1).choose (t-1) : ℝ) / (q : ℝ) ^ t) ∧
      pairZero V = (1 - 1 / (q : ℝ)) ^ q ∧
      1 / (4 * (t.factorial : ℝ)) ≤ |pairZero V - pairZero W| ∧
      |pairZero V - pairZero W| ≤ 1 / (t.factorial : ℝ)) ∧
    (∀ H : Submodule ℝ ((F → F) → ℝ), (1 : (F → F) → ℝ) ∈ H → ∀ η : ℝ, 0 < η →
      let δ := 2 / (q : ℝ)^t
      let c := (finrank ℝ H : ℝ) * Real.sqrt (δ / η)
      (∀ f : (F → F) → ℝ, (∑ θ, uniform (F → Equiv.Perm F) θ *
        (∑ x, (codeLaw t θ x - U x) * f x) ^ 2) ≤ δ * ∑ x, U x * (f x)^2) ∧
      ∃ (θ : F → Equiv.Perm F) (P : (F → F) → ℝ), (∀ x, 0 ≤ P x) ∧ (∑ x, P x = 1) ∧
        (∀ h ∈ H, (∑ x, P x * h x) = ∑ x, U x * h x) ∧
        (∑ x, |P x - codeLaw t θ x|) / 2 ≤ (η + 2 * c) / (1 + c) ∧
        1 / (4 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement (codeLaw t θ)| ∧
        1 / (4 * (t.factorial : ℝ)) - 2 * ((η + 2 * c) / (1 + c)) ≤
          |noAgreement U - noAgreement P|) ∧
    (∀ H : Submodule ℝ ((F → F) → ℝ), (1 : (F → F) → ℝ) ∈ H →
      2 * (finrank ℝ H)^2 * (48 * t.factorial)^3 ≤ q^t →
      ∃ (θ : F → Equiv.Perm F) (P : (F → F) → ℝ), (∀ x, 0 ≤ P x) ∧ (∑ x, P x = 1) ∧
        (∀ h ∈ H, (∑ x, P x * h x) = ∑ x, U x * h x) ∧
        (∑ x, |P x - codeLaw t θ x|) / 2 ≤ 1 / (16 * (t.factorial : ℝ)) ∧
        1 / (8 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement P|) ∧
    (∀ p : (F → F) → ℝ, SamePairs p U → (∑ x, p x = 1) →
      (∑ x, p x * ∑ y, p y * (((equalSet x y).card : ℝ) -
        (if (equalSet x y).card = 0 then 0 else 1))) = noAgreement p) ∧
    ∀ {Q : Type v} {k : ℕ} (c : Q → ℝ) (g : Q → (F → F) → ℝ),
    (∀ {Y : Type w} (extra : Finset ((F → F) → ℝ)),
      2 * (k + extra.card + 1)^2 * (48 * t.factorial)^3 ≤ q^t → ∀ P : Probe Q Y k,
      ∃ (θ : F → Equiv.Perm F) (p : (F → F) → ℝ), (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
        P.run (reply c g p) = P.run (reply c g U) ∧
        (∀ h ∈ extra, (∑ x, p x * h x) = ∑ x, U x * h x) ∧
        (∑ x, |p x - codeLaw t θ x|) / 2 ≤ 1 / (16 * (t.factorial : ℝ)) ∧
        1 / (8 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement p|) ∧
    (2 * (k + q^4 + 1)^2 * (48 * t.factorial)^3 ≤ q^t →
      (∀ {Y : Type w} (P : Probe Q Y k),
        ∃ (θ : F → Equiv.Perm F) (p : (F → F) → ℝ), (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
          P.run (reply c g p) = P.run (reply c g U) ∧ SamePairs p U ∧
          (∑ x, |p x - codeLaw t θ x|) / 2 ≤ 1 / (16 * (t.factorial : ℝ)) ∧
          1 / (8 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement p|) ∧
      ∀ P : Probe Q ℝ k, ∃ p : (F → F) → ℝ,
        (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ SamePairs p U ∧
        1 / (16 * (t.factorial : ℝ)) ≤ |P.run (reply c g p) - noAgreement p|)

end Agreement

namespace Mask
open MeasureTheory Finset

/-- Statement.MaskResult, realization. -/
def MaskResults : Prop :=
    (∀ {X : Type u} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      {n M : ℕ} [NeZero M] (E : Experiment X n M) {p : ℝ}, (p = 0 ∨ 1 ≤ p) →
      ∀ T : Fin M → Equiv.Perm X,
      (∀ a i x, (E.R (i+a) : Measure X).real {T a x} = (E.R i : Measure X).real {x}) →
      score E p = 1 - objective p (mass E) (flat M)) ∧
    (∀ {W : Type u} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
      {n M q : ℕ} [NeZero M] (D : Design W M q) (P : Law W) (hn : 0 < n),
      let E := row D P hn
      (∀ f : Query W M,
        (∫ z, f z (fun i => E.letterDensity E.meanLaw i z) ∂(E.meanLaw : Measure (Obs W M))) =
          (1-D.rate) * f (.inl ()) (fun _ => 1) + ∑ x, P.val x * coeff D f x) ∧
      (∀ i j, 1 - D.rate ≤ E.letterOverlap E.meanLaw i j) ∧
      (1-D.rate)^n * (1 - (M : ℝ)⁻¹) ≤ E.minimaxRisk ∧
      (∀ p : ℝ, (p = 0 ∨ 1 ≤ p) →
        score E p = 1 - objective p (mass E) (flat M) ∧
        score E p = (M : ℝ)⁻¹ * countSum p (factor D P) (mask D) univ n ∧
        moment D P p 1 = gap p q ∧
        (Separated D → score E p =
          (1-D.rate)^n * (gap p M / M) +
          ∑ k ∈ range n, bin (1-D.rate) (D.rate/q) n (k+1) * moment D P p (k+1)))) ∧
    (∀ {F : Type u} [Fintype F] [Nonempty F] {M : ℕ} [NeZero M]
      (hM : 4 * Fintype.card F ^ 6 ≤ M) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1),
      let D := words hM hρ
      Separated D ∧
      (∀ x y, (D.sets x ∩ D.sets y).card = (univ.filter fun i => x i = y i).card) ∧
      (∀ (P : Law (F → F)) (p : ℝ), moment D P p 2 =
        ∑ x, ∑ y, P.val x * P.val y * gap p (univ.filter fun i => x i = y i).card))

end Mask

namespace Agreement
open MeasureTheory

/-- Statement.AgreementObstruction, obstruction. -/
def BinarySampleResults : Prop :=
    (∀ {X : Type} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M),
      |E.minimaxRisk - E.powerConverse E.meanLaw ((M : ℝ)+2)| ≤ 1 / (M : ℝ)) ∧
    (∀ {F : Type} [Fintype F] [Field F] {M t k : ℕ} [NeZero M]
      [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
      (hM : 4 * Fintype.card F ^ 6 ≤ M), 2 ≤ t → 4 * t ^ 2 ≤ Fintype.card F →
      2 * (k + Fintype.card F ^ 4 + 1)^2 * (48 * t.factorial)^3 ≤ Fintype.card F ^ t →
      let D := halfMask hM
      let hn := (show 0 < 2 by decide)
      let U := uniformWords F
      (∀ {Y : Type} (P : Probe (Mask.Query (F → F) M) Y k),
        ∃ p : Mask.Law (F → F),
          P.run (maskOracle D p hn) = P.run (maskOracle D U hn) ∧ SamePairs p.val U.val ∧
          1 / (32 * (Fintype.card F : ℝ)^2 * t.factorial) ≤
            |(Mask.row D U hn).minimaxRisk - (Mask.row D p hn).minimaxRisk|) ∧
      (80 * Fintype.card F ^ 2 * t.factorial < M →
        ∀ P : Probe (Mask.Query (F → F) M) ℝ k,
        ∃ p : Mask.Law (F → F),
          let E := Mask.row D p hn
          let y := P.run (maskOracle D p hn)
          SamePairs p.val (uniform (F → F)) ∧
          (∀ i j, 1 / 2 ≤ E.letterOverlap E.meanLaw i j) ∧
          1 / (4 * (M : ℝ)) < |y - E.minimaxRisk| ∧
          1 / (4 * (M : ℝ)) < |y - E.powerConverse E.meanLaw ((M : ℝ)+2)|)) ∧
    ∀ a N : ℕ, 1 ≤ a →
      ∃ (F : Type) (_ : Fintype F) (_ : Field F),
        let M := Fintype.card F ^ 8
        N ≤ M ∧
        ∃ D : Mask.Design (F → F) M (Fintype.card F), D.rate = 1 / 2 ∧
          ∀ [MeasurableSpace (F → F)] [MeasurableSingletonClass (F → F)]
            (P : Probe (Mask.Query (F → F) M) ℝ (M^a)),
            let hn := (show 0 < 2 by decide)
            ∃ p : Mask.Law (F → F),
              let E := Mask.row D p hn
              let y := P.run (maskOracle D p hn)
              SamePairs p.val (uniform (F → F)) ∧
              (∀ i j, 1 / 2 ≤ E.letterOverlap E.meanLaw i j) ∧
              1 / (4 * (M : ℝ)) < |y - E.minimaxRisk| ∧
              1 / (4 * (M : ℝ)) < |y - E.powerConverse E.meanLaw ((M : ℝ)+2)|

end Agreement

namespace Mask
open Agreement Finset

/-- Statement.MaskTailResult, tail_estimates. -/
def TailResults : Prop :=
    ∀ {F : Type u} [Fintype F] [Nonempty F] {M : ℕ} [NeZero M]
    (hM : 4 * Fintype.card F ^ 6 ≤ M) (P : Law (F → F))
    (hP : SamePairs P.val (uniform (F → F))) {p : ℝ} (hp : p = 0 ∨ 1 ≤ p),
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
      0 < w ∧ score (row D P hn0) p / w - moment D P p 2 ∈ Set.Icc (0 : ℝ) (9/m))

end Mask

namespace Mask
open Agreement Filter

/-- Statement.MaskRelativePaths, relative_obstruction. -/
def RelativeResults : Prop :=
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
        ((n + Realization.size b γ n)^a) t (1 / (128 * (t.factorial : ℝ))))

end Mask

namespace Agreement
open Filter MeasureTheory

/-- Statement.AgreementCoarse, precision_scope. -/
def AbsoluteResults : Prop :=
    (∀ a n M k : ℕ, 1 ≤ a → 2 ≤ n → (2 * fieldFloor a)^8 ≤ M →
      k ≤ M^a → Difficult n M k) ∧
    (∀ (a : ℕ) (b : Bool) (γ : ℝ), 0 < γ →
      ∀ᶠ n in atTop, Difficult n (Realization.size b γ n)
        ((n + Realization.size b γ n)^a)) ∧
    ∀ (F : Type) [Fintype F] [Field F] [MeasurableSpace (F → F)]
      [MeasurableSingletonClass (F → F)] (n M t k : ℕ) [NeZero M]
      (hM : 4 * Fintype.card F ^ 6 ≤ M) (hn : 2 ≤ n),
      let q := Fintype.card F
      let D := Mask.words hM (rate_mem n hn)
      let hn' := (show 0 < n by omega)
      let U := uniformWords F
      let R := fun p : Mask.Law (F → F) => (Mask.row D p hn').minimaxRisk
      let A := common n M q
      2 ≤ t → 4*t^2 ≤ q → 512*t.factorial ≤ q →
      2 * (k + q^4 + 1)^2 * (48*t.factorial)^3 ≤ q^t →
      (∀ p : Mask.Law (F → F), SamePairs p.val U.val →
        1/4 ≤ A ∧ A ≤ R p ∧ R p ≤ A + 2 / (q:ℝ)^2 ∧ R p ≤ 63/64 ∧
          1 - Real.sqrt (1-R p) ≤ A) ∧
      ∀ P : Probe (Mask.Query (F → F) M) ℝ k,
        ∃ p : Mask.Law (F → F), P.run (maskOracle D p hn') = P.run (maskOracle D U hn') ∧
          SamePairs p.val U.val ∧ 1 / (512 * (q:ℝ)^2 * t.factorial) ≤ |R U - R p|

end Agreement

theorem costObstruction :
    Agreement.WordResults ∧
    Mask.MaskResults ∧
    Agreement.BinarySampleResults ∧
    Mask.TailResults ∧
    Mask.RelativeResults ∧
    Agreement.AbsoluteResults := by
  exact ⟨Agreement.agreement_bundle,
    Mask.realization,
    Agreement.obstruction,
    Mask.tail_estimates,
    Mask.relative_obstruction,
    Agreement.precision_scope⟩

end
end MinimaxTesting
