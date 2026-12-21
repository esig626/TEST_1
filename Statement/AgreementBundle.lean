import Statement
import Statement.AgreementTrace

/-! Joint replay target for the polynomial word family and exact scalar probes. -/

set_option autoImplicit false
open Module Finset
open scoped Classical BigOperators

namespace MinimaxTesting.Agreement
noncomputable section

universe u v w

theorem agreement_bundle :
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
        1 / (16 * (t.factorial : ℝ)) ≤ |P.run (reply c g p) - noAgreement p|) := by
  constructor
  · intro F A _ _ _ _ W t hw
    exact ⟨fun {_} hs => coefficient_bound hw hs, permute_variance hw⟩
  intro F _ _ q t hcard ht hq U
  refine ⟨polynomial_separation hcard ht hq, code_correction hcard ht hq,
    matched_gap hcard ht hq, fun _ hm => hm.excess, ?_⟩
  intro Q k c g
  exact ⟨fun {_} extra hk => adaptive_gap hcard ht hq extra hk c g, fun hk =>
    ⟨fun {_} => adaptive_pairs hcard ht hq hk c g, adaptive_error hcard ht hq hk c g⟩⟩

end
end MinimaxTesting.Agreement
