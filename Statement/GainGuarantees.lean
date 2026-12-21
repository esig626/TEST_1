import Statement
import Statement.GainTransition
import Statement.GainSize

/-! Joint replay target for rational evaluation of the one-vector optimizer. -/
set_option autoImplicit false

namespace MinimaxTesting.MW
open GainInt

def GainGuarantees : Prop :=
  (∀ {M : ℕ} (w : Weights M) (z : Fin M → ℝ), (∀ j, 0 ≤ z j) → ∀ i t,
    let p := M + 2
    let x := fun j => w.val j * z j
    let b := z i - t * Power.pairMass z
    t ≤ Power.gain w z i ↔
      if Power.pairMass z = 0 then t ≤ 0 else
        0 ≤ b ∧ z i ^ p * x i ^ (p * (p-1)) ≤ b ^ p * (∑ j, x j ^ p) ^ (p-1)) ∧
  (∀ {M : ℕ} (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (w : Weights M) (z : Fin M → ℝ), (∀ j, 0 ≤ z j) → ∀ i,
      Power.gain (smooth hM hη w) z i ∈ Set.Icc (0 : ℝ) (M / η)) ∧
  (∀ {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) (w : Weights M) (z : Fin M → ℝ) (i : Fin M),
    let G := roundGain hM hQ w z
    let g := pull (1 / Q) (Power.gain (smooth hM (resolution hQ) w) z)
    0 ≤ G i ∧ ((∀ j, 0 ≤ z j) →
      G i ≤ M / ((1 : ℝ) / Q) ∧ G i ≤ g i ∧ |G i - g i| ≤ 1 / Q)) ∧
  (∀ {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) (a b : Fin M → ℕ) (w : Weights M)
    (z : Fin M → ℝ), (∀ j, 0 ≤ z j) → ∀ {d e : ℕ}, 0 < d → 0 < e →
    (∀ j, (a j : ℝ) = d * w.val j) → (∀ j, (b j : ℝ) = e * z j) →
    let r := Power.gain (smooth hM (resolution hQ) w) z
    let G := roundGain hM hQ w z
    let d' := ∑ j, update Q d a b j
    (∀ i k, accepts Q d a b i k = true ↔ (k : ℝ) / Q ≤ r i) ∧
    (∀ i, ticks Q d a b i = tick M Q (r i)) ∧
    (∀ i, G i = (numerator Q d a b i : ℝ) / (M * (Q : ℝ)^2)) ∧
    (∀ i, numerator Q d a b i ≤ M^2 * Q^3) ∧
    avg w G = (score Q d a b : ℝ) / (d * M * (Q : ℝ)^2) ∧
    0 < d' ∧ d' ≤ d * (2 * M^2 * Q^4) ∧
    ∀ i, (update Q d a b i : ℝ) = d' * (GainInt.next hM hQ w z).val i) ∧
  (∀ {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) (b : ℕ → Fin M → ℕ) (z : ℕ → Fin M → ℝ),
    (∀ t j, 0 ≤ z t j) → ∀ e : ℕ → ℕ, (∀ t, 0 < e t) →
    (∀ t j, (b t j : ℝ) = e t * z t j) → ∀ t,
    let a := state Q b t
    let d := ∑ j, a j
    let w := path hM hQ z t
    0 < d ∧ d ≤ M * (2 * M^2 * Q^4)^t ∧
      (∀ i, (a i : ℝ) = d * w.val i) ∧
      avg w (roundGain hM hQ w (z t)) = (score Q d a (b t) : ℝ) / (d * M * (Q : ℝ)^2)) ∧
  (∀ (f : ℕ → Bool) (h lo : ℕ),
    let r := traced f h lo
    r.1 = search f h lo ∧ r.2.length = h ∧ ∀ k ∈ r.2, k < lo + 2^h) ∧
  (∀ {M Q V d : ℕ}, 0 < M → 0 < Q → 2 ≤ V → M ≤ V → Q ≤ V → d ≤ V →
    ∀ a b : Fin M → ℕ, (∀ j, a j ≤ d) → (∀ j, b j ≤ V) → ∀ i k,
    k < 2^((M * Q^2).log2 + 1) →
    let p := M + 2
    let x := coord Q d a b
    let A := 2 * Q * b i
    let B := k * mass b
    let S := ∑ j, x j ^ p
    x i ≤ V^4 ∧ mass b ≤ V^3 ∧ A ≤ V^3 ∧ B ≤ V^7 ∧ S ≤ V^(4*p+1) ∧
      A^p * x i ^ (p * (p-1)) ≤ V^(4*p^2) ∧ (A-B)^p * S^(p-1) ≤ V^(4*p^2))

theorem rationalGain : GainGuarantees := by
  refine ⟨fun {_} w _ => Power.gain_test w, fun {_} hM {_} hη w _ => raw_bounds hM hη w,
    ?_, ?_, trajectory, traced_spec, sizes⟩
  · intro M Q hM hQ w z i
    exact ⟨roundGain_nonneg hM hQ w z i, fun hz =>
      ⟨roundGain_le hM hQ w z hz i, (roundGain_bounds hM hQ w z hz i).1,
        roundGain_error hM hQ w z hz i⟩⟩
  · intro M Q hM hQ a b w z hz d e hd he ha hb
    exact ⟨accepts_iff hM hQ a b w z hz hd he ha hb, ticks_eq hM hQ a b w z hz hd he ha hb,
      numerator_eq hM hQ a b w z hz hd he ha hb, transition hM hQ a b w z hz hd he ha hb⟩

end MinimaxTesting.MW
