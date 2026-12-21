import Statement
import Statement.AgreementLaw
import Statement.PositiveCorrectionVariance

/-! Matched probes on the word alphabet with a two-draw separation. -/

set_option autoImplicit false
open Module Finset
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

variable {F A : Type*} [Fintype F] [Fintype A]

private theorem bounded_test {p d f : A → ℝ} (hp : ∑ a, p a = 1) (hd : ∑ a, d a = 1)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    |∑ a, (p a - d a) * f a| ≤ (∑ a, |p a - d a|) / 2 := by
  have he : (∑ a, (p a - d a) * f a) = ∑ a, (p a - d a) * (f a - 1/2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, hd, sub_self, zero_mul, sub_zero]
  rw [he, sum_div]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul, div_eq_mul_one_div |p a - d a|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [(hf a).1, (hf a).2]

/-- Two independent draws change this event probability by at most twice TV. -/
theorem noAgreement_lipschitz {p d : (F → F) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (hd : ∀ x, 0 ≤ d x) (sd : ∑ x, d x = 1) :
    |noAgreement p - noAgreement d| ≤ ∑ x, |p x - d x| := by
  let e (x y : F → F) : ℝ := if (equalSet x y).card = 0 then 1 else 0
  have hb x y : 0 ≤ e x y ∧ e x y ≤ 1 := by unfold e; split <;> norm_num
  have h1 := bounded_test (f := fun x => ∑ y, p y * e x y) sp sd (fun x => by
    refine ⟨sum_nonneg fun y _ => mul_nonneg (hp y) (hb x y).1, ?_⟩
    apply le_trans _ sp.le
    exact sum_le_sum fun y _ => mul_le_of_le_one_right (hp y) (hb x y).2)
  have h2 := bounded_test (f := fun y => ∑ x, d x * e x y) sp sd (fun y => by
    refine ⟨sum_nonneg fun x _ => mul_nonneg (hd x) (hb x y).1, ?_⟩
    apply le_trans _ sd.le
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (hd x) (hb x y).2)
  have hcross : (∑ y, (p y - d y) * ∑ x, d x * e x y) =
      ∑ x, d x * ∑ y, (p y - d y) * e x y := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [hcross] at h2
  have he : noAgreement p - noAgreement d =
      (∑ x, (p x - d x) * ∑ y, p y * e x y) +
      (∑ x, d x * ∑ y, (p y - d y) * e x y) := by
    simp only [sub_mul, sum_sub_distrib, mul_sub, noAgreement, e]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (by linarith))

/-- For arbitrary real probes in a finite-dimensional space containing constants,
one exact match is near a permuted polynomial law. The final inequality controls
the no-agreement event directly between this match and the uniform reference. -/
theorem code_correction [Field F] {t q : ℕ} (hcard : Fintype.card F = q)
    (ht : 2 ≤ t) (hq : 4 * t ^ 2 ≤ q) (H : Submodule ℝ ((F → F) → ℝ))
    (h1 : (1 : (F → F) → ℝ) ∈ H) (η : ℝ) (hη : 0 < η) :
    let U := uniform (F → F)
    let δ := 2 / (q : ℝ)^t
    let c := (finrank ℝ H : ℝ) * Real.sqrt (δ / η)
    (∀ f : (F → F) → ℝ, (∑ θ, uniform (F → Equiv.Perm F) θ *
      (∑ x, (codeLaw t θ x - U x) * f x) ^ 2) ≤ δ * ∑ x, U x * (f x)^2) ∧
    ∃ (θ : F → Equiv.Perm F) (P : (F → F) → ℝ), (∀ x, 0 ≤ P x) ∧ (∑ x, P x = 1) ∧
      (∀ h ∈ H, (∑ x, P x * h x) = ∑ x, U x * h x) ∧
      (∑ x, |P x - codeLaw t θ x|) / 2 ≤ (η + 2 * c) / (1 + c) ∧
      1 / (4 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement (codeLaw t θ)| ∧
      1 / (4 * (t.factorial : ℝ)) - 2 * ((η + 2 * c) / (1 + c)) ≤
        |noAgreement U - noAgreement P| := by
  intro U δ c
  have hv := code_variance hcard (show 0 < t by omega) (show 2*t ≤ q by nlinarith)
  have hd (θ : F → Equiv.Perm F) : ∀ x, 0 ≤ codeLaw t θ x := law_nonneg _
  have sd (θ : F → Equiv.Perm F) : ∑ x, codeLaw t θ x = 1 := law_sum _
  obtain ⟨θ, P, _, hp, sp, he, htv⟩ :=
    Correction.variance_correction U uniform_pos uniform_sum (codeLaw t) hd sd
      (uniform _) (fun _ => (uniform_pos _).le) uniform_sum δ
      (by unfold δ; positivity) hv H h1 η hη
  have hg := code_gap hcard ht hq θ
  refine ⟨hv, θ, P, hp, sp, he, htv, hg, ?_⟩
  have hl := noAgreement_lipschitz hp sp (hd θ) (sd θ)
  have ha := abs_sub_le (noAgreement U) (noAgreement P) (noAgreement (codeLaw t θ))
  change 1 / (4 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement (codeLaw t θ)| at hg
  change (∑ x, |P x - codeLaw t θ x|) / 2 ≤ (η + 2 * c) / (1 + c) at htv
  linarith

private theorem correction_size {k B Q : ℝ} (hk : 0 ≤ k) (hb : 0 < B) (hq : 0 < Q)
    (hc : 2 * k ^ 2 * B ^ 3 ≤ Q) :
    let η := 1 / B
    let c := k * Real.sqrt (2 / Q / η)
    (η + 2 * c) / (1 + c) ≤ 3 / B := by
  intro η c
  have he : 0 < η := by unfold η; positivity
  have hcn : 0 ≤ c := by unfold c; positivity
  have hle : c ≤ η := by
    apply (sq_le_sq₀ hcn he.le).mp
    unfold c
    rw [mul_pow,
      Real.sq_sqrt (by positivity)]
    unfold η
    field_simp
    linarith
  apply le_trans (div_le_self (by positivity) (by linarith))
  unfold η at hle ⊢
  rw [show (3 : ℝ) / B = 3 * (1 / B) by ring]
  linarith

/-- Explicit finite dimension budget ensuring the gap remains positive after
matching every test in the given subspace exactly. -/
theorem matched_gap [Field F] {t q : ℕ} (hcard : Fintype.card F = q)
    (ht : 2 ≤ t) (hq : 4 * t ^ 2 ≤ q) (H : Submodule ℝ ((F → F) → ℝ))
    (h1 : (1 : (F → F) → ℝ) ∈ H)
    (hk : 2 * (finrank ℝ H)^2 * (48 * t.factorial)^3 ≤ q^t) :
    let U := uniform (F → F)
    ∃ (θ : F → Equiv.Perm F) (P : (F → F) → ℝ), (∀ x, 0 ≤ P x) ∧ (∑ x, P x = 1) ∧
      (∀ h ∈ H, (∑ x, P x * h x) = ∑ x, U x * h x) ∧
      (∑ x, |P x - codeLaw t θ x|) / 2 ≤ 1 / (16 * (t.factorial : ℝ)) ∧
      1 / (8 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement P| := by
  intro U
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have hp : 0 < q := hcard ▸ Fintype.card_pos
  let B := 48 * (t.factorial : ℝ)
  have hb : 0 < B := by unfold B; positivity
  have hc := correction_size (Nat.cast_nonneg (α := ℝ) (finrank ℝ H)) hb
    (show 0 < (q : ℝ)^t by positivity) (by unfold B; exact_mod_cast hk)
  obtain ⟨θ, P, hP, sP, he, htv, _, hl⟩ :=
    (code_correction hcard ht hq H h1 (1 / B) (by positivity)).2
  have hr : 3 / B = 1 / (16 * (t.factorial : ℝ)) := by unfold B; field_simp; ring
  refine ⟨θ, P, hP, sP, he, htv.trans (hc.trans_eq hr), ?_⟩
  apply le_trans _ hl
  have ha : 1 / (8 * (t.factorial : ℝ)) =
      1 / (4 * (t.factorial : ℝ)) - 2 * (3 / B) := by unfold B; field_simp; ring
  rw [ha]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hc (by norm_num)) _

end
end MinimaxTesting.Agreement
