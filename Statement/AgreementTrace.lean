import Statement
import Statement.AgreementCorrection

/-! Deterministic adaptive real probes of a hidden word law. -/

set_option autoImplicit false
open Finset Module
open scoped Classical

namespace MinimaxTesting.Agreement
noncomputable section

universe u v w

/-- A deterministic depth-bounded decision tree, with arbitrary query type and
arbitrary output type. Each continuation receives the exact scalar response. -/
inductive Probe (Q : Type v) (Y : Type w) : ℕ → Type (max v w) where
  | stop {k : ℕ} (out : Y) : Probe Q Y k
  | ask {k : ℕ} (z : Q) (next : ℝ → Probe Q Y k) : Probe Q Y (k+1)

variable {Q : Type v} {Y : Type w} {k q t : ℕ}

def Probe.run (o : Q → ℝ) : {k : ℕ} → Probe Q Y k → Y
  | _, .stop y => y
  | _, .ask z next => (next (o z)).run o

/-- Even the output type that records the full adaptive sequence is permitted. -/
theorem Probe.trace (P : Probe Q Y k) (o : Q → ℝ) :
    ∃ S : Finset Q, S.card ≤ k ∧
      ∀ b : Q → ℝ, (∀ z ∈ S, b z = o z) → P.run b = P.run o := by
  induction P with
  | stop => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | ask z next ih =>
    obtain ⟨S, hs, he⟩ := ih (o z)
    refine ⟨insert z S, (card_insert_le _ _).trans (Nat.add_le_add_right hs 1), ?_⟩
    intro b hb
    rw [Probe.run, Probe.run, hb z (mem_insert_self _ _)]
    exact he b (fun x hx => hb x (mem_insert_of_mem hx))

variable {F : Type u} [Fintype F]

/-- A query specifies an arbitrary real integrand and an offset on the known word set. -/
def reply (c : Q → ℝ) (g : Q → (F → F) → ℝ) (p : (F → F) → ℝ) (z : Q) : ℝ :=
  c z + ∑ x, p x * g z x

private theorem budget_mono {a b : ℕ} (h : a ≤ b)
    (hb : 2 * b^2 * (48 * t.factorial)^3 ≤ q^t) :
    2 * a^2 * (48 * t.factorial)^3 ≤ q^t := by
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))).trans hb

/-- Agreement gap for adaptive transcripts. The extra finite set of tests can be
chosen independently of the transcript, and includes no mandatory probes. -/
theorem adaptive_gap [Field F] (hcard : Fintype.card F = q) (ht : 2 ≤ t)
    (hq : 4 * t ^ 2 ≤ q) (extra : Finset ((F → F) → ℝ))
    (hk : 2 * (k + extra.card + 1)^2 * (48 * t.factorial)^3 ≤ q^t)
    (c : Q → ℝ) (g : Q → (F → F) → ℝ) (P : Probe Q Y k) :
    let U := uniform (F → F)
    ∃ (θ : F → Equiv.Perm F) (p : (F → F) → ℝ), (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      P.run (reply c g p) = P.run (reply c g U) ∧
      (∀ h ∈ extra, (∑ x, p x * h x) = ∑ x, U x * h x) ∧
      (∑ x, |p x - codeLaw t θ x|) / 2 ≤ 1 / (16 * (t.factorial : ℝ)) ∧
      1 / (8 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement p| := by
  intro U
  obtain ⟨S, hs, he⟩ := P.trace (reply c g U)
  let T := insert (1 : (F → F) → ℝ) (S.image g ∪ extra)
  let H := Submodule.span ℝ (T : Set ((F → F) → ℝ))
  have hT (f) (hf : f ∈ T) : f ∈ H := Submodule.subset_span hf
  have hdim : finrank ℝ H ≤ k + extra.card + 1 := by
    refine (finrank_span_finset_le_card (R := ℝ) T).trans ?_
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hs) _)) 1)
  obtain ⟨θ, p, hp, sp, hm, htv, gap⟩ :=
    matched_gap hcard ht hq H (hT _ (mem_insert_self _ _)) (budget_mono hdim hk)
  refine ⟨θ, p, hp, sp, he _ ?_, ?_, htv, gap⟩
  · intro z hz
    apply congrArg (c z + ·)
    exact hm (g z) (hT _ (mem_insert_of_mem (mem_union_left extra (mem_image_of_mem g hz))))
  · exact fun f hf => hm f (hT _ (mem_insert_of_mem (mem_union_right _ hf)))

/-- Exact two-position marginals. Repeating a position includes all one-position tests. -/
def SamePairs (p d : (F → F) → ℝ) : Prop :=
  ∀ i j a b : F, (∑ x, if x i = a ∧ x j = b then p x else 0) =
    ∑ x, if x i = a ∧ x j = b then d x else 0

/-- Include every pair of prescribed symbols on prescribed positions. -/
theorem adaptive_pairs [Field F] (hcard : Fintype.card F = q) (ht : 2 ≤ t)
    (hq : 4 * t ^ 2 ≤ q)
    (hk : 2 * (k + q^4 + 1)^2 * (48 * t.factorial)^3 ≤ q^t)
    (c : Q → ℝ) (g : Q → (F → F) → ℝ) (P : Probe Q Y k) :
    let U := uniform (F → F)
    ∃ (θ : F → Equiv.Perm F) (p : (F → F) → ℝ), (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      P.run (reply c g p) = P.run (reply c g U) ∧ SamePairs p U ∧
      (∑ x, |p x - codeLaw t θ x|) / 2 ≤ 1 / (16 * (t.factorial : ℝ)) ∧
      1 / (8 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement p| := by
  intro U
  let b (z : F × F × F × F) (x : F → F) : ℝ :=
    if x z.1 = z.2.2.1 ∧ x z.2.1 = z.2.2.2 then 1 else 0
  let extra := univ.image b
  have he : extra.card ≤ q^4 := by
    refine card_image_le.trans ?_
    simp only [card_univ, Fintype.card_prod, hcard]
    exact le_of_eq (by ring)
  obtain ⟨θ, p, hp, sp, hr, hm, htv, hgap⟩ := adaptive_gap hcard ht hq extra
    (budget_mono (by omega) hk) c g P
  refine ⟨θ, p, hp, sp, hr, ?_, htv, hgap⟩
  intro i j a d
  simpa only [b, mul_ite, mul_one, mul_zero] using
    hm _ (mem_image_of_mem b (mem_univ (i,j,a,d)))

/-- A common estimate for two separated values fails on at least one input. -/
theorem adaptive_error [Field F] (hcard : Fintype.card F = q) (ht : 2 ≤ t)
    (hq : 4 * t ^ 2 ≤ q)
    (hk : 2 * (k + q^4 + 1)^2 * (48 * t.factorial)^3 ≤ q^t)
    (c : Q → ℝ) (g : Q → (F → F) → ℝ) (P : Probe Q ℝ k) :
    ∃ p : (F → F) → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ SamePairs p (uniform (F → F)) ∧
      1 / (16 * (t.factorial : ℝ)) ≤ |P.run (reply c g p) - noAgreement p| := by
  let U := uniform (F → F)
  obtain ⟨_, p, hp, sp, hr, hm, _, hgap⟩ := adaptive_pairs hcard ht hq hk c g P
  let y := P.run (reply c g U)
  by_cases he : 1 / (16 * (t.factorial : ℝ)) ≤ |y - noAgreement U|
  · exact ⟨U, fun _ => (uniform_pos _).le, uniform_sum, fun _ _ _ _ => rfl, he⟩
  refine ⟨p, hp, sp, hm, ?_⟩
  rw [hr]
  have ha := abs_sub_le (noAgreement U) y (noAgreement p)
  rw [abs_sub_comm (noAgreement U) y] at ha
  have hscale : 1 / (8 * (t.factorial : ℝ)) = 2 * (1 / (16 * (t.factorial : ℝ))) := by
    have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
    field_simp
    ring
  change 1 / (16 * (t.factorial : ℝ)) ≤ |y - noAgreement p|
  change 1 / (8 * (t.factorial : ℝ)) ≤ |noAgreement U - noAgreement p| at hgap
  linarith

/-- Even against a fixed word the expected number of matching symbols is one. -/
theorem SamePairs.mean [Nonempty F] {p : (F → F) → ℝ}
    (hm : SamePairs p (uniform (F → F))) (x : F → F) :
    (∑ y, p y * ((equalSet x y).card : ℝ)) = 1 := by
  have hi (i : F) : (∑ y, if y i = x i then p y else 0) = 1 / (Fintype.card F : ℝ) := by
    have he := hm i i (x i) (x i)
    have hu := uniform_words F {i} (by rw [card_singleton]; exact Fintype.card_pos) x
    simp only [and_self] at he
    rw [he]
    simpa using hu
  have hc (y : F → F) : p y * ((equalSet x y).card : ℝ) =
      ∑ i, if y i = x i then p y else 0 := by
    rw [← sum_filter]
    have h : univ.filter (fun i => y i = x i) = equalSet x y := by
      ext i
      simp [eq_comm]
    rw [h, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hc]
  rw [sum_comm]
  simp_rw [hi]
  have hp : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp [hp.ne']

/-- The expected excess over the indicator of any agreement equals precisely
the no-agreement probability for every law sharing the uniform marginals. -/
theorem SamePairs.excess [Nonempty F] {p : (F → F) → ℝ}
    (hm : SamePairs p (uniform (F → F))) (sp : ∑ x, p x = 1) :
    (∑ x, p x * ∑ y, p y * (((equalSet x y).card : ℝ) -
      (if (equalSet x y).card = 0 then 0 else 1))) = noAgreement p := by
  refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
  have hi (y : F → F) : (if (equalSet x y).card = 0 then (0 : ℝ) else 1) =
      1 - (if (equalSet x y).card = 0 then 1 else 0) := by split <;> simp
  simp only [hi, mul_sub, mul_one, sum_sub_distrib, hm.mean x, sp, sub_sub_cancel]

end
end MinimaxTesting.Agreement
