import Statement
import Statement.MaskSymmetry
import Statement.CertificateOverlap

/-! The translated mask experiment and its one-observation scalar queries. -/

set_option autoImplicit false
open MeasureTheory Finset
open scoped Classical ENNReal

namespace MinimaxTesting.Mask
noncomputable section

variable {W : Type*} {M q n : ℕ}

abbrev Obs (W : Type*) (M : ℕ) := Unit ⊕ W × Fin M

/-- Public masks of a common cardinality and a public probability of observing a word. -/
structure Design (W : Type*) (M q : ℕ) where
  labels : 2 ≤ M
  pos : 0 < q
  sets : W → Finset (Fin M)
  card : ∀ x, (sets x).card = q
  rate : ℝ
  bounds : rate ∈ Set.Icc (0 : ℝ) 1

variable [Fintype W]

/-- Only this distribution is hidden from the querying procedure. -/
structure Law (W : Type*) [Fintype W] where
  val : W → ℝ
  nonneg : ∀ x, 0 ≤ val x
  total : ∑ x, val x = 1

variable (D : Design W M q) (P : Law W)

def mask : Obs W M → Finset (Fin M)
  | .inl _ => univ
  | .inr (x,u) => univ.filter (fun i => i - u ∈ D.sets x)

def factor : Obs W M → ℝ
  | .inl _ => 1 - D.rate
  | .inr (x,_) => D.rate / q * P.val x

theorem factor_nonneg (z : Obs W M) : 0 ≤ factor D P z := by
  rcases z with _ | ⟨x,u⟩
  · exact sub_nonneg.mpr D.bounds.2
  · exact mul_nonneg (div_nonneg D.bounds.1 (Nat.cast_nonneg _)) (P.nonneg _)

def prob (i : Fin M) (z : Obs W M) : ℝ :=
  if i ∈ mask D z then factor D P z else 0

theorem prob_nonneg (i : Fin M) (z : Obs W M) : 0 ≤ prob D P i z := by
  unfold prob
  split
  · exact factor_nonneg D P z
  · exact le_rfl

@[simp] theorem prob_blank (i : Fin M) (a : Unit) :
    prob D P i (.inl a) = 1 - D.rate := by simp [prob, mask, factor]

@[simp] theorem prob_word (i : Fin M) (x : W) (u : Fin M) :
    prob D P i (.inr (x,u)) =
      if i - u ∈ D.sets x then D.rate / q * P.val x else 0 := by
  simp [prob, mask, factor]

private theorem sum_test (x : W) (e : Equiv.Perm (Fin M)) :
    (∑ i, if e i ∈ D.sets x then D.rate / q * P.val x else 0) = D.rate * P.val x := by
  rw [Equiv.sum_comp e (fun j => if j ∈ D.sets x then D.rate / q * P.val x else 0),
    ← sum_filter]
  have h : univ.filter (fun i => i ∈ D.sets x) = D.sets x := by ext; simp
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.pos.ne'
  rw [h, sum_const, D.card, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hq]

variable [NeZero M]

theorem prob_total (i : Fin M) : ∑ z, prob D P i z = 1 := by
  have hw (x : W) : ∑ u, prob D P i (.inr (x,u)) = D.rate * P.val x := by
    simp only [prob_word]
    exact sum_test D P x (Equiv.subLeft i)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hw, ← Finset.mul_sum, P.total, Fintype.sum_unique, prob_blank, mul_one, sub_add_cancel]

variable [MeasurableSpace W] [MeasurableSingletonClass W]
omit [NeZero M] in
scoped instance obsSingleton : MeasurableSingletonClass (Obs W M) where
  measurableSet_singleton z := by
    rw [measurableSet_sum_iff]
    exact ⟨(Set.to_countable _).measurableSet, (Set.to_countable _).measurableSet⟩

variable (hn : 0 < n)

def row : Experiment (Obs W M) n M where
  n_pos := hn
  M_ge_two := D.labels
  R i := ⟨∑ z, ENNReal.ofReal (prob D P i z) • Measure.dirac z, by
    constructor
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => prob_nonneg D P i z),
      prob_total, ENNReal.ofReal_one]⟩

theorem row_atom (i : Fin M) (z : Obs W M) :
    ((row D P hn).R i : Measure (Obs W M)).real {z} = prob D P i z := by
  simp [row, -Fintype.sum_sum_type, measureReal_def, sum_apply, smul_apply, Pi.single_apply,
    ENNReal.toReal_ofReal (prob_nonneg D P i z)]

theorem row_score {p : ℝ} (hp : p = 0 ∨ 1 ≤ p) :
    score (row D P hn) p = 1 - objective p (mass (row D P hn)) (flat M) := by
  let T (a : Fin M) : Equiv.Perm (Obs W M) :=
    Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodCongr (Equiv.refl W) (Equiv.addRight a))
  refine score_eq _ hp T fun a i z => ?_
  rw [row_atom, row_atom]
  rcases z with b | ⟨x,u⟩
  · exact (prob_blank D P _ b).trans (prob_blank D P _ b).symm
  · change prob D P (i+a) (.inr (x,u+a)) = _
    simp [add_sub_add_right_eq_sub]

/-- Reference mass at a blank or an informative observation. -/
def reference : Obs W M → ℝ
  | .inl _ => 1 - D.rate
  | .inr (x,_) => (M : ℝ)⁻¹ * (D.rate * P.val x)

theorem mean_atom (z : Obs W M) :
    ((row D P hn).meanLaw : Measure (Obs W M)).real {z} = reference D P z := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  rw [measureReal_def]
  change ((∑ i, ENNReal.ofReal (M : ℝ)⁻¹ • ((row D P hn).R i : Measure (Obs W M))) {z}).toReal = _
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hM).le,
    ← measureReal_def, row_atom, ← Finset.mul_sum]
  rcases z with a | ⟨x,u⟩
  · simp only [prob_blank, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hM.ne', reference]
  · simp only [prob_word, reference]
    exact congrArg ((M : ℝ)⁻¹ * ·) (sum_test D P x (Equiv.subRight u))

/-- A fixed version of the likelihood vector, independent of P. -/
def density : Obs W M → Fin M → ℝ
  | .inl _, _ => 1
  | .inr (x,u), i => if i - u ∈ D.sets x then M / (q : ℝ) else 0

theorem row_likelihood (z : Obs W M) (hz : reference D P z ≠ 0) :
    (fun i => (row D P hn).letterDensity (row D P hn).meanLaw i z) = density D z := by
  funext i
  have h := Measure.setIntegral_toReal_rnDeriv ((row D P hn).ac_meanLaw i) {z}
  rw [integral_singleton, smul_eq_mul, mean_atom, row_atom] at h
  apply mul_left_cancel₀ hz
  rw [Experiment.letterDensity, h]
  rcases z with b | ⟨x,u⟩
  · simp [density, reference]
  · simp only [density, prob_word, reference]
    split
    · have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
      field_simp
    · rw [mul_zero]

abbrev Query (W : Type*) (M : ℕ) := Obs W M → (Fin M → ℝ) → ℝ

def coeff (f : Query W M) (x : W) : ℝ :=
  ∑ u, (M : ℝ)⁻¹ * D.rate * f (.inr (x,u)) (density D (.inr (x,u)))

/-- Arbitrary exact scalar queries are affine in the hidden distribution.
In particular this holds for unbounded query classes and distributions with zero entries. -/
theorem row_query (f : Query W M) :
    (∫ z, f z (fun i => (row D P hn).letterDensity (row D P hn).meanLaw i z)
      ∂((row D P hn).meanLaw : Measure (Obs W M))) =
    (1 - D.rate) * f (.inl ()) (fun _ => 1) + ∑ x, P.val x * coeff D f x := by
  rw [integral_fintype Integrable.of_finite]
  trans ∑ z, reference D P z * f z (density D z)
  · refine sum_congr rfl fun z _ => ?_
    rw [smul_eq_mul, mean_atom]
    by_cases hz : reference D P z = 0
    · simp [hz]
    · rw [row_likelihood D P hn z hz]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [coeff, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [reference]
  ring

theorem row_overlap (i j : Fin M) :
    1 - D.rate ≤ (row D P hn).letterOverlap (row D P hn).meanLaw i j := by
  rw [Experiment.letterOverlap, row_query D P hn (fun _ v => min (v i) (v j))]
  simp only [min_self, mul_one]
  refine le_add_of_nonneg_right (sum_nonneg fun x _ => mul_nonneg (P.nonneg x)
    (sum_nonneg fun u _ => mul_nonneg (mul_nonneg (by positivity) D.bounds.1) ?_))
  have h (k : Fin M) : 0 ≤ density D (.inr (x,u)) k := by
    simp only [density]
    split <;> positivity
  exact le_min (h i) (h j)

end
end MinimaxTesting.Mask
