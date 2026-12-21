import Statement
import Statement.Realization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Additive precision and finite termination

A scalar query is an expectation under the uniform one-observation mixture.
It can read the observation and the full vector of likelihoods with respect
to this mixture. On the reveal family every real-valued query is integrable.
-/

set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Precision
noncomputable section
open Realization

variable {n M : ℕ}

def mean (E : Experiment ℕ n M) : Measure ℕ :=
  ∑ i, ENNReal.ofReal (M : ℝ)⁻¹ • (E.R i : Measure ℕ)

theorem cast_pos (hm : 2 ≤ M) : (0 : ℝ) < M := by
  exact_mod_cast (show 0 < M by omega)

instance mean_prob (E : Experiment ℕ n M) : IsProbabilityMeasure (mean E) := by
  constructor
  have hp := cast_pos E.M_ge_two
  simp only [mean, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp [hp.ne']

theorem ac_mean (E : Experiment ℕ n M) (i : Fin M) : (E.R i : Measure ℕ) ≪ mean E := by
  have hp := cast_pos E.M_ge_two
  intro s hs
  rw [mean, sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)] at hs
  have h := hs i (Finset.mem_univ _)
  rw [smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne'

theorem mean_real (E : Experiment ℕ n M) (s : Set ℕ) :
    (mean E).real s = (M : ℝ)⁻¹ * ∑ i, (E.R i : Measure ℕ).real s := by
  simp only [mean, measureReal_def, sum_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)), Finset.mul_sum]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹)]

def likelihood (E : Experiment ℕ n M) (x : ℕ) (i : Fin M) : ℝ :=
  ((E.R i : Measure ℕ).rnDeriv (mean E) x).toReal

theorem likelihood_mass (E : Experiment ℕ n M) (x : ℕ) (i : Fin M) :
    (M : ℝ)⁻¹ * (∑ j, (E.R j : Measure ℕ).real {x}) * likelihood E x i =
      (E.R i : Measure ℕ).real {x} := by
  rw [← mean_real]
  have h := Measure.setIntegral_toReal_rnDeriv (ac_mean E i) {x}
  rw [integral_singleton, smul_eq_mul] at h
  exact h

/-- No uniform bound on the integrand is assumed. -/
structure Query (M : ℕ) where
  f : ℕ → (Fin M → ℝ) → ℝ
  tol : ℝ
  pos : 0 < tol

def value (E : Experiment ℕ n M) (q : Query M) : ℝ :=
  ∫ x, q.f x (likelihood E x) ∂mean E

def common (q : Query M) := q.f 0 (fun _ => 1)

def privateMean (q : Query M) :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, q.f (i.val + 1) (fun j => if j = i then (M : ℝ) else 0)

section Reveal

variable (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)

theorem private_mass (i j : Fin M) :
    ((reveal hn hm t ht).R j : Measure ℕ).real {i.val + 1} =
      if j = i then 1 - t else 0 := by
  by_cases h : j = i
  · subst j
    simp [measureReal_def, reveal, smul_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  · have h' : j.val ≠ i.val := fun he => h (Fin.ext he)
    simp [measureReal_def, reveal, smul_apply, h, h']

theorem blank_density (hp : t ≠ 0) :
    likelihood (reveal hn hm t ht) 0 = fun _ => 1 := by
  funext i
  have h := likelihood_mass (reveal hn hm t ht) 0 i
  have h0 (j : Fin M) : ((reveal hn hm t ht).R j : Measure ℕ).real {0} = t := by
    simp [measureReal_def, reveal, smul_apply, ENNReal.toReal_ofReal ht.1]
  simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (cast_pos hm).ne', one_mul] at h
  exact mul_left_cancel₀ hp (h.trans (mul_one _).symm)

theorem private_density (hp : 1 - t ≠ 0) (i : Fin M) :
    likelihood (reveal hn hm t ht) (i.val + 1) = fun j => if j = i then (M : ℝ) else 0 := by
  funext j
  have h := likelihood_mass (reveal hn hm t ht) (i.val + 1) j
  simp only [private_mass, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (cast_pos hm).ne') hp)
  rw [h]
  split
  · rw [mul_right_comm, inv_mul_cancel₀ (cast_pos hm).ne', one_mul]
  · rw [mul_zero]

theorem reveal_eval (q : Query M) :
    value (reveal hn hm t ht) q = t * common q + (1 - t) * privateMean q := by
  let E := reveal hn hm t ht
  let f := fun x => q.f x (likelihood E x)
  have hi (x : ℕ) (a : ℝ) : Integrable f (ENNReal.ofReal a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hp (i : Fin M) : Integrable f (E.R i : Measure ℕ) :=
    (hi 0 t).add_measure (hi _ (1-t))
  have hval (i : Fin M) :
      (∫ x, f x ∂(E.R i : Measure ℕ)) = t * common q +
        (1 - t) * q.f (i.val + 1) (fun j => if j = i then (M : ℝ) else 0) := by
    change (∫ x, f x ∂(ENNReal.ofReal t • Measure.dirac 0 +
      ENNReal.ofReal (1-t) • Measure.dirac (i.val+1))) = _
    rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
    congr 1
    · by_cases h : t = 0
      · simp [h]
      · simp only [f, E, blank_density hn hm t ht h, common]
    · by_cases h : 1 - t = 0
      · simp [h]
      · simp only [f, E, private_density hn hm t ht h i]
  change (∫ x, f x ∂mean E) = _
  rw [mean, integral_finsetSum_measure (fun i _ =>
    (hp i).smul_measure (ENNReal.ofReal_ne_top (r := (M : ℝ)⁻¹)))]
  simp only [integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (cast_pos hm).le), hval, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_add, mul_left_comm, ← mul_assoc (M : ℝ)⁻¹, inv_mul_cancel₀ (cast_pos hm).ne', one_mul, mul_left_comm (M : ℝ)⁻¹]
  rfl

end Reveal


open Filter Topology

/-- A fixed readout scheme for the answer alphabet. In particular, a precision
request may specify a finite number of fractional bits. -/
def Enough {A : Type*} (read : Query M → A → ℝ) : Prop :=
  ∀ q x, ∃ a, |read q a - x| < q.tol

def Fits {A : Type*} (read : Query M → A → ℝ) (E : Experiment ℕ n M)
    (o : Query M → A) : Prop :=
  ∀ q, |read q (o q) - value E q| ≤ q.tol

/-- A halting deterministic run only consults finitely many entries. No uniform
bound, continuity in the answers, or restriction on postprocessing is assumed. -/
def FiniteAt {A B : Type*} (run : (Query M → A) → B) (o : Query M → A) : Prop :=
  ∃ s : Finset (Query M), ∀ b, (∀ q ∈ s, b q = o q) → run b = run o

/-- A single family of total oracles, independent of the procedure and of
any random seed. Each finite set of entries eventually agrees exactly. -/
theorem patch {A : Type*} {read : Query M → A → ℝ} (hr : Enough read)
    (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (o : Query M → A)
    (ho : ∀ q, |read q (o q) - value (reveal hn hm t ht) q| < q.tol) :
    ∃ b : ℝ → Query M → A,
      (∀ u (hu : u ∈ Set.Icc (0 : ℝ) 1), Fits read (reveal hn hm u hu) (b u)) ∧
      ∀ s : Finset (Query M), ∀ᶠ u in 𝓝 t, ∀ q ∈ s, b u q = o q := by
  let v := fun (u : ℝ) (q : Query M) => u * common q + (1-u) * privateMean q
  choose a ha using fun (u : ℝ) (q : Query M) => hr q (v u q)
  let b := fun u (q : Query M) =>
    if |read q (o q) - v u q| < q.tol then o q else a u q
  refine ⟨b, ?_, ?_⟩
  · intro u hu q
    rw [reveal_eval]
    unfold b
    split
    · next h => exact h.le
    · exact (ha u q).le
  intro s
  rw [eventually_all_finset]
  intro q _
  have hc : ContinuousAt (fun u : ℝ => |read q (o q) - v u q|) t :=
    (continuousAt_const.sub ((continuousAt_id.mul continuousAt_const).add
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const))).abs
  have ht' : |read q (o q) - v t q| < q.tol := by
    simpa only [v, reveal_eval] using ho q
  filter_upwards [hc.eventually_lt continuousAt_const ht'] with u hu
  exact ite_eq_left hu

/-- The outputs possible near any point include the one on any finite,
strictly interior transcript at that point. -/
theorem stable {A B : Type*} {read : Query M → A → ℝ} (hr : Enough read)
    (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (run : (Query M → A) → B) (o : Query M → A)
    (ho : ∀ q, |read q (o q) - value (reveal hn hm t ht) q| < q.tol)
    (hfin : FiniteAt run o) :
    ∀ᶠ u in 𝓝 t, ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      ∃ b, Fits read (reveal hn hm u hu) b ∧ run b = run o := by
  obtain ⟨s, hs⟩ := hfin
  obtain ⟨b, hb, he⟩ := patch hr hn hm t ht o ho
  filter_upwards [he s] with u hu'
  exact fun hu => ⟨b u, hb u hu, hs _ hu'⟩

def Accurate (E : Experiment ℕ n M) (z : ℝ) : Prop :=
  1 - Real.sqrt (1 - E.minimaxRisk) ≤ z ∧ z ≤ E.minimaxRisk

/-- A weaker promise than finite accuracy, requiring only separation of
exactly zero risk from all positive risks. -/
def Separates (E : Experiment ℕ n M) (z : ℝ) : Prop :=
  0 < z ↔ 0 < E.minimaxRisk

theorem Accurate.separates {E : Experiment ℕ n M} {z : ℝ} (hz : Accurate E z) :
    Separates E z := by
  exact ⟨fun h => h.trans_le hz.2, fun h =>
    (half_pos h).trans_le (E.sqrt_accuracy.trans hz.1)⟩

def zeroInput (hn : 0 < n) (hm : 2 ≤ M) := reveal hn hm 0 ⟨le_rfl, zero_le_one⟩

theorem risk_zero (hn : 0 < n) (hm : 2 ≤ M) :
    (zeroInput hn hm).minimaxRisk = 0 := by
  rw [zeroInput, reveal_risk, zero_pow hn.ne', zero_mul]

theorem risk_pos (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < t) : 0 < (reveal hn hm t ht).minimaxRisk := by
  rw [reveal_risk]
  exact mul_pos (pow_pos hp n) (sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < M by omega))))

theorem no_separation {A : Type*} {read : Query M → A → ℝ} (hr : Enough read)
    (hn : 0 < n) (hm : 2 ≤ M) (run : (Query M → A) → ℝ)
    (o : Query M → A)
    (ho : ∀ q, |read q (o q) - value (zeroInput hn hm) q| < q.tol)
    (hfin : FiniteAt run o) :
    ¬ ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) b,
      Fits read (reveal hn hm t ht) b → Separates (reveal hn hm t ht) (run b) := by
  intro h
  have hz : Separates (zeroInput hn hm) (run o) :=
    h 0 ⟨le_rfl, zero_le_one⟩ o (fun q => (ho q).le)
  have he := stable hr hn hm 0 ⟨le_rfl, zero_le_one⟩ run o ho hfin
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (gt_mem_nhds zero_lt_one : Set.Iio (1 : ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds
  obtain ⟨t, ht, hlt, hgt⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (hsmall.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))))).exists
  have hu : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hgt, hlt.le⟩
  obtain ⟨b, hb, hrun⟩ := ht hu
  have hp := (h t hu b hb).mpr (risk_pos hn hm t hu hgt)
  rw [hrun] at hp
  exact (lt_irrefl _) ((hz.mp hp).trans_eq (risk_zero hn hm))

/-- Even finite dependence at the single exact zero-input oracle is impossible.
The conclusion already holds when correctness is required only for reveals. -/
theorem obstruction (hn : 0 < n) (hm : 2 ≤ M) (run : (Query M → ℝ) → ℝ)
    (hfin : FiniteAt run (value (zeroInput hn hm))) :
    ¬ ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) b,
      Fits (fun _ x => x) (reveal hn hm t ht) b →
      Accurate (reveal hn hm t ht) (run b) := by
  have hr : Enough (M := M) (fun _ (x : ℝ) => x) := by
    intro q x
    exact ⟨x, by simpa using q.pos⟩
  intro h
  exact no_separation hr hn hm run _ (fun q => by simpa using q.pos) hfin
    (fun t ht b hb => (h t ht b hb).separates)


/-- The exact scalar displacement on this family, including arbitrarily
rescaled queries. -/
theorem displacement (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (q : Query M) :
    |value (zeroInput hn hm) q - value (reveal hn hm t ht) q| =
      t * |common q - privateMean q| := by
  rw [zeroInput, reveal_eval, reveal_eval, abs_sub_comm]
  have h : t * common q + (1-t) * privateMean q -
      (0 * common q + (1-0) * privateMean q) = t * (common q - privateMean q) := by ring
  rw [h, abs_mul, abs_of_nonneg ht.1]

def Normal (q : Query M) : Prop := ∀ x d, |q.f x d| ≤ 1

theorem Normal.slope {q : Query M} (h : Normal q) (hm : 2 ≤ M) :
    |common q - privateMean q| ≤ 2 := by
  have hp := cast_pos hm
  have hb : |privateMean q| ≤ 1 := by
    unfold privateMean
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
    calc
      _ ≤ (M : ℝ)⁻¹ * ∑ _ : Fin M, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun i _ => h _ _))) (inv_nonneg.mpr hp.le)
      _ = 1 := by simp [hp.ne']
  exact (abs_sub _ _).trans ((add_le_add (h _ _) hb).trans (by norm_num))

/-- For correctness on just a pair, a query on the exact zero transcript
must have a tolerance smaller than that query's actual displacement. -/
theorem needed (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < t) (run : (Query M → ℝ) → ℝ) (s : Finset (Query M))
    (hs : ∀ b, (∀ q ∈ s, b q = value (zeroInput hn hm) q) →
      run b = run (value (zeroInput hn hm)))
    (h0 : Separates (zeroInput hn hm) (run (value (zeroInput hn hm))))
    (htest : ∀ b, Fits (fun _ x => x) (reveal hn hm t ht) b →
      Separates (reveal hn hm t ht) (run b)) :
    ∃ q ∈ s, q.tol < t * |common q - privateMean q| ∧
      (Normal q → q.tol < 2 * t) := by
  have hex : ∃ q ∈ s, q.tol < t * |common q - privateMean q| := by
    by_contra! h
    let b := fun q => if q ∈ s then value (zeroInput hn hm) q else value (reveal hn hm t ht) q
    have hb : Fits (fun _ x => x) (reveal hn hm t ht) b := by
      intro q
      by_cases hq : q ∈ s
      · simp only [b, ite_eq_left hq, displacement]
        exact h q hq
      · simpa [b, hq] using q.pos.le
    have hpos := (htest b hb).mpr (risk_pos hn hm t ht hp)
    rw [hs b (fun q hq => ite_eq_left hq)] at hpos
    exact (lt_irrefl _) ((h0.mp hpos).trans_eq (risk_zero hn hm))
  obtain ⟨q,hq,hlt⟩ := hex
  refine ⟨q,hq,hlt,fun hnorm => ?_⟩
  rw [mul_comm (2 : ℝ)]
  exact hlt.trans_le (mul_le_mul_of_nonneg_left (hnorm.slope hm) hp.le)

/-- A bounded query with maximal displacement. -/
def signQuery (M : ℕ) (δ : ℝ) (hd : 0 < δ) : Query M :=
  ⟨fun x _ => if x = 0 then 1 else -1, δ, hd⟩

theorem maximal (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (δ : ℝ) (hd : 0 < δ) :
    let q := signQuery M δ hd
    Normal q ∧ |value (zeroInput hn hm) q - value (reveal hn hm t ht) q| = 2 * t := by
  intro q
  constructor
  · intro x _
    by_cases h : x = 0 <;> simp [q, signQuery, h]
  · rw [displacement]
    have h : privateMean q = -1 := by simp [privateMean, q, signQuery, (cast_pos hm).ne']
    rw [h]
    change t * |(1 : ℝ) - -1| = 2 * t
    norm_num [mul_comm]


/-- In addition to finite accuracy the recovered score controls success
multiplicatively. -/
def Recovered (E : Experiment ℕ n M) (z : ℝ) : Prop :=
  Accurate E z ∧ 1 - z ≤ 2 * (1 - E.minimaxRisk)

theorem relative_recovery (E : Experiment ℕ n M) (z : ℝ)
    (hlo : (1 - (M : ℝ)⁻¹ / 2) * E.minimaxRisk ≤ z) (hhi : z ≤ E.minimaxRisk) :
    Recovered E z := by
  have hr := E.minimaxRisk_mem
  have hc := ceiling E
  have hi : 0 ≤ (M : ℝ)⁻¹ := by positivity
  have hs : (1 - (M : ℝ)⁻¹ / 2)^2 ≤ 1 := by
    have hb : (M : ℝ)⁻¹ ≤ 1 := by linarith [hr.1]
    nlinarith
  have hu := (mul_le_of_le_one_right hr.1 hs).trans hc
  have hv := mul_nonneg hr.1 (sub_nonneg.mpr hu)
  have hroot := Real.le_sqrt_of_sq_le
    (show (1 - (1 - (M : ℝ)⁻¹ / 2) * E.minimaxRisk)^2 ≤ 1 - E.minimaxRisk by
      linarith)
  refine ⟨⟨by linarith, hhi⟩, ?_⟩
  nlinarith [mul_le_of_le_one_left hi hr.2]

/-- One lower endpoint, with a stopping test using observable numbers only. -/
theorem recovery_step (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (a δ : ℝ) (hd : 0 < δ) (hlo : a ≤ t) (hhi : t ≤ a + 2 * δ)
    (hstop : 4 * (n : ℝ) * M * δ ≤ a) :
    Recovered (reveal hn hm t ht) (a^n * (1 - (M : ℝ)⁻¹)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' := cast_pos hm
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hstop
  have hp := ha.trans_le hlo
  have hc : 0 ≤ 1 - (M : ℝ)⁻¹ := sub_nonneg.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < M by omega))).le
  apply relative_recovery
  · have hratio : 1 - (M : ℝ)⁻¹ / 2 ≤ 1 + (n : ℝ) * (a / t - 1) := by
      have hgap : (n : ℝ) * (1 - a / t) ≤ (M : ℝ)⁻¹ / 2 := by
        rw [one_sub_div hp.ne', ← mul_div_assoc, div_le_iff₀ hp,
          div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
          inv_mul_eq_div, le_div_iff₀ hm']
        have h := mul_le_mul_of_nonneg_right (show t-a ≤ 2*δ by linarith)
          (show 0 ≤ (n : ℝ) * 2 * M by positivity)
        linarith
      linarith
    have hpow := hratio.trans (one_add_mul_sub_le_pow
      (show -1 ≤ a / t by linarith [div_pos ha hp]) n)
    rw [div_pow, le_div_iff₀ (pow_pos hp _)] at hpow
    rw [reveal_risk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow hc
  · rw [reveal_risk]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hlo n) hc

def blankQuery (M k : ℕ) : Query M :=
  ⟨fun x _ => if x = 0 then 1 else 0, (1 / 2 : ℝ)^k, by positivity⟩

theorem blank_value (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) : value (reveal hn hm t ht) (blankQuery M k) = t := by
  simp [reveal_eval, common, privateMean, blankQuery]

def lower (o : Query M → ℝ) (k : ℕ) : ℝ :=
  o (blankQuery M k) - (blankQuery M k).tol

def Stop (n : ℕ) (o : Query M → ℝ) (k : ℕ) : Prop :=
  4 * (n : ℝ) * M * (blankQuery M k).tol ≤ lower o k

/-- The exact zero flag permits immediate return of zero. For positive mass
halving the tolerance terminates. The first stopping index is at most any k
with 2⁻ᵏ ≤ t/(4nM+2). -/
theorem recovery (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (o : Query M → ℝ) (ho : Fits (fun _ x => x) (reveal hn hm t ht) o) :
    (t = 0 → Recovered (reveal hn hm t ht) 0) ∧
    (0 < t →
      (∃ k, Stop n o k) ∧
      (∀ k, (1 / 2 : ℝ)^k ≤ t / (4 * (n : ℝ) * M + 2) → Stop n o k) ∧
      (∀ k, Stop n o k →
        Recovered (reveal hn hm t ht) ((lower o k)^n * (1 - (M : ℝ)⁻¹)))) := by
  constructor
  · intro hz
    subst t
    simp [Recovered, Accurate, reveal_risk, zero_pow hn.ne']
  intro hp
  have hb (k : ℕ) : lower o k ≤ t ∧ t ≤ lower o k + 2 * (blankQuery M k).tol := by
    have h := ho (blankQuery M k)
    rw [blank_value, abs_le] at h
    unfold lower
    constructor <;> linarith
  have hstop (k : ℕ) (hk : (1 / 2 : ℝ)^k ≤ t / (4 * (n : ℝ) * M + 2)) : Stop n o k := by
    rw [le_div_iff₀ (by positivity)] at hk
    change (blankQuery M k).tol * (4 * (n : ℝ) * M + 2) ≤ t at hk
    unfold Stop
    linarith [(hb k).2]
  refine ⟨?_, hstop, fun k h => recovery_step hn hm t ht _ _ (blankQuery M k).pos
    (hb k).1 (hb k).2 h⟩
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨k,hk⟩ := (hlim.eventually (Iio_mem_nhds
    (by positivity : (0 : ℝ) < t / (4 * (n : ℝ) * M + 2)))).exists
  exact ⟨k, hstop k (le_of_lt hk)⟩


/-- A seed is drawn from P independently of the experiment and the oracle.
Only the positive-output event needs to be measurable. The success guarantee
concerns every fixed admissible oracle, with no access to the seed. -/
theorem randomized {A Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {read : Query M → A → ℝ} (hr : Enough read)
    (hn : 0 < n) (hm : 2 ≤ M) (run : Ω → (Query M → A) → ℝ)
    (o : Query M → A)
    (ho : ∀ q, |read q (o q) - value (zeroInput hn hm) q| < q.tol)
    (hfin : ∀ᵐ w ∂P, FiniteAt (run w) o)
    (hmeas : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) b,
      Fits read (reveal hn hm t ht) b → MeasurableSet {w | 0 < run w b})
    (p : ℝ) (hp : 1/2 < p) :
    ¬ ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) b,
      Fits read (reveal hn hm t ht) b →
      p ≤ P.real {w | Separates (reveal hn hm t ht) (run w b)} := by
  intro h
  let S := fun b => {w | 0 < run w b}
  let f := fun b => (S b).indicator (fun _ => (1 : ℝ))
  have hz : Fits read (zeroInput hn hm) o := fun q => (ho q).le
  have hs : MeasurableSet (S o) := hmeas 0 ⟨le_rfl, zero_le_one⟩ o hz
  have hi (b) (hb : MeasurableSet (S b)) : (∫ w, f b w ∂P) = P.real (S b) := by
    unfold f
    rw [integral_indicator_const _ hb, smul_eq_mul, mul_one]
  have hzero : p ≤ P.real (S o)ᶜ := by
    refine le_trans (h 0 ⟨le_rfl, zero_le_one⟩ o hz) (measureReal_mono ?_)
    intro w hw
    exact fun hw' => (lt_irrefl _) ((hw.mp hw').trans_eq (risk_zero hn hm))
  rw [measureReal_compl hs, probReal_univ] at hzero
  obtain ⟨b,hb,he⟩ := patch hr hn hm 0 ⟨le_rfl,zero_le_one⟩ o ho
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    exact ⟨ht, le_of_lt ht'⟩
  have htend : Tendsto (fun t => ∫ w, f (b t) w ∂P) (𝓝[>] (0 : ℝ)) (𝓝 (∫ w, f o w ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hu] with t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      exact (measurable_const.indicator (hmeas t ht' _ (hb t ht'))).aestronglyMeasurable
    · exact .of_forall fun t => .of_forall fun w => by
        by_cases hw : w ∈ S (b t) <;> simp [f, hw]
    · filter_upwards [hfin] with w hw
      obtain ⟨s,hws⟩ := hw
      apply tendsto_const_nhds.congr'
      filter_upwards [(he s).filter_mono nhdsWithin_le_nhds] with t ht
      simp [f, S, Set.indicator, hws _ ht]
  have hpos : p ≤ ∫ w, f o w ∂P := by
    apply ge_of_tendsto htend
    filter_upwards [hu] with t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [hi _ (hmeas t ht' _ (hb t ht'))]
    refine le_trans (h t ht' _ (hb t ht')) (measureReal_mono ?_)
    exact fun w hw => hw.mpr (risk_pos hn hm t ht' ht.1)
  rw [hi o hs] at hpos
  linarith


/-- Even a zero flag does not settle exact closed threshold predicates.
All masses here, including both perturbations, are strictly between zero and one. -/
theorem boundary (hn : 0 < n) (hm : 2 ≤ M) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (run : (Query M → ℝ) → Prop)
    (hfin : FiniteAt run (value (reveal hn hm t ⟨ht.1.le, ht.2.le⟩))) :
    let r := (reveal hn hm t ⟨ht.1.le, ht.2.le⟩).minimaxRisk
    (¬ ∀ (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) b,
      Fits (fun _ x => x) (reveal hn hm u ⟨hu.1.le, hu.2.le⟩) b →
      (run b ↔ (reveal hn hm u ⟨hu.1.le, hu.2.le⟩).minimaxRisk ≤ r)) ∧
    (¬ ∀ (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) b,
      Fits (fun _ x => x) (reveal hn hm u ⟨hu.1.le, hu.2.le⟩) b →
      (run b ↔ r ≤ (reveal hn hm u ⟨hu.1.le, hu.2.le⟩).minimaxRisk)) := by
  intro r
  have hr : Enough (M := M) (fun _ (x : ℝ) => x) := by
    intro q x
    exact ⟨x, by simpa using q.pos⟩
  let E := reveal hn hm t ⟨ht.1.le, ht.2.le⟩
  have hf : Fits (fun _ x => x) E (value E) := fun q => by simpa using q.pos.le
  have he := stable hr hn hm t ⟨ht.1.le,ht.2.le⟩ run (value E)
    (fun q => by simpa [E] using q.pos) hfin
  have near : ∀ᶠ u in 𝓝 t, u ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhds ht.1 ht.2
  have hp : 0 < 1 - (M : ℝ)⁻¹ := sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < M by omega)))
  constructor
  · intro h
    have h0 := (h t ht _ hf).mpr le_rfl
    obtain ⟨u, ⟨hpert, hu⟩, hgt⟩ := (((he.and near).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Set.Ioi t))).exists
    obtain ⟨b,hb,heq⟩ := hpert ⟨hu.1.le, hu.2.le⟩
    have hle := (h u hu b hb).mp (heq.symm ▸ h0)
    unfold r at hle
    rw [reveal_risk, reveal_risk] at hle
    exact (not_lt_of_ge hle)
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hgt ht.1.le hn.ne') hp)
  · intro h
    have h0 := (h t ht _ hf).mpr le_rfl
    obtain ⟨u, ⟨hpert, hu⟩, hlt⟩ := (((he.and near).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Set.Iio t))).exists
    obtain ⟨b,hb,heq⟩ := hpert ⟨hu.1.le, hu.2.le⟩
    have hle := (h u hu b hb).mp (heq.symm ▸ h0)
    unfold r at hle
    rw [reveal_risk, reveal_risk] at hle
    exact (not_lt_of_ge hle)
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hu.1.le hn.ne') hp)


/-- A single target for independent replay. The negative claims concern only
the specified access to the laws. The constructive claim is for reveals only. -/
theorem results (hn : 0 < n) (hm : 2 ≤ M) :
    (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) q,
      value (reveal hn hm t ht) q = t * common q + (1 - t) * privateMean q) ∧
    (∀ run : (Query M → ℝ) → ℝ, FiniteAt run (value (zeroInput hn hm)) →
      ¬ ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) b, Fits (fun _ x => x) (reveal hn hm t ht) b →
        Accurate (reveal hn hm t ht) (run b)) ∧
    (∀ {A : Type*} {read : Query M → A → ℝ}, Enough read →
      ∀ (run : (Query M → A) → ℝ) (o : Query M → A),
        (∀ q, |read q (o q) - value (zeroInput hn hm) q| < q.tol) →
        FiniteAt run o →
        ¬ ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) b, Fits read (reveal hn hm t ht) b →
          Separates (reveal hn hm t ht) (run b)) ∧
    (∀ {A Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {read : Query M → A → ℝ}, Enough read →
      ∀ (run : Ω → (Query M → A) → ℝ) (o : Query M → A),
        (∀ q, |read q (o q) - value (zeroInput hn hm) q| < q.tol) →
        (∀ᵐ w ∂P, FiniteAt (run w) o) →
        (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) b,
          Fits read (reveal hn hm t ht) b → MeasurableSet {w | 0 < run w b}) →
        ∀ p : ℝ, 1/2 < p →
        ¬ ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) b, Fits read (reveal hn hm t ht) b →
          p ≤ P.real {w | Separates (reveal hn hm t ht) (run w b)}) ∧
    (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), 0 < t →
      ∀ (run : (Query M → ℝ) → ℝ) (s : Finset (Query M)),
        (∀ b, (∀ q ∈ s, b q = value (zeroInput hn hm) q) →
          run b = run (value (zeroInput hn hm))) →
        Separates (zeroInput hn hm) (run (value (zeroInput hn hm))) →
        (∀ b, Fits (fun _ x => x) (reveal hn hm t ht) b →
          Separates (reveal hn hm t ht) (run b)) →
        ∃ q ∈ s, q.tol < t * |common q - privateMean q| ∧
          (Normal q → q.tol < 2 * t)) ∧
    (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) δ (hd : 0 < δ),
      let q := signQuery M δ hd
      Normal q ∧ |value (zeroInput hn hm) q - value (reveal hn hm t ht) q| = 2 * t) ∧
    (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1) o, Fits (fun _ x => x) (reveal hn hm t ht) o →
      (t = 0 → Recovered (reveal hn hm t ht) 0) ∧
      (0 < t → (∃ k, Stop n o k) ∧
        (∀ k, (1 / 2 : ℝ)^k ≤ t / (4 * (n : ℝ) * M + 2) → Stop n o k) ∧
        (∀ k, Stop n o k →
          Recovered (reveal hn hm t ht) ((lower o k)^n * (1 - (M : ℝ)⁻¹))))) ∧
    (∀ t (ht : t ∈ Set.Ioo (0 : ℝ) 1) (run : (Query M → ℝ) → Prop),
      FiniteAt run (value (reveal hn hm t ⟨ht.1.le, ht.2.le⟩)) →
      let r := (reveal hn hm t ⟨ht.1.le, ht.2.le⟩).minimaxRisk
      (¬ ∀ u (hu : u ∈ Set.Ioo (0 : ℝ) 1) b,
        Fits (fun _ x => x) (reveal hn hm u ⟨hu.1.le, hu.2.le⟩) b →
        (run b ↔ (reveal hn hm u ⟨hu.1.le, hu.2.le⟩).minimaxRisk ≤ r)) ∧
      (¬ ∀ u (hu : u ∈ Set.Ioo (0 : ℝ) 1) b,
        Fits (fun _ x => x) (reveal hn hm u ⟨hu.1.le, hu.2.le⟩) b →
        (run b ↔ r ≤ (reveal hn hm u ⟨hu.1.le, hu.2.le⟩).minimaxRisk))) :=
  ⟨reveal_eval hn hm, obstruction hn hm, fun h => no_separation h hn hm,
    fun P _ _ h => randomized P h hn hm, needed hn hm, maximal hn hm,
    recovery hn hm, boundary hn hm⟩

end
end MinimaxTesting.Precision
