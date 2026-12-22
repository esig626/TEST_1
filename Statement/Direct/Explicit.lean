import Statement
import Statement.Direct.Smooth
import Statement.Direct.Energy

/-! Recover the two extended Rényi integrals by scalar limits and Fourier
integrals. No inverse measure appears in the definition of the answer. -/
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace MinimaxTesting.Direct
noncomputable section
open Experiment
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ}

def unitWeight (c : Fin M) : Weights M where
  val i := if i = c then 1 else 0
  nonnegative i := by split <;> simp
  sum_one := by simp

variable (E : Experiment X n M)
def integralValue (u v : Weights M) (s : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (bounded E u v s (perturb k))

def divergence (u v : Weights M) (a : Set.Ioi (1 : ℝ)) : EReal :=
  (↑((a.val - 1)⁻¹) : EReal) * ENNReal.log (integralValue E u v (a.val - 1))

def term (ε : ℝ) (c : Fin M) (w : Weights M) (order : Set.Ioi (1 : ℝ)) : EReal :=
  let a := order.val
  max
    ((↑((1 - ε) ^ (a / (a - 1))) : EReal) *
      ↑(EReal.exp (-(divergence E (unitWeight c) w order))))
    (1 - (↑(ε ^ ((a - 1) / a)) : EReal) *
      ↑(EReal.exp ((↑((a - 1) / a) : EReal) * divergence E w (unitWeight c) order)))

def explicitValue : ℝ :=
  sInf {ε : ℝ | ε ∈ Set.Ioc (0 : ℝ) 1 ∧
    (⨆ w : Weights M, ∑ c : Fin M, ⨆ a : Set.Ioi (1 : ℝ), term E ε c w a) ≤ 1}

theorem ratio_mono {A B s : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : 0 ≤ s) :
    Monotone (fun k : ℕ => ENNReal.ofReal (ratio s (perturb k) A B)) := by
  intro i j hij
  have h : perturb j ≤ perturb i := by
    simp only [perturb, Nat.abs_cast]
    exact (inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1) (by gcongr))
  have hd : 0 < B + perturb j * (1 + A) :=
    add_pos_of_nonneg_of_pos hb (mul_pos (perturb_pos _) (by positivity))
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (div_nonneg ha (by have := perturb_pos i; positivity))
    (div_le_div_of_nonneg_left ha hd (by gcongr)) hs)

theorem ratio_sup {A B s : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : 0 ≤ s) :
    (⨆ k : ℕ, ENNReal.ofReal (ratio s (perturb k) A B)) =
      (ENNReal.ofReal A / ENNReal.ofReal B) ^ s := by
  apply iSup_eq_of_tendsto (ratio_mono ha hb hs)
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (B + perturb k * (1 + A)))
      atTop (𝓝 (ENNReal.ofReal B)) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((perturb_limit.mul_const (1 + A)).const_add B)
  have ht' := ENNReal.Tendsto.const_div (a := ENNReal.ofReal A) ht (Or.inr ENNReal.ofReal_ne_top)
  have hlim := (ENNReal.continuous_rpow_const (y := s)).continuousAt.tendsto.comp ht'
  refine hlim.congr' (.of_forall fun k => ?_)
  change (ENNReal.ofReal A / ENNReal.ofReal (B + perturb k * (1+A))) ^ s = ENNReal.ofReal (ratio s (perturb k) A B)
  have hd := add_pos_of_nonneg_of_pos hb (mul_pos (perturb_pos k)
    (show 0 < 1 + A by positivity))
  rw [ratio, ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg ha hd.le) hs,
    ENNReal.ofReal_div_of_pos hd]

theorem integralValue_eq (u v : Weights M) {s : ℝ} (hs : 0 ≤ s) :
    integralValue E u v s = ∫⁻ x,
      (ENNReal.ofReal (mass E u 0 x) / ENNReal.ofReal (mass E v 0 x)) ^ s ∂(E.mixture u) := by
  let f (k : ℕ) (x : Sample X n) := ENNReal.ofReal (body E u v s (perturb k) 0 x)
  have h (k : ℕ) : ENNReal.ofReal (bounded E u v s (perturb k)) =
      ∫⁻ x, f k x ∂(E.mixture u) := by
    rw [bounded_eq E u v hs (perturb_pos _)]
    exact ofReal_integral_eq_lintegral_ofReal
      (body_integrable E u v hs (perturb_pos _) le_rfl _)
      (.of_forall fun x => (body_bounds E u v hs (perturb_pos _) le_rfl x).1)
  have hm : Monotone f := fun _ _ hij x =>
    ratio_mono (mass_nonneg E u le_rfl x) (mass_nonneg E v le_rfl x) hs hij
  unfold integralValue
  simp_rw [h]
  rw [← lintegral_iSup (f := f) (fun k => (body_measurable E u v s (perturb k) 0).ennreal_ofReal) hm]
  exact lintegral_congr fun x =>
    ratio_sup (mass_nonneg E u le_rfl x) (mass_nonneg E v le_rfl x) hs

def refLaw := Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))

theorem mass_density (w : Weights M) :
    E.mixture w = (refLaw E).withDensity (fun x => ENNReal.ofReal (mass E w 0 x)) := by
  let f (i : Fin M) := fun x => ENNReal.ofReal (E.productDensity E.meanLaw i x)
  let d (i : Fin M) := ENNReal.ofReal (w.val i) • f i
  have hf (i) : Measurable (f i) := (E.measurable_productDensity E.meanLaw i).ennreal_ofReal
  have hd (i) : Measurable (d i) := (hf i).const_smul _
  have h : (fun x => ENNReal.ofReal (mass E w 0 x)) = ∑' i, d i := by
    rw [tsum_fintype]
    funext x
    simp only [mass, add_zero, Finset.sum_apply, d, Pi.smul_apply, smul_eq_mul, f,
      letterDensity, productDensity]
    change ENNReal.ofReal (∑ i, w.val i * E.productDensity E.meanLaw i x) = _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (w.nonnegative i) (E.productDensity_nonneg E.meanLaw i x))]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (w.nonnegative i)
  rw [h, withDensity_tsum hd, Measure.sum_fintype]
  unfold Experiment.mixture
  exact Finset.sum_congr rfl fun i _ => by
    rw [E.sampleLaw_withDensity E.meanLaw i (E.ac_meanLaw i), ← withDensity_smul _ (hf i)]
    rfl

theorem divergence_eq (u v : Weights M) (a : Set.Ioi (1 : ℝ)) :
    divergence E u v a = renyi a (E.mixture u) (E.mixture v) := by
  have : IsFiniteMeasure (refLaw E) := by unfold refLaw; infer_instance
  rw [divergence, integralValue_eq E u v (sub_nonneg.mpr a.property.le)]
  exact (renyi_energy a _ _ _ (mass_measurable E u 0).ennreal_ofReal
    (mass_measurable E v 0).ennreal_ofReal (mass_density E u) (mass_density E v)).symm

theorem unit_mixture (c : Fin M) : E.mixture (unitWeight c) = E.sampleLaw c := by
  rw [Experiment.mixture, Finset.sum_eq_single c]
  · simp [unitWeight]
  · intro i _ h
    simp [unitWeight, h]
  · simp

theorem term_eq (ε : ℝ) (c : Fin M) (w : Weights M) (a : Set.Ioi (1 : ℝ)) :
    term E ε c w a = contribution ε (E.sampleLaw c) (E.mixture w) a := by
  simp only [term, divergence_eq, unit_mixture, contribution]

theorem explicit_eq : explicitValue E = E.mixtureConverse := by
  simp only [explicitValue, term_eq, Experiment.mixtureConverse]

end
end MinimaxTesting.Direct
