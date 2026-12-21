import Statement

/-! A statistic carrying both densities preserves the frozen extended Rényi
divergence. The argument lifts the derivative and absolute continuity together. -/
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Classical
namespace MinimaxTesting.Direct
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {T : X → Y} {f g : Y → ℝ≥0∞}

theorem push_density (μ : Measure X) (hT : Measurable T) (hf : Measurable f) :
    (μ.withDensity (f ∘ T)).map T = (μ.map T).withDensity f := by
  ext1 s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hT]
  rfl

theorem sufficient (a : Set.Ioi (1 : ℝ)) (μ P Q : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hT : Measurable T) (hf : Measurable f) (hg : Measurable g)
    (hp : P = μ.withDensity (f ∘ T)) (hq : Q = μ.withDensity (g ∘ T)) :
    renyi a P Q = renyi a (P.map T) (Q.map T) := by
  by_cases hac : P.map T ≪ Q.map T
  · let d := (P.map T).rnDeriv (Q.map T)
    have hd : Measurable d := Measure.measurable_rnDeriv _ _
    have he : (μ.map T).withDensity (g * d) = (μ.map T).withDensity f := by
      rw [withDensity_mul _ hg hd, ← push_density μ hT hf, ← push_density μ hT hg,
        ← hp, ← hq]
      exact Measure.withDensity_rnDeriv_eq _ _ hac
    have he' := (withDensity_eq_iff_of_sigmaFinite (hg.mul hd).aemeasurable hf.aemeasurable).mp he
    have hr : Q.withDensity (d ∘ T) = P := by
      rw [hq, hp, ← withDensity_mul _ (hg.comp hT) (hd.comp hT)]
      exact withDensity_congr_ae (ae_of_ae_map hT.aemeasurable he')
    have ha : P ≪ Q := hr ▸ withDensity_absolutelyContinuous Q (d ∘ T)
    have hder : P.rnDeriv Q =ᵐ[Q] d ∘ T := by
      have hh := Measure.rnDeriv_withDensity Q (hd.comp hT)
      rw [hr] at hh
      exact hh
    unfold renyi
    rw [ite_eq_left hac, ite_eq_left ha, lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) hT]
    congr 2
    exact lintegral_congr_ae (hder.mono fun x hx => congrArg (fun z : ℝ≥0∞ => z ^ a.val) hx)
  · have h : ¬ P ≪ Q := fun h => hac (h.map hT)
    simp only [renyi, ite_eq_right h, ite_eq_right hac]

end
end MinimaxTesting.Direct
