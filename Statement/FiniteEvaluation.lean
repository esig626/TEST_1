import Statement
import Statement.MomentPrecision
import Statement.GridMoments
import Statement.Certificate
import Statement.WeightGridTests

/-! A deterministic, finite, potentially very expensive enclosure. -/
set_option autoImplicit false
open MeasureTheory

namespace MinimaxTesting.Experiment
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {n M : ℕ} (E : Experiment X n M)

abbrev estimates (M k : ℕ) := Power.MomentSlots M (Power.rootPoly (M+2) k).natDegree → ℝ

def supplied (k : ℕ) (v : estimates M k) (ρ : ℝ) : Prop :=
  ∀ a, v a ∈ Set.Icc (0 : ℝ) 1 ∧ |v a - Power.slot (E.meanLaw : Measure X)
    (E.cappedRatio E.meanLaw M) (M+2) a.1.val a.2| ≤ ρ

def finiteObjective (_E : Experiment X n M) (k : ℕ) (v : estimates M k) (w : Weights M) : ℝ :=
  ((M : ℝ) + 1)^n * Power.evaluate w n (M+2) (Power.rootPoly (M+2) k) v

def finiteValue (N k : ℕ) (v : estimates M k) : ℝ :=
  1 - sInf (E.finiteObjective k v '' ↑(E.powerGrid N))

def valueRadius (n M k : ℕ) (η ρ : ℝ) : ℝ :=
  ((M : ℝ) + 1)^n * (η + Power.magnitude (Power.rootPoly (M+2) k) * (ρ * n))

def fullRadius (n M N k : ℕ) (η ρ : ℝ) : ℝ :=
  (M : ℝ) / ((N : ℝ) - M) + valueRadius n M k η ρ

theorem objective_error {k : ℕ} {v : estimates M k} {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hη : 0 ≤ η) (hk : ((M + 2 : ℕ) : ℝ) ≤ k * η ^ (M+2)) (hv : E.supplied k v ρ)
    (w : Weights M) :
    |E.finiteObjective k v w - E.powerIntegral E.meanLaw ((M : ℝ) + 2) w| ≤
      valueRadius n M k η ρ := by
  have hb : 0 < (M : ℝ) + 1 := by positivity
  have hm (i : Fin M) : Measurable (E.cappedRatio E.meanLaw M i) :=
    ((E.measurable_letterDensity E.meanLaw i).min measurable_const).div_const _
  have hf (i : Fin M) (x : X) : E.cappedRatio E.meanLaw M i x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_min ENNReal.toReal_nonneg hb.le) hb.le,
      (div_le_one hb).mpr (min_le_right _ _)⟩
  have he := Power.evaluate_error (E.meanLaw : Measure X) hm hf w n
    (show 0 < M+2 by omega) (Power.rootPoly (M+2) k) v hρ hv
  have ht := E.momentValue_error w hη hk
  rw [valueRadius, mul_add, add_comm (((M : ℝ) + 1)^n * η)]
  refine le_trans (abs_sub_le _ (E.momentValue k w) _) (add_le_add ?_ ?_)
  · rw [finiteObjective, momentValue, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb.le _)]
    exact mul_le_mul_of_nonneg_left he (pow_nonneg hb.le _)
  · rw [abs_sub_comm, abs_of_nonneg ht.1]
    exact ht.2

theorem finite_inf_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f g : α → ℝ) {δ : ℝ}
    (h : ∀ x, f x - g x ≤ δ) :
    sInf (f '' ↑s) - sInf (g '' ↑s) ≤ δ := by
  rw [sub_le_comm]
  apply le_csInf ((Finset.coe_nonempty.mpr hs).image g)
  rintro _ ⟨x,hx,rfl⟩
  have hl := csInf_le (s.finite_toSet.image f).bddBelow (Set.mem_image_of_mem f hx)
  linarith [h x]

theorem finite_error {N k : ℕ} {v : estimates M k} {η ρ : ℝ} (hN : M < N)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hk : ((M + 2 : ℕ) : ℝ) ≤ k * η ^ (M+2))
    (hv : E.supplied k v ρ) :
    |E.finiteValue N k v - E.fourierConverse E.meanLaw| ≤ fullRadius n M N k η ρ := by
  obtain ⟨hs,_,hl,hu⟩ := E.powerGrid_spec E.meanLaw E.meanLaw_spec.1 N hN
  let F := E.finiteObjective k v
  let G := E.powerIntegral E.meanLaw ((M : ℝ) + 2)
  have h (w : Weights M) := abs_le.mp (E.objective_error hρ hη hk hv w)
  have h1 := finite_inf_le hs F G (fun w => (h w).2)
  have h2 := finite_inf_le hs G F (δ := valueRadius n M k η ρ)
    (fun w => by dsimp only [F, G]; linarith [(h w).1])
  have hd : 0 ≤ (M : ℝ) / ((N : ℝ) - M) := hl.trans hu
  rw [E.fourierConverse_eq, finiteValue, fullRadius, abs_le]
  dsimp only [F, G] at h1 h2
  constructor <;> linarith

theorem finite_budget (n M : ℕ) {τ : ℝ} (ht : 0 < τ) :
    ∃ N k : ℕ, ∃ η ρ : ℝ, M < N ∧ 0 < η ∧ 0 < ρ ∧
      ((M + 2 : ℕ) : ℝ) ≤ k * η ^ (M+2) ∧ fullRadius n M N k η ρ ≤ τ := by
  let A := ((M : ℝ) + 1)^n
  have ha : 0 < A := by unfold A; positivity
  let η := τ / (4 * A)
  have hη : 0 < η := div_pos ht (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((M : ℝ) / (τ / 2) + M)
  obtain ⟨k,hk⟩ := exists_nat_gt (((M+2 : ℕ) : ℝ) / η ^ (M+2))
  let C := Power.magnitude (Power.rootPoly (M+2) k)
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ρ := η / (C * n + 1)
  have hρ : 0 < ρ := div_pos hη (by positivity)
  have hN' : (M : ℝ) / (τ / 2) < N - (M : ℝ) := lt_sub_iff_add_lt.mpr hN
  have hs : 0 < N - (M : ℝ) := lt_of_le_of_lt (by positivity) hN'
  refine ⟨N,k,η,ρ,by exact_mod_cast sub_pos.mp hs,hη,hρ,
    ((div_lt_iff₀ (by positivity : 0 < η ^ (M+2))).mp hk).le,?_⟩
  have hg : (M : ℝ) / (N - (M : ℝ)) ≤ τ/2 := by
    rw [div_le_iff₀ hs, mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < τ/2)).mp hN').le
  have hm : C * (ρ * n) ≤ η := by
    have he := div_mul_cancel₀ η (show C * n + 1 ≠ 0 by positivity)
    change ρ * (C * n + 1) = η at he
    nlinarith
  change (M : ℝ) / (N - (M : ℝ)) + A * (η + C * (ρ * n)) ≤ τ
  have he : η * (4 * A) = τ := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hm ha.le]

theorem finite_stop (i j : Fin M) (hij : i ≠ j) {a b N k : ℕ} {η ρ : ℝ}
    (ha : 32 * (M : ℝ) + 8 ≤ 2^a) (hb : (1/2 : ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (hN : M < N) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hk : ((M + 2 : ℕ) : ℝ) ≤ k * η ^ (M+2))
    (hδ : fullRadius n M N k η ρ ≤ (1/2 : ℝ)^(a+b*n))
    (v : estimates M k) (hv : E.supplied k v ρ) :
    E.stopped (E.finiteValue N k v) (fullRadius n M N k η ρ) :=
  E.stop_dyadic E.meanLaw E.meanLaw_spec.1 i j hij ha hb (E.finite_error hN hρ hη hk hv) hδ

end
end MinimaxTesting.Experiment
