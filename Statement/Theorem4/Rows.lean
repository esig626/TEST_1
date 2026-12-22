import Statement.Theorem4.Target
import Statement.Imports.LinearArithmetic

/-! Combine eventual finite experiments into one fixed family for Theorem 4(i). -/

set_option autoImplicit false
open MeasureTheory Filter
open scoped Classical ENNReal

namespace MinimaxTesting.Theorem4
noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X]

theorem count_log_five (n : ℕ) : count n (Real.log 5) = 5 ^ n := by
  unfold count
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  exact_mod_cast (Nat.ceil_natCast (R := ℝ) (5 ^ n))

private theorem count_log_five_injective : Function.Injective (fun n => count n (Real.log 5)) := by
  intro m n h
  simp only [count_log_five] at h
  exact (pow_right_strictMono₀ (by decide : 1 < (5 : ℕ))).injective h

private theorem reference_le_one {n M : ℕ} (E : Experiment X n M) (γ : ℝ) :
    optimise E (original n γ) ≤ 1 := by
  unfold optimise
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨Q, rfl⟩
  obtain ⟨j, hj⟩ := E.labelsNonempty
  refine (Finset.inf'_le (fun c => original n γ (E.R c) Q) hj).trans ?_
  unfold original
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

private abbrev RowIndex := ULift.{u} (Σ m : ℕ, Fin m)

private def rowIndices (m : ℕ) : Fin m ↪ RowIndex.{u} where
  toFun i := ⟨⟨m, i⟩⟩
  inj' := by
    intro i j hij
    exact eq_of_heq (Sigma.mk.inj (ULift.up_injective hij)).2

private def rowMap (s : Σ n : ℕ, Fin (count n (Real.log 5))) : RowIndex.{u} :=
  rowIndices (count s.1 (Real.log 5)) s.2

private theorem rowMap_injective : Function.Injective rowMap.{u} := by
  rintro ⟨m, i⟩ ⟨n, j⟩ h
  have he : count m (Real.log 5) = count n (Real.log 5) :=
    congrArg (fun z : RowIndex.{u} => z.down.1) h
  have hmn := count_log_five_injective he
  subst n
  have hij : i = j := (rowIndices.{u} (count m (Real.log 5))).injective h
  rw [hij]

/-- The same prescribed family realises every row from an arbitrary starting
index onward. Different cardinalities have disjoint sets of indices. -/
private theorem fixed_rows [Nonempty X] (N : ℕ)
    (V : ∀ n : ℕ, N ≤ n → Experiment X n (count n (Real.log 5))) :
    ∃ R : RowIndex.{u} → ProbabilityMeasure X,
      ∀ n (hn : N ≤ n) (f : ∀ {k m : ℕ}, Experiment X k m → ℝ),
        along R rowIndices (Real.log 5) f n = f (V n hn) := by
  let P : ProbabilityMeasure X := ⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩
  let data : (Σ n : ℕ, Fin (count n (Real.log 5))) → ProbabilityMeasure X :=
    fun s => if h : N ≤ s.1 then (V s.1 h).R s.2 else P
  let R : RowIndex.{u} → ProbabilityMeasure X := Function.extend rowMap data (fun _ => P)
  refine ⟨R, ?_⟩
  intro n hn f
  have he : (fun c => R (rowIndices (count n (Real.log 5)) c)) = (V n hn).R := by
    funext c
    change R (rowMap ⟨n, c⟩) = _
    unfold R
    rw [rowMap_injective.extend_apply]
    simp only [data, dite_eq_left hn]
  unfold along
  rw [dite_eq_left (V n hn).n_pos, dite_eq_left (V n hn).M_ge_two, he]

/-- A uniform gap for all large rows contradicts preservation even though
the sampling law for each individual index must stay fixed. -/
theorem not_preserves_of_rows (A : Procedure) [Nonempty X]
    (h : ∀ᶠ n in atTop, ∃ E : Experiment X n (count n (Real.log 5)),
      0.992 ≤ optimise E (original n (Real.log 5)) ∧ report A (Real.log 5) E ≤ 0.989) :
    ¬ Preserves.{u} A := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let V := fun n (hn : N ≤ n) => (hN n hn).choose
  obtain ⟨R, hR⟩ := fixed_rows N V
  let before := along R rowIndices (Real.log 5) (fun {n _} E => optimise E (original n (Real.log 5)))
  let after := along R rowIndices (Real.log 5) (fun E => report A (Real.log 5) E)
  have hb : ∀ᶠ n in atTop, 0.992 ≤ before n ∧ before n ≤ 1 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold before
    rw [hR n hn]
    exact ⟨(hN n hn).choose_spec.1, reference_le_one _ _⟩
  have ha : ∀ᶠ n in atTop, after n ≤ 0.989 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold after
    rw [hR n hn]
    exact (hN n hn).choose_spec.2
  have hb' : 0.992 ≤ liminf before atTop := by
    change 0.992 ≤ sSup {a | ∀ᶠ n in atTop, a ≤ before n}
    refine le_csSup ⟨1, ?_⟩ (hb.mono fun _ hn => hn.1)
    intro a (ha' : ∀ᶠ n in atTop, a ≤ before n)
    obtain ⟨n, h₁, _, h₂⟩ := (ha'.and hb).exists
    exact h₁.trans h₂
  have ha' : liminf after atTop ≤ 0.989 := by
    change sSup {a | ∀ᶠ n in atTop, a ≤ after n} ≤ 0.989
    refine Real.sSup_le ?_ (by norm_num)
    intro a (ha' : ∀ᶠ n in atTop, a ≤ after n)
    obtain ⟨n, h₁, h₂⟩ := (ha'.and ha).exists
    exact h₁.trans h₂
  intro hpres
  have hcontra : 0.992 ≤ liminf after atTop :=
    (hpres R rowIndices (Real.log 5) 0.992 (Real.log_pos (by norm_num))
      (by norm_num) (by norm_num)).1 hb'
  exact (by norm_num : ¬ (0.992 : ℝ) ≤ 0.989) (hcontra.trans ha')

end
end MinimaxTesting.Theorem4
