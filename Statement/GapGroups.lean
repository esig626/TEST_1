import Statement.Formal
import Statement.Realization

/-! Partition arbitrary label counts and bound success by a common atom. -/

set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Gap

noncomputable section

variable {n M k : ℕ}

def size (M : ℕ) := ⌈Real.sqrt M⌉₊

theorem size_bounds (hM : 2 ≤ M) : 2 ≤ size M ∧ size M ≤ M ∧ M ≤ size M * size M := by
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt (by positivity)
  have hs := Real.sqrt_nonneg (M : ℝ)
  have hk := Nat.le_ceil (Real.sqrt M)
  change Real.sqrt M ≤ (size M : ℝ) at hk
  refine ⟨?_, Nat.ceil_le.mpr ?_, ?_⟩
  · have h : (1 : ℝ) < (size M : ℝ) := by nlinarith
    exact_mod_cast h
  · nlinarith
  · have h : (M : ℝ) ≤ (size M : ℝ) * (size M : ℝ) := by nlinarith
    exact_mod_cast h

def group (hk : 2 ≤ k) (hMk : M ≤ k * k) (c : Fin M) : Fin k :=
  ⟨c.val / k, (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (c.isLt.trans_le hMk)⟩

def fiber (g : Fin M → Fin k) (i : Fin k) : Finset (Fin M) :=
  Finset.univ.filter (fun c => g c = i)

theorem fiber_card (hk : 2 ≤ k) (hMk : M ≤ k * k) (i : Fin k) :
    (fiber (group hk hMk) i).card ≤ k := by
  have hp : 0 < k := by omega
  refine le_trans ?_ (Finset.card_range k).le
  refine Finset.card_le_card_of_injOn (fun c : Fin M => c.val % k)
    (fun c _ => Finset.mem_range.mpr (Nat.mod_lt _ hp)) ?_
  intro c hc d hd he
  have hc' : c.val / k = i.val := congrArg Fin.val (Finset.mem_filter.mp hc).2
  have hd' : d.val / k = i.val := congrArg Fin.val (Finset.mem_filter.mp hd).2
  have h := Nat.mod_add_div c.val k
  have h' := Nat.mod_add_div d.val k
  change c.val % k = d.val % k at he
  rw [he, hc'] at h
  rw [hd'] at h'
  exact Fin.ext (h.symm.trans h')

/-- The first block contains all k labels, even if the final block is incomplete. -/
theorem first_fiber (hk : 2 ≤ k) (hkM : k ≤ M) (hMk : M ≤ k * k) :
    (fiber (group hk hMk) ⟨0, by omega⟩).card = k := by
  refine (fiber_card _ _ _).antisymm ?_
  let f : Fin k → Fin M := fun c => ⟨c.val, c.isLt.trans_le hkM⟩
  have h : (Finset.univ : Finset (Fin k)).card ≤
      (fiber (group hk hMk) ⟨0, by omega⟩).card := by
    refine Finset.card_le_card_of_injOn f (fun c _ => ?_) ?_
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Fin.ext (Nat.div_eq_of_lt c.isLt)⟩
    · exact fun _ _ _ _ he => Fin.ext (congrArg (fun x : Fin M => x.val) he)
  simpa using h

def grouped (E : Experiment ℕ n k) (hM : 2 ≤ M) (g : Fin M → Fin k) : Experiment ℕ n M where
  n_pos := E.n_pos
  M_ge_two := hM
  R c := E.R (g c)

theorem sum_fibers (g : Fin M → Fin k) (f : Fin M → ℝ) :
    ∑ i, ∑ c ∈ fiber g i, f c = ∑ c, f c :=
  Finset.sum_fiberwise _ g f

theorem sum_weight_fiber_le (g : Fin M → Fin k)
    (K : DecisionRule (Sample ℕ n) M) (i : Fin k) (x : Sample ℕ n) :
    (∑ c ∈ fiber g i, K.weight c x) ≤ 1 := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (fiber g i))
    (fun c _ _ => K.nonnegative c x)).trans_eq (K.sum_one x)

theorem sum_alpha_fiber (E : Experiment ℕ n k) (hM : 2 ≤ M) (g : Fin M → Fin k)
    (K : DecisionRule (Sample ℕ n) M) (i : Fin k) (t : ℝ)
    (hblank : (E.sampleLaw i).real {0} = 1 - t) :
    (∑ c ∈ fiber g i, (grouped E hM g).alpha K c c) ≤
      (∑ c ∈ fiber g i, K.weight c 0) + t := by
  let f : Sample ℕ n → ℝ := fun x => ∑ c ∈ fiber g i, K.weight c x
  have hi : Integrable f (E.sampleLaw i) :=
    integrable_finsetSum _ fun c _ => K.integrable_weight c _
  have hf : (∑ c ∈ fiber g i, (grouped E hM g).alpha K c c) =
      ∫ x, f x ∂(E.sampleLaw i) := by
    unfold f
    rw [integral_finsetSum _ (fun c _ => K.integrable_weight c _)]
    apply Finset.sum_congr rfl
    intro c hc
    change (∫ x, K.weight c x ∂(E.sampleLaw (g c))) = _
    rw [(Finset.mem_filter.mp hc).2]
  rw [hf]
  have hle : (∫ x, f x ∂(E.sampleLaw i)) ≤
      ∫ x, 1 - ({0} : Set (Sample ℕ n)).indicator (fun _ => 1 : Sample ℕ n → ℝ) x + f 0
        ∂(E.sampleLaw i) := by
    apply integral_mono hi (((integrable_const _).sub
      ((integrable_const _).indicator (measurableSet_singleton _))).add (integrable_const _))
    intro x
    by_cases hx : x = 0
    · simp [hx, f]
    · have h0 : 0 ≤ f 0 := Finset.sum_nonneg (fun c _ => K.nonnegative c 0)
      simpa [hx] using (sum_weight_fiber_le g K i x).trans (le_add_of_nonneg_right h0)
  rw [integral_add (f := fun x => 1 - ({0} : Set (Sample ℕ n)).indicator (fun _ => (1 : ℝ)) x) ((integrable_const _).sub
    ((integrable_const _).indicator (measurableSet_singleton _))) (integrable_const _),
    integral_sub (integrable_const _) ((integrable_const _).indicator (measurableSet_singleton _)),
    integral_indicator_const _ (measurableSet_singleton _), hblank] at hle
  simpa [f, add_comm] using hle

theorem low_success (E : Experiment ℕ n k) (hM : 2 ≤ M) (g : Fin M → Fin k)
    (hblank : ∀ i, (E.sampleLaw i).real {0} = 1 - (k : ℝ)⁻¹) :
    1 - (grouped E hM g).minimaxRisk ≤ 2 / M := by
  let F := grouped E hM g
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := E.M_ge_two; omega)
  rw [sub_le_comm]
  apply le_csInf F.errors_nonempty
  rintro _ ⟨K, rfl⟩
  have hsum : (∑ c, F.alpha K c c) ≤ 2 := by
    rw [← sum_fibers g]
    refine (Finset.sum_le_sum fun i _ => sum_alpha_fiber E hM g K i _ (hblank i)).trans ?_
    rw [Finset.sum_add_distrib, sum_fibers, K.sum_one]
    simp [hk]
    norm_num
  have h : (M : ℝ) * (1 - F.globalError K) ≤ 2 := by
    calc
      _ = ∑ _ : Fin M, (1 - F.globalError K) := by simp [mul_sub]
      _ ≤ ∑ c, F.alpha K c c :=
        Finset.sum_le_sum fun c _ => sub_le_comm.mp (F.error_le_global K c)
      _ ≤ 2 := hsum
  exact sub_le_comm.mp ((le_div_iff₀ hm).mpr (by rw [mul_comm]; exact h))

end

end MinimaxTesting.Gap
