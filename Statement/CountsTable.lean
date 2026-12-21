import Statement
import Statement.Counts
import Statement.ConvolutionTilt

/-! Common denominators for the conditional letter and increment choices. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
open MinimaxTesting.Convolution
noncomputable section

variable {C d D : ℕ} {w : Weights C} {p : Bin d → ℝ}

theorem part_scaled (hw : ∀ i, Scaled D (w.val i)) (c : Fin C → Option (Bin d))
    (k : Bin d) (i : Fin C) : Scaled D (part w c k i) := by
  unfold part
  split
  · exact hw i
  · exact Scaled.zero _

theorem grouped_scaled (hw : ∀ i, Scaled D (w.val i)) (c : Fin C → Option (Bin d))
    (k : Bin d) : Scaled D (grouped w c k) :=
  Scaled.sum _ (part_scaled hw c k)

theorem grouped_le_one (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d) :
    grouped w c k ≤ 1 := by
  apply le_trans _ w.sum_one.le
  refine Finset.sum_le_sum fun i _ => ?_
  unfold part
  split
  · exact le_rfl
  · exact w.nonnegative i

theorem table_scaled (hp : ∀ k, Scaled D (p k)) (m : ℕ) (s : State) :
    Scaled (D^m) (table p m s) := by
  induction m generalizing s with
  | zero =>
    rw [table, pow_zero]
    split
    · exact ⟨1, by simp⟩
    · exact Scaled.zero _
  | succ m ih =>
    rw [table, pow_succ']
    refine Scaled.sum _ fun k => (hp k).mul ?_
    unfold source
    split
    · exact ih _
    · exact Scaled.zero _

theorem step_scaled (hp : ∀ k, Scaled D (p k)) (m : ℕ) (s : State) (k : Bin d) :
    Scaled (D^(m+1)) (p k * source (table p m) k s) := by
  rw [pow_succ']
  refine (hp k).mul ?_
  unfold source
  split
  · exact table_scaled hp _ _
  · exact Scaled.zero _

/-- Tilting by one counts exactly the mass surviving all discards. -/
theorem sum_table_le_one (w : Weights C) (c : Fin C → Option (Bin d)) (m : ℕ) :
    (∑ s ∈ box d m, table (grouped w c) m s) ≤ 1 := by
  let u : Fin C → ℝ := fun i => if c i = none then 0 else 1
  have hu (i) : u i ∈ Set.Icc (0 : ℝ) 1 := by unfold u; split <;> simp
  have hc : Represents 1 1 u u c :=
    ⟨fun i => ⟨(hu i).1, (hu i).1⟩, fun i hi => by simp [u,hi],
      fun i k hi => by simp [u,hi]⟩
  have he := total_eq w (by norm_num) hc m
  simp only [total,terminal,tilt,one_pow,min_self,mul_one] at he
  rw [he]
  refine le_trans (le_abs_self _) (Prefix.pathMean_abs w m _ fun x => ?_)
  rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (hu (x j)).1)]
  exact Finset.prod_le_one₀ (fun j _ => (hu (x j)).1) (fun j _ => (hu (x j)).2)

theorem table_le_one (w : Weights C) (c : Fin C → Option (Bin d)) (m : ℕ) (s : State) :
    table (grouped w c) m s ≤ 1 := by
  by_cases hs : s ∈ box d m
  · exact le_trans (Finset.single_le_sum (f := table (grouped w c) m)
      (fun i _ => table_nonneg (grouped_nonneg w c) m i) hs) (sum_table_le_one w c m)
  · rw [outside _ _ _ hs]
    exact zero_le_one

end
end MinimaxTesting.Counts
