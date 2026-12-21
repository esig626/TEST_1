import Statement
import Statement.ReliabilityBinaryValue
import Statement.ReliabilitySeparation

/-! Exact scalar queries under the canonical one-observation mixture.
The selector for the next query can be any function of all preceding answers. -/
set_option autoImplicit false

namespace MinimaxTesting.Reliability
noncomputable section
variable {d k : ℕ}

inductive Plan (d : ℕ) : ℕ → Type where
  | stop {k : ℕ} (out : ℝ) : Plan d k
  | ask {k : ℕ} (q : Query d) (next : ℝ → Plan d k) : Plan d (k+1)

def Plan.run (o : Query d → ℝ) : {k : ℕ} → Plan d k → ℝ
  | _, .stop y => y
  | _, .ask q next => (next (o q)).run o

theorem Plan.trace (P : Plan d k) (o : Query d → ℝ) :
    ∃ q : Fin k → Query d, ∀ b : Query d → ℝ, (∀ j, b (q j) = o (q j)) → P.run b = P.run o := by
  induction P with
  | stop out => exact ⟨fun _ _ _ => 0, fun _ _ => rfl⟩
  | ask q next ih =>
    obtain ⟨u,hu⟩ := ih (o q)
    refine ⟨Fin.cons q u, fun b hb => ?_⟩
    have h : b q = o q := by simpa using hb 0
    rw [Plan.run, Plan.run, h]
    exact hu b fun j => by simpa using hb j.succ

/-- Any procedure has the same output on a pair obeying the ratio inequality below.
For 0 < c ≤ 1 the two risks must then be distinct.
The public levels r are fixed before P is chosen. -/
theorem blind_trace {c : ℝ} (hc : 0 < c)
    (hk : 2 * ((k : ℝ) + 2) < c * (d : ℝ)) :
    ∃ (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d),
      ∀ P : Plan d k, ∃ v : Weights d,
        P.run (value (binary r hr v)) = P.run (value (binary r hr w)) ∧
        cost r w < c * cost r v := by
  obtain ⟨r,w,hr,h⟩ := separation_at hc hk
  refine ⟨r,hr,w,fun P => ?_⟩
  obtain ⟨q,hq⟩ := P.trace (value (binary r hr w))
  obtain ⟨v,hv,hlt⟩ := h (fun j => coeff r (q j))
  refine ⟨v,hq _ (fun j => ?_), hlt⟩
  rw [binary_value, binary_value]
  exact hv j

/-- Read the probability of one level under the canonical mixture. -/
def massQuery (i : Fin d) : Query d := fun x _ => if x.1 = i then 1 else 0

/-- Read its error mass using the likelihood of label zero at bit one. -/
def errorQuery (i : Fin d) : Query d :=
  fun x f => if x.1 = i ∧ x.2 = 1 then f 0 else 0

def recover (o : Query d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    min (o (errorQuery i) * o (massQuery j)) (o (massQuery i) * o (errorQuery j))

theorem recovery_cost (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2))
    (w : Weights d) : recover (value (binary r hr w)) = cost r w := by
  have hm (i : Fin d) : value (binary r hr w) (massQuery i) = w.val i := by
    rw [binary_value, Finset.sum_eq_single i]
    · simp [coeff, massQuery]
    · intro j _ hj
      simp [coeff, massQuery, hj]
    · simp
  have he (i : Fin d) : value (binary r hr w) (errorQuery i) = w.val i * r i := by
    rw [binary_value, Finset.sum_eq_single i]
    · simp [coeff, errorQuery, Fin.sum_univ_two, bitProb]
    · intro j _ hj
      simp [coeff, errorQuery, hj]
    · simp
  unfold recover cost
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [he,hm,hm,he,mul_min_of_nonneg _ _ (mul_nonneg (w.nonnegative i) (w.nonnegative j))]
  congr 1 <;> ring

end
end MinimaxTesting.Reliability
