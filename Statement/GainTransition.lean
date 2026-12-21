import Statement
import Statement.GainInteger
import Statement.FiniteOptimizer

/-! Integer multiplicative weights and stage costs for a sequence of vectors. -/
set_option autoImplicit false

namespace MinimaxTesting.MW.GainInt
variable {M Q : ℕ}

/-- Integer weights at the next step. Their sum gives the new denominator. -/
def update (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) : ℕ :=
  a i * (M^2 * Q^4 + numerator Q d a b i)

/-- Stage cost on denominator d M Q². -/
def score (Q d : ℕ) (a b : Fin M → ℕ) : ℕ :=
  ∑ i, a i * numerator Q d a b i

def state (Q : ℕ) (b : ℕ → Fin M → ℕ) : ℕ → Fin M → ℕ
  | 0 => fun _ => 1
  | t+1 =>
    let a := state Q b t
    update Q (∑ j, a j) a (b t)

noncomputable section

def next (hM : 0 < M) (hQ : 0 < Q) (w : Weights M) (z : Fin M → ℝ) : Weights M :=
  step w (roundGain hM hQ w z) (roundGain_nonneg hM hQ w z) ((1 / (Q : ℝ))^2/M)
    (by positivity)

def path (hM : 0 < M) (hQ : 0 < Q) (z : ℕ → Fin M → ℝ) : ℕ → Weights M
  | 0 => start hM
  | t+1 => next hM hQ (path hM hQ z t) (z t)

theorem transition (hM : 0 < M) (hQ : 0 < Q) (a b : Fin M → ℕ) (w : Weights M)
    (z : Fin M → ℝ) (hz : ∀ j, 0 ≤ z j) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : ∀ j, (a j : ℝ) = d * w.val j) (hb : ∀ j, (b j : ℝ) = e * z j) :
    let d' := ∑ j, update Q d a b j
    (∀ i, numerator Q d a b i ≤ M^2 * Q^3) ∧
      avg w (roundGain hM hQ w z) = (score Q d a b : ℝ) / (d * M * (Q : ℝ)^2) ∧
      0 < d' ∧ d' ≤ d * (2 * M^2 * Q^4) ∧
      ∀ i, (update Q d a b i : ℝ) = d' * (next hM hQ w z).val i := by
  intro d'
  let g := roundGain hM hQ w z
  let α : ℝ := (1 / (Q : ℝ))^2/M
  let L : ℝ := (d : ℝ) * (M : ℝ)^2 * (Q : ℝ)^4
  have hm : (0 : ℝ) < M := by positivity
  have hq : (0 : ℝ) < Q := by positivity
  have hα : 0 < α := by unfold α; positivity
  have hL : 0 < L := by unfold L; positivity
  have hC (i) : (numerator Q d a b i : ℝ) = g i * (M * (Q : ℝ)^2) :=
    ((eq_div_iff (by positivity)).mp (numerator_eq hM hQ a b w z hz hd he ha hb i)).symm
  have hu (i) : (update Q d a b i : ℝ) = L * (w.val i * (1 + α * g i)) := by
    rw [update]
    push_cast
    rw [ha, hC]
    unfold α L
    field_simp
  have hd' : (d' : ℝ) = L * (1 + α * avg w g) := by
    simp only [d', Nat.cast_sum, hu, ← Finset.mul_sum, mul_add, mul_one, Finset.sum_add_distrib,
      w.sum_one, avg]
    simp only [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hg : 0 ≤ avg w g := avg_nonneg _ (roundGain_nonneg hM hQ w z)
  have hg' : α * avg w g ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (avg_le w (roundGain_le hM hQ w z hz)) hα.le).trans ?_
    calc
      _ = 1 / (Q : ℝ) := by unfold α; field_simp
      _ ≤ 1 := (resolution hQ).2
  refine ⟨fun i => ?_, ?_, ?_, ?_, fun i => ?_⟩
  · have h : (numerator Q d a b i : ℝ) ≤ (M : ℝ)^2 * (Q : ℝ)^3 := by
      rw [hC]
      refine (mul_le_mul_of_nonneg_right (roundGain_le hM hQ w z hz i)
        (by positivity : 0 ≤ (M : ℝ) * (Q : ℝ)^2)).trans_eq ?_
      field_simp
    exact_mod_cast h
  · rw [eq_div_iff (by positivity), avg, score, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, ha, hC]
    unfold g
    ring
  · have h : 0 < (d' : ℝ) := by rw [hd']; positivity
    exact_mod_cast h
  · have h : (d' : ℝ) ≤ (d : ℝ) * (2 * (M : ℝ)^2 * (Q : ℝ)^4) := by
      rw [hd']
      refine (mul_le_mul_of_nonneg_left (show 1 + α * avg w g ≤ 2 by linarith) hL.le).trans_eq ?_
      unfold L
      ring
    exact_mod_cast h
  · change (update Q d a b i : ℝ) = (d' : ℝ) * (w.val i * (1 + α * g i) / (1 + α * avg w g))
    rw [hu, hd', mul_assoc L, mul_div_cancel₀ _ (by positivity)]

theorem trajectory (hM : 0 < M) (hQ : 0 < Q) (b : ℕ → Fin M → ℕ) (z : ℕ → Fin M → ℝ)
    (hz : ∀ t j, 0 ≤ z t j) (e : ℕ → ℕ) (he : ∀ t, 0 < e t)
    (hb : ∀ t j, (b t j : ℝ) = e t * z t j) (t : ℕ) :
    let a := state Q b t
    let d := ∑ j, a j
    let w := path hM hQ z t
    0 < d ∧ d ≤ M * (2 * M^2 * Q^4)^t ∧
      (∀ i, (a i : ℝ) = d * w.val i) ∧
      avg w (roundGain hM hQ w (z t)) = (score Q d a (b t) : ℝ) / (d * M * (Q : ℝ)^2) := by
  have h (s : ℕ) :
      let a := state Q b s
      let d := ∑ j, a j
      0 < d ∧ d ≤ M * (2 * M^2 * Q^4)^s ∧
        ∀ i, (a i : ℝ) = d * (path hM hQ z s).val i := by
    induction s with
    | zero =>
      have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      simp [state, path, start, hM, mul_inv_cancel₀ hm]
    | succ s ih =>
      obtain ⟨hd, hd', ha⟩ := ih
      obtain ⟨_, _, h0, hl, hu⟩ := transition hM hQ _ _ _ _ (hz s) hd (he s) ha (hb s)
      rw [state, path]
      refine ⟨h0, hl.trans ?_, hu⟩
      rw [pow_succ _ s, ← mul_assoc M]
      exact Nat.mul_le_mul_right _ hd'
  obtain ⟨hd, hd', ha⟩ := h t
  exact ⟨hd, hd', ha, (transition hM hQ _ _ _ _ (hz t) hd (he t) ha (hb t)).2.1⟩

end
end MinimaxTesting.MW.GainInt
