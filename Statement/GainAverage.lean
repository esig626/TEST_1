import Statement
import Statement.GainTransition

/-! Exact running sum of the integer stage costs and the final average. -/
set_option autoImplicit false

namespace MinimaxTesting.MW
namespace GainInt
variable {M Q : ℕ}

/-- Unreduced numerator and denominator of the running sum. -/
def total (Q : ℕ) (b : ℕ → Fin M → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | t+1 =>
    let r := total Q b t
    let a := state Q b t
    let d := ∑ j, a j
    let D := d * M * Q^2
    (r.1 * D + r.2 * score Q d a (b t), r.2 * D)

def average (Q : ℕ) (b : ℕ → Fin M → ℕ) (N : ℕ) : ℕ × ℕ :=
  let r := total Q b N
  (r.1, r.2 * N)

theorem total_spec (hM : 0 < M) (hQ : 0 < Q) (b : ℕ → Fin M → ℕ) (z : ℕ → Fin M → ℝ)
    (hz : ∀ t j, 0 ≤ z t j) (e : ℕ → ℕ) (he : ∀ t, 0 < e t)
    (hb : ∀ t j, (b t j : ℝ) = e t * z t j) (N : ℕ) :
    let r := total Q b N
    let w := path hM hQ z
    let f := fun t => avg (w t) (roundGain hM hQ (w t) (z t))
    0 < r.2 ∧ r.2 ≤ (2*M^2*Q^4)^(N^2) ∧
      (r.1 : ℝ) = r.2 * ∑ t ∈ Finset.range N, f t := by
  let K := 2*M^2*Q^4
  have hK : 0 < K := by unfold K; positivity
  let w := path hM hQ z
  let f := fun t => avg (w t) (roundGain hM hQ (w t) (z t))
  induction N with
  | zero => simp [total]
  | succ t ih =>
    let r := total Q b t
    let a := state Q b t
    let d := ∑ j, a j
    let D := d * M * Q^2
    let c := score Q d a (b t)
    obtain ⟨hd, hd', _, hs⟩ := trajectory hM hQ b z hz e he hb t
    have hD : 0 < D := by unfold D d a; positivity
    have hD' : D ≤ K^(t+1) := by
      calc
        D ≤ M * K^t * M * Q^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd')
        _ = K^t * (M^2 * Q^2) := by ring
        _ ≤ K^t * K := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (by omega : M^2 ≤ 2 * M^2) (Nat.pow_le_pow_right hQ (by decide)))
        _ = _ := (pow_succ K t).symm
    obtain ⟨hr, hr', heq⟩ := ih
    change 0 < r.2 * D ∧ r.2 * D ≤ K^((t+1)^2) ∧
      ((r.1 * D + r.2 * c : ℕ) : ℝ) = ((r.2 * D : ℕ) : ℝ) *
        ∑ s ∈ Finset.range (t+1), f s
    refine ⟨Nat.mul_pos hr hD, ?_, ?_⟩
    · exact (Nat.mul_le_mul hr' hD').trans ((pow_add K (t^2) (t+1)).symm.le.trans
        (Nat.pow_le_pow_right hK (by nlinarith)))
    · have hcost : (c : ℝ) = f t * (D : ℝ) := by
        apply ((eq_div_iff (show (D : ℝ) ≠ 0 by positivity)).mp _).symm
        simp only [D, Nat.cast_mul, Nat.cast_pow]
        exact hs
      change (r.1 : ℝ) = r.2 * ∑ s ∈ Finset.range t, f s at heq
      rw [Nat.cast_add, Nat.cast_mul r.1 D, Nat.cast_mul r.2 c, Nat.cast_mul r.2 D, heq, hcost,
        Finset.sum_range_succ]
      ring

theorem average_spec (hM : 0 < M) (hQ : 0 < Q) (b : ℕ → Fin M → ℕ) (z : ℕ → Fin M → ℝ)
    (hz : ∀ t j, 0 ≤ z t j) (e : ℕ → ℕ) (he : ∀ t, 0 < e t)
    (hb : ∀ t j, (b t j : ℝ) = e t * z t j) (N : ℕ) (hN : 0 < N) :
    let r := average Q b N
    let w := path hM hQ z
    let f := fun t => avg (w t) (roundGain hM hQ (w t) (z t))
    0 < r.2 ∧ r.2 ≤ (2*M^2*Q^4)^(N^2) * N ∧ r.1 ≤ r.2 * (M * Q) ∧
      (r.1 : ℝ) / r.2 = (∑ t ∈ Finset.range N, f t) / N := by
  intro r w f
  obtain ⟨hd, hd', heq⟩ := total_spec hM hQ b z hz e he hb N
  refine ⟨Nat.mul_pos hd hN, Nat.mul_le_mul_right _ hd', ?_, ?_⟩
  · have hu (t) : f t ≤ (M : ℝ) * Q := by
      rw [← div_inv_eq_mul, ← one_div]
      exact avg_le _ (roundGain_le hM hQ (w t) (z t) (hz t))
    have hsum : (∑ t ∈ Finset.range N, f t) ≤ (N : ℝ) * (M * (Q : ℝ)) := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range N) (fun t _ => hu t)
    have h : (r.1 : ℝ) ≤ (r.2 : ℝ) * ((M : ℝ) * Q) := by
      change ((total Q b N).1 : ℝ) ≤ (((total Q b N).2 * N : ℕ) : ℝ) * ((M : ℝ) * Q)
      rw [heq, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    exact_mod_cast h
  · change ((total Q b N).1 : ℝ) / (((total Q b N).2 * N : ℕ) : ℝ) = _
    rw [heq, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]

theorem bit_bound {K N L U D : ℕ} (hK : 2 ≤ K) (hL : K ≤ 2^L)
    (hd : D ≤ K^(N^2) * N) (hu : U ≤ D * K) :
    U < 2^(L*(N^2+N+1)+1) ∧ D < 2^(L*(N^2+N+1)+1) := by
  have hN : N ≤ K^N := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hK N)
  have hD : D ≤ K^(N^2+N) := by rw [pow_add]; exact hd.trans (Nat.mul_le_mul_left _ hN)
  have hs : K^(N^2+N+1) < 2^(L*(N^2+N+1)+1) := by
    calc
      _ ≤ (2^L)^(N^2+N+1) := Nat.pow_le_pow_left hL _
      _ = 2^(L*(N^2+N+1)) := (pow_mul _ _ _).symm
      _ < _ := by
        rw [pow_succ 2 (L*(N^2+N+1))]
        have : 0 < (2:ℕ)^(L*(N^2+N+1)) := by positivity
        omega
  have h : D * K ≤ K^(N^2+N+1) := by
    rw [pow_succ K (N^2+N)]
    exact Nat.mul_le_mul_right _ hD
  exact ⟨(hu.trans h).trans_lt hs,
    ((Nat.le_mul_of_pos_right D (by omega : 0 < K)).trans h).trans_lt hs⟩

end GainInt

def AverageGuarantees : Prop :=
  ∀ {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) (b : ℕ → Fin M → ℕ) (z : ℕ → Fin M → ℝ),
    (∀ t j, 0 ≤ z t j) → ∀ e : ℕ → ℕ, (∀ t, 0 < e t) →
    (∀ t j, (b t j : ℝ) = e t * z t j) → ∀ N : ℕ, 0 < N →
    let r := GainInt.average Q b N
    let w := GainInt.path hM hQ z
    let f := fun t => avg (w t) (roundGain hM hQ (w t) (z t))
    0 < r.2 ∧ r.2 ≤ (2*M^2*Q^4)^(N^2) * N ∧ r.1 ≤ r.2 * (M * Q) ∧
      (r.1 : ℝ) / r.2 = (∑ t ∈ Finset.range N, f t) / N ∧
      ∀ L : ℕ, 2*M^2*Q^4 ≤ 2^L →
        r.1 < 2^(L*(N^2+N+1)+1) ∧ r.2 < 2^(L*(N^2+N+1)+1)

theorem averageGain : AverageGuarantees := by
  intro M Q hM hQ b z hz e he hb N hN r w f
  obtain ⟨h0, hd, hu, h⟩ := GainInt.average_spec hM hQ b z hz e he hb N hN
  refine ⟨h0, hd, hu, h, fun L hL => ?_⟩
  have h2 : 2 ≤ 2*M^2*Q^4 := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMQ : M * Q ≤ 2*M^2*Q^4 := by
    apply Nat.mul_le_mul
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) M).trans (by omega)
    · exact Nat.le_self_pow (by decide : 4 ≠ 0) Q
  exact GainInt.bit_bound h2 hL hd (hu.trans (Nat.mul_le_mul_left _ hMQ))

end MinimaxTesting.MW

