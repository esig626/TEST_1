import Statement
import Statement.FourierTests

/-! Compute the entire set of rates for a real limit using the ceiling
cells. A boundary belongs to the interval on its left. -/
set_option autoImplicit false
open Filter Topology
namespace MinimaxTesting.Realization
noncomputable section

def cellInterval (e : Bool) (n M : ℕ) : Set ℝ :=
  if e then Set.Ioc (Real.log ((M:ℝ)-1)/n) (Real.log M/n)
  else Set.Ioc (((M:ℝ)-1)/n) ((M:ℝ)/n)

theorem in_cell {γ : ℝ} (hγ : 0 < γ) (e : Bool) {n M : ℕ} (hn : 0 < n) (hm : 2 ≤ M) :
    γ ∈ cellInterval e n M ↔ size e γ n = M := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hM : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M by omega)
  have key (x : ℝ) (hx : 0 ≤ x) : (M:ℝ)-1 < x ∧ x ≤ M ↔ ⌈x⌉₊ = M := by
    have h : (↑(M-1:ℕ):ℝ) = (M:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [← h,← Nat.lt_ceil,← Nat.ceil_le]
    omega
  cases e
  · simp only [cellInterval,Bool.false_eq_true,ite_false,Set.mem_Ioc,size,
      div_lt_iff₀ hp, le_div_iff₀ hp]
    rw [mul_comm γ]
    exact key _ (mul_pos hp hγ).le
  · simp only [cellInterval,ite_true,Set.mem_Ioc,size,div_lt_iff₀ hp, le_div_iff₀ hp]
    rw [mul_comm γ,Real.log_lt_iff_lt_exp (by linarith),Real.le_log_iff_exp_le (by linarith)]
    exact key _ (Real.exp_pos _).le

/-- q may be the array of one-letter Fourier scores. The countable
description needs no optimization over continuous rates. -/
def region (e : Bool) (q : ℕ → ℕ → ℝ) (x : ℝ) : Set ℝ :=
  {γ | 0 < γ ∧ ∀ k : ℕ, 0 < k → ∃ N : ℕ, 0 < N ∧
    ∀ n ≥ N, ∃ M ≥ 2, |q n M - x| ≤ 1/(k:ℝ) ∧ γ ∈ cellInterval e n M}

theorem in_region {γ : ℝ} (hγ : 0 < γ) (e : Bool) (q : ℕ → ℕ → ℝ) (x : ℝ) :
    γ ∈ region e q x ↔ onPath q (size e γ) x := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
    have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
    have ha : 1/(k:ℝ) < ε := (div_lt_iff₀ hk').mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hk)
    obtain ⟨N,hN,hq⟩ := h.2 k (by exact_mod_cast hk')
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨M,hm,hb,hc⟩ := hq n hn
    rw [Real.dist_eq,(in_cell hγ e (hN.trans_le hn) hm).mp hc]
    exact hb.trans_lt ha
  · intro h
    refine ⟨hγ,fun k hk => ?_⟩
    have hd := Metric.tendsto_nhds.mp h (1/(k:ℝ)) (by positivity)
    have hm := (size_tendsto hγ e).eventually (eventually_ge_atTop 2)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.and hm)
    refine ⟨max N 1,by omega,?_⟩
    intro n hn
    obtain ⟨ha,hb⟩ := hN n (by omega)
    rw [Real.dist_eq] at ha
    exact ⟨size e γ n,hb,ha.le,(in_cell hγ e (by omega : 0 < n) hb).mpr rfl⟩

end
end MinimaxTesting.Realization
