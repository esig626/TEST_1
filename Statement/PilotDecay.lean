import Statement
import Statement.AllCellsTests

/-! Truncation to zero on cells with a superexponentially small error.
The extended real convention includes subsequences of exact zeros. -/
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
namespace MinimaxTesting.Pilot
open Transfer
noncomputable section

def tiny (n : ℕ) : ℝ := (1/2:ℝ)^(n^2)

theorem tiny_exponent {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : x n ≤ tiny n) :
    ENNReal.ofReal ((n:ℝ) * Real.log 2) ≤ decay x n := by
  unfold decay
  split
  · rename_i hp
    refine ENNReal.ofReal_le_ofReal ?_
    have hl := Real.log_le_log hp hx
    rw [tiny,Real.log_pow,one_div,Real.log_inv,Nat.cast_pow] at hl
    have h : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ h]
    linarith
  · exact le_top

theorem small_matching {x y : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, y n = x n ∨ (y n = 0 ∧ x n ≤ tiny n)) :
    matching y x := by
  let g := fun n : ℕ => ENNReal.ofReal ((n:ℝ) * Real.log 2)
  have hg : Tendsto g atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num)))
  have hs : ∀ᶠ n in atTop, decay y n = decay x n ∨
      decay y n = ∞ ∧ g n ≤ decay x n := by
    filter_upwards [h,eventually_gt_atTop 0] with n he hn
    rcases he with he|⟨he,hx⟩
    · left; simp only [decay,he]
    · right; exact ⟨by simp [decay,he],tiny_exponent hn hx⟩
  have hl : ∀ᶠ n in atTop, decay x n ≤ decay y n := by
    filter_upwards [hs] with n he
    rcases he with he|⟨he,_⟩
    · exact he.ge
    · rw [he]; exact le_top
  refine ⟨le_antisymm ?_ (liminf_le_liminf hl), le_antisymm ?_ (limsup_le_limsup hl)⟩
  · by_contra! he
    obtain ⟨a,ha,hb⟩ := exists_between he
    apply ha.not_ge
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hs, eventually_lt_of_lt_liminf hb,
      hg.eventually (lt_mem_nhds (hb.trans_le le_top))] with n hi hy hn
    rcases hi with hi|hi
    · exact hy.le.trans_eq hi
    · exact hn.le.trans hi.2
  · by_contra! he
    obtain ⟨a,ha,hb⟩ := exists_between he
    apply hb.not_ge
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hs, eventually_lt_of_limsup_lt ha,
      hg.eventually (lt_mem_nhds (hb.trans_le le_top))] with n hi hx hn
    rcases hi with hi|hi
    · exact hi.trans_le hx.le
    · exact (hx.not_ge (hn.le.trans hi.2)).elim

end
end MinimaxTesting.Pilot
