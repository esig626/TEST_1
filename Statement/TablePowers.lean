import Statement
import Statement.TableSpec

/-! The shared scales clear the denominator of either orientation of the
minimum, including exponent zero and the last exponent in the padded square. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution Counts

variable {M n d b C J D : ℕ}

theorem powers_eq (b m i : ℕ) (hi : i ≤ m) :
    (powers b m).out[i] = b^i := by
  induction m generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rw [pow_zero]
    rfl
  | succ m ih =>
    rw [powers]
    dsimp only
    by_cases h : i = m+1
    · subst i
      rw [Vector.getElem_push_eq, ih m le_rfl, pow_succ]
    · rw [Vector.getElem_push_lt (show i < m+1 by omega)]
      exact ih _ (by omega)

theorem scales_read (M J n b : ℕ) (i : Fin (b+1)) :
    (scales M J n b).out[i.val] = M^n * (J^i.val * (J+1)^(b-i.val)) := by
  rw [scales]
  dsimp only
  rw [collect_read]
  dsimp only
  rw [powers_eq M n n le_rfl, powers_eq J b i.val (Nat.le_of_lt_succ i.isLt),
    powers_eq _ _ _ (Nat.sub_le _ _)]

theorem scales_eq (hj : 0 < J) (M n b : ℕ) (i : Fin (b+1)) :
    ((scales M J n b).out[i.val] : ℝ) =
      ((J+1 : ℕ) : ℝ)^b * ((M:ℝ)^n * Power.ratio J ^ i.val) := by
  rw [scales_read,Nat.cast_mul,Nat.cast_pow,power_eq hj (Nat.le_of_lt_succ i.isLt)]
  ring

theorem factor_eq (hj : 0 < J) (M n b : ℕ) (x : Bin b) :
    (factor (scales M J n b).out x : ℝ) =
      ((J+1 : ℕ) : ℝ)^b * tilt (Power.ratio J) M n (state x) := by
  rw [factor,Nat.cast_min,scales_eq hj,scales_eq hj,tilt,
    mul_min_of_nonneg _ _ (pow_nonneg (Nat.cast_nonneg M) n),
    mul_min_of_nonneg _ _ (by positivity)]
  rfl

theorem tiles_eq (z : Vector ℕ (b+1)) (v : Square b) (x : Bin b) :
    read (tiles z v).out x = read v x * factor z x := by
  rw [read,tiles,collect_read]
  change read v x * factor z (finProdFinEquiv.symm (finProdFinEquiv x)) = _
  rw [Equiv.symm_apply_apply]

theorem terminal_eq (hj : 0 < J) (M : ℕ) {G : Cache d n} {p : Bin d → ℝ}
    (hf : Forward G D p) (x : Bin (n*d)) :
    ((finish (scales M J n (n*d)).out G).out.weight x : ℝ) =
      terminalDenom D J n d * terminal p (Power.ratio J) M n (state x) := by
  change (read (tiles (scales M J n (n*d)).out G.rows[n]).out x : ℝ) = _
  rw [tiles_eq,Nat.cast_mul,(hf.1 n le_rfl).1, factor_eq hj,terminalDenom,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,terminal]
  ring

theorem endSpec (hj : 0 < J) (M : ℕ) (w : Weights C) (c : Fin C → Option (Bin d))
    {G : Cache d n} (hf : Forward G D (grouped w c)) :
    EndSpec (finish (scales M J n (n*d)).out G).out D J M (grouped w c) := by
  let g := (finish (scales M J n (n*d)).out G).out
  let p := grouped w c
  let β := Power.ratio J
  let W := terminalDenom D J n d
  have hs : (∑ x, g.weight x) = g.total := finish_total _ _
  have ht : (g.total : ℝ) = W * total p β M n := by
    rw [← hs,Nat.cast_sum,total,← sum_state,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => terminal_eq hj M hf x
  refine ⟨terminal_eq hj M hf,hs,ht,?_⟩
  have hb := ht.trans_le (mul_le_mul_of_nonneg_left
    (Counts.total_le w c (Power.grid_budget hj n 0).1 M n) (by positivity))
  change g.total ≤ W*M^n
  exact_mod_cast hb

end MinimaxTesting.Table
