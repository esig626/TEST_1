import Statement
import Statement.BitBack

/-! Every adaptive estimator with the certified integer rows has a finite
tree of independent bounded random tapes. -/
set_option autoImplicit false
namespace MinimaxTesting.Cap
open Counts Prefix MinimaxTesting.Convolution
noncomputable section
variable {M n d J s R H : ℕ}
variable {P : Proposal n M ((d+2)^M)} {e : Pairs M → Code M d}

theorem realize_draw (hj : 0 < J) (hp : 0 < P.mass) (hr : Rows P e s J)
    (L : (Fin M → ℝ) → (ℝ → ℝ) → ℝ)
    (hl : ∀ z, Realizes R (bitBound s J M n d) H (L z)) :
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    Realizes R (bitBound s J M n d) (H + (2*n+2))
      (fun g => draw P e R D W (Power.ratio J) (fun z => L z g)) := by
  intro D W
  let β := Power.ratio J
  let V (p : Pairs M) (g : ℝ → ℝ) := word R D W (P.bin p)
    (pair (e p) p.1 p.2) β M n (fun x => L (P.z p x) g)
  rw [show H + (2*n+2) = H + 2*n+1+1 by omega]
  refine realize_row hr.1 hp V ?_
  intro p _ h
  have hpos : 0 < pairWeight P e β p := by
    have h' := (lt_div_iff₀ hp).mp h
    rw [zero_mul] at h'
    exact h'
  have hne : p.1 ≠ p.2 := by
    intro he
    simp [pairWeight,he] at hpos
  rw [pairWeight,ite_eq_right hne] at hpos
  have ht := (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hpos
  rw [zero_mul] at ht
  have hr' := hr.2 p hne
  exact realize_word (Power.grid_budget hj n 0).1.1 (Nat.cast_nonneg M)
    hr'.2 hr'.1 ht (fun x => L (P.z p x)) (fun _ => hl _)

theorem realize_run (hj : 0 < J) (hp : 0 < P.mass) (hr : Rows P e s J)
    (next : Weights M → (Fin M → ℝ) → Weights M)
    (cost : Weights M → (Fin M → ℝ) → ℝ)
    (R N : ℕ) (w : Weights M) (y : ℝ) :
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    Realizes R (bitBound s J M n d) (N*(2*n+2))
      (Cap.terminal (draw P e R D W (Power.ratio J)) next cost N w y) := by
  intro D W
  let L := draw P e R D W (Power.ratio J)
  induction N generalizing w y with
  | zero => exact ⟨.tip y,fun _ => rfl⟩
  | succ N ih =>
    rw [Nat.succ_mul]
    exact realize_draw hj hp hr
      (fun z => Cap.terminal L next cost N (next w z) (y + cost w z))
      (fun _ => ih _ _)

end
end MinimaxTesting.Cap
