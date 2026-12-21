import Statement
import Statement.DirectBudget
import Statement.WorkPay
import Statement.IntervalPair

/-! End-to-end probability and oracle cost for a concrete integer program.
Every output outside the good set counts against the failure allowance. -/
set_option autoImplicit false
set_option synthInstance.maxSize 512
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Work
open Prefix Counts Tapes Cap
noncomputable section
universe u
variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

theorem deliver (b K Q : ℕ) (hk : 0 < K) (hq : granularity M ≤ Q)
    (i j : Fin M) (hij : i ≠ j)
    (h : (1/2:ℝ)^b ≤ E.letterOverlap E.meanLaw i j)
    (e : Pairs M → Code M (levels n M b Q)) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E (Power.ratio (n*Q)) (e p)) ((1/2:ℝ)^digits n M b Q) (a p))
    (ho : ∀ p : Pairs M, p.1 ≠ p.2 → Convolution.Ordered (e p) p.1 p.2)
    (hd : ∀ p : Pairs M, p.1 ≠ p.2 →
      Dyadic (digits n M b Q) ((levels n M b Q+2)^M) (a p)) :
    let hm : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two
    let hQ := lt_of_lt_of_le (granularity_pos hm) hq
    let η := 1/(Q:ℝ)
    let N := steps M Q K
    let R := attempts K N n
    let H := N*(2*n+2)
    let J := n*Q
    let s := digits n M b Q
    let d := levels n M b Q
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    let B := bitBound s J M n d
    let hβ := (Power.grid_budget (Nat.mul_pos E.n_pos hQ) n 0).1
    let P := approx E hβ e (delta_nonneg s) ha
    let G := MW.roundGain hm hQ
    let next := fun w z => MW.step w (G w z) (MW.roundGain_nonneg hm hQ w z)
      (η^2/M) (by have := (MW.resolution hQ).1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    let F := Cap.terminal (Cap.draw P e R D W (Power.ratio J)) next cost N (MW.start hm) 0
    let ok := fun y => precise E P.mass η (y/N)
    let A := fun p => Interval.digits s (a p)
    let pool := (Table.assemble M d n J A).out
    let run := program (B := B) (R := R) Q J e A pool N
    let valid := fun x => Cap.valid ok ((run x).1.map value)
    0 < N ∧ 0 < P.mass ∧
    Fintype.card (Input n B R N) = 2^(H*B*R) ∧
    (∀ x, (run x).2 ≤ N * (n * (Prefix.width (d+2) * (M-2)))) ∧
    (∀ f, mean (fun x => reward f ((run x).1.map value)) = F f) ∧
    (∀ u : Register M, fraction (payout pool.mass W N Q u) =
      corrected P.mass η N (value u)) ∧
    1 - ((Finset.univ.filter fun x => valid x).card:ℝ) / 2^(H*B*R) ≤ 2/(K:ℝ) := by
  intro hm hQ η N R H J s d D W B hβ P G next cost F ok A pool run valid
  have ht := accurate_tree E b K Q hk hq i j hij h e ha hd
  have hp : 0 < P.mass := ht.2.1
  have hj : 0 < J := Nat.mul_pos E.n_pos hQ
  have hs : Table.PoolSpec pool P e A s J := Table.approx_spec E hj e ha ho hd
  have hr : Runs (observe value run) (N*(n * Nat.clog 2 (Convolution.width M d))) F :=
    program_runs P e hm E.n_pos hj hQ (fun _ _ _ => rfl) hp hs N R
  have hw : 0 < W := terminalDenom_pos (denom_pos _ _) _ _ _
  have hn : 0 < N := ht.1
  have hi : Fintype.card (Input n B R N) = 2^(H*B*R) := input_size n B R N
  refine ⟨hn,hp,hi,fun x => (hr.1 x).trans (Nat.mul_le_mul_left N
    (Nat.mul_le_mul_left n (Interval.logarithmic d M))),hr.2,fun u => ?_,?_⟩
  · have hm' : (pool.mass:ℝ)/(2*W) = P.mass := by
      rw [hs.mass, Nat.cast_mul,Nat.cast_ofNat,mul_comm]
      exact mul_div_cancel_right₀ _ (by positivity)
    rw [payout_value _ _ _ _ hw hn hQ,hm']
  · obtain ⟨t,_,_,ht',hb⟩ := ht.2.2.2
    rw [report_bad ht' ok] at hb
    have he := probability run hr ok
    rw [hi,Nat.cast_pow,Nat.cast_ofNat] at he
    exact (congrArg (fun z : ℝ => 1 - z) he).trans_le hb

end
end MinimaxTesting.Work
