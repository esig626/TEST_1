import Statement
import Statement.WorkState

/-! An integer, finite-tape program from one-observation prefix replies.
Tables are shared across all iterations. The trace counts interior CDF calls.
Preprocessing costs are given separately in TableAssembly. -/
set_option autoImplicit false
open scoped Classical
set_option synthInstance.maxSize 512
namespace MinimaxTesting.Work
open MinimaxTesting.Convolution Counts MW
open Prefix (Pairs Code Proposal)

variable {n M d s J Q B R N : ℕ}
abbrev Input (n B R N : ℕ) := Fin N → DrawBits n B R

def program (Q J : ℕ) (e : Pairs M → Code M d) (A : Pairs M → ℕ → ℕ)
    (t : Table.Pool M d n) (N : ℕ) :
    Input n B R N → Result (Register M) :=
  loop (raw t A) (feed Q J e) N (init M)

theorem input_size (n B R N : ℕ) :
    Fintype.card (Input n B R N) = 2^(N*(2*n+2)*B*R) := by
  simp only [Input,DrawBits,WordBits,Interval.Paths,Interval.Blocks,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_prod,← pow_add,← pow_mul]
  congr 1
  ring

theorem program_runs (P : Proposal n M ((d+2)^M)) (e : Pairs M → Code M d)
    {t : Table.Pool M d n} {A : Pairs M → ℕ → ℕ}
    (hm : 0 < M) (hn : 0 < n) (hj : 0 < J) (hq : 0 < Q) (hz : Decodes P e (Power.ratio J))
    (hp : 0 < P.mass) (h : Table.PoolSpec t P e A s J) (N R : ℕ) :
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    let B := bitBound s J M n d
    let next := GainInt.next hm hq
    let cost := fun w z => MW.avg w (roundGain hm hq w z)
    Runs (observe value (program (B := B) (R := R) Q J e A t N))
      (N*(n * Nat.clog 2 (width M d)))
      (Cap.terminal (Cap.draw P e R D W (Power.ratio J)) next cost N (MW.start hm) 0) := by
  intro D W B next cost
  have hr := draw_runs P e hm hn hj hz hp h R
  refine loop_runs (feed Q J e) value (interpret P) hr next cost represents
    (fun _ _ _ hi => hi.2.2.2) ?_ N _ _ _ (represents_init hm)
  intro u w y hu x
  exact represents_step hm hq hu (vector J e x) (interpret P x)
    (show 0 < (J+1)^(n*d) by positivity) (fun i => (vector_eq P e hj hz x i).1)

end MinimaxTesting.Work
