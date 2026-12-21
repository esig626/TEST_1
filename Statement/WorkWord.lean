import Statement
import Statement.IntervalBack
import Statement.TableSpec
import Statement.WorkRow
import Statement.CapProposal

/-! Select one terminal state, then sample n letters. The two tape blocks
per letter are used for the increment and the code inside the selected bin. -/
set_option autoImplicit false
namespace MinimaxTesting.Work
open Tapes MinimaxTesting.Interval MinimaxTesting.Convolution Counts

variable {n M d B R s J : ℕ}
abbrev WordBits (n B R : ℕ) := Random.Tape B R × Paths n B R

def word (M : ℕ) (g : Table.Prepared d n) (A : ℕ → ℕ) :
    WordBits n B R → Result (Fin n → Fin ((d+2)^M)) :=
  pickThen finProdFinEquiv.symm g.weight fun t x =>
    let r := (walk ((d+2)^M) (Table.cached g.cache) (left M) (width M d)
      (Table.extended g.cache) n (Table.state t) x).run A
    (r.1,r.2.length)

theorem word_runs {A : ℕ → ℕ} {g : Table.Prepared d n}
    (v : Weights ((d+2)^M)) (c : Fin ((d+2)^M) → Option (Bin d))
    (hm : 0 < M) (hn : 0 < n) (hj : 0 < J)
    (ha : Table.cached g.cache = caches A (left M) (width M d))
    (h : Setup A (left M) (width M d) (denom s ((d+2)^M)) (bitBound s J M n d)
      v c (Table.extended g.cache) n)
    (ht : Table.EndSpec g (denom s ((d+2)^M)) J M (grouped v c))
    (hp : 0 < total (grouped v c) (Power.ratio J) M n) (R : ℕ) :
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    Runs (word (B := bitBound s J M n d) (R := R) M g A) (n * Nat.clog 2 (width M d))
      (Cap.word R D W v c (Power.ratio J) M n) := by
  intro D W
  let p := grouped v c
  let β := Power.ratio J
  have hw : 0 < W := terminalDenom_pos (denom_pos _ _) _ _ _
  have hb : (W:ℝ) * total p β M n ≤ ↑(2^bitBound s J M n d:ℕ) := by
    rw [← ht.total]
    exact_mod_cast ht.le.trans (bits s J d hm hn).2.2.1
  have hz := Table.sum_state d n (terminal p β M n)
  have he (f : (Fin n → Fin ((d+2)^M)) → ℝ) :
      Cap.word R D W v c β M n f =
        Cap.retain R W (total p β M n) * ∑ t : Bin (n*d),
        terminal p β M n (Table.state t) / total p β M n *
        Cap.back R D v c n (Table.state t) f := by
    unfold Cap.word
    rw [← Table.sum_state d n (fun t => choose p β M n t * Cap.back R D v c n t f)]
    rfl
  rw [show Cap.word R D W v c (Power.ratio J) M n = _ from funext he]
  unfold word
  refine pick_then finProdFinEquiv.symm g.weight (fun t => terminal p β M n (Table.state t))
    (total p β M n) hw ht.weight hz hp hb _ (fun t => Cap.back R D v c n (Table.state t)) ?_
  intro t hpos
  have hf := (choose_law (grouped_nonneg v c) (Power.grid_budget hj n 0).1.1
    (Nat.cast_nonneg M) n).2.2.2 (Table.state t) (div_pos hpos hp)
  rw [ha]
  exact ⟨walk_trace h hf,walk_mean h hf R⟩

end MinimaxTesting.Work
