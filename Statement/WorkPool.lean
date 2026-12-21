import Statement
import Statement.WorkWord
import Statement.TablePool

/-! One draw from the shared tables. The algorithm returns the pair and the
actual word. Interpretation of this result as a real vector is separate. -/
set_option autoImplicit false
namespace MinimaxTesting.Work
open Tapes MinimaxTesting.Interval MinimaxTesting.Convolution Counts
open Prefix (Pairs Proposal)

variable {n M d B R s J : ℕ}
abbrev DrawBits (n B R : ℕ) := Random.Tape B R × WordBits n B R
abbrev Data (M d n : ℕ) := Pairs M × (Fin n → Fin ((d+2)^M))

def raw (Q : Table.Pool M d n) (A : Pairs M → ℕ → ℕ) :
    DrawBits n B R → Result (Data M d n) :=
  pickThen finProdFinEquiv.symm Q.weight fun p =>
    match Q.get p with
    | none => fun _ => (none,0)
    | some g => observe (Prod.mk p) (word M g (A p))

variable (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d)

noncomputable def interpret (a : Data M d n) : Fin M → ℝ := P.z a.1 a.2

theorem draw_runs {Q : Table.Pool M d n} {A : Pairs M → ℕ → ℕ}
    (hm : 0 < M) (hn : 0 < n) (hj : 0 < J) (hz : Decodes P e (Power.ratio J))
    (hp : 0 < P.mass) (h : Table.PoolSpec Q P e A s J) (R : ℕ) :
    let D := denom s ((d+2)^M)
    let W := terminalDenom D J n d
    let B := bitBound s J M n d
    Runs (observe (interpret P) (raw (B := B) (R := R) Q A)) (n * Nat.clog 2 (width M d))
      (Cap.draw P e R D W (Power.ratio J)) := by
  intro D W B
  let β := Power.ratio J
  have hw : 0 < W := terminalDenom_pos (denom_pos _ _) _ _ _
  have hb : ((2*W:ℕ):ℝ) * P.mass ≤ ↑(2^B:ℕ) := by
    rw [← h.mass]
    exact_mod_cast h.le
  let L := fun (p : Pairs M) (f : Data M d n → ℝ) =>
    Cap.word R D W (P.bin p) (pair (e p) p.1 p.2) β M n (fun x => f (p,x))
  have hr : Runs (raw (B := B) (R := R) Q A) (n * Nat.clog 2 (width M d))
      (fun f => Cap.retain R (2*W) P.mass * ∑ p, pairWeight P e β p / P.mass * L p f) := by
    unfold raw
    refine pick_then finProdFinEquiv.symm Q.weight (pairWeight P e β) P.mass
      (Nat.mul_pos (by decide) hw) h.weight (pooled_mass P e (Power.grid_budget hj n 0).1 hz)
      hp hb _ L ?_
    intro p hpos
    have hne : p.1 ≠ p.2 := by
      intro he
      simp [pairWeight,he] at hpos
    obtain ⟨g,hg,hc,hs,ht⟩ := h.pair p hne
    rw [pairWeight,ite_eq_right hne] at hpos
    have hu := (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hpos
    rw [zero_mul] at hu
    rw [hg]
    exact Runs.map (Prod.mk p) (word_runs _ _ hm hn hj hc hs ht hu R)
  exact Runs.map (interpret P) hr

end MinimaxTesting.Work
