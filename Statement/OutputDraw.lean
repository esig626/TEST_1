import Statement
import Statement.OutputLaw

/-! Discreteness of the capped proposal, including its recursive subchoices. -/
set_option autoImplicit false
namespace MinimaxTesting.Cap
open MinimaxTesting.Convolution Prefix
noncomputable section
variable {C d n M : ℕ}

theorem retain_nonneg (R D : ℕ) (x : ℝ) : 0 ≤ retain R D x :=
  (fraction_mem R).1.trans (keep_mem R _).1

theorem discrete_back (R D : ℕ) (w : Weights C) (c : Fin C → Option (Bin d))
    (n : ℕ) (s : State) : Discrete (back R D w c n s) := by
  induction n generalizing s with
  | zero =>
    change Discrete (fun f : (Fin 0 → Fin C) → ℝ => f default)
    exact Discrete.point _
  | succ n ih =>
    let P := grouped w c
    let L := fun k (f : (Fin (n+1) → Fin C) → ℝ) =>
      retain R D (P k) * ∑ i, within w c k i *
        back R D w c n (prev k s) (fun x => f (Fin.cons i x))
    change Discrete (fun f => retain R (D^(n+1)) (table P (n+1) s) *
      ∑ k, transition P n s k * L k f)
    refine Discrete.scale (retain_nonneg _ _ _) (Discrete.mix (L := L)
      (transition_law (grouped_nonneg w c) n s).1 ?_)
    intro k
    refine Discrete.scale (retain_nonneg R D (P k)) (Discrete.mix
      (L := fun i (f : (Fin (n+1) → Fin C) → ℝ) =>
        back R D w c n (prev k s) (fun x => f (Fin.cons i x))) (within_law w c k).1 ?_)
    exact fun i => (ih (prev k s)).map (fun x => Fin.cons (α := fun _ : Fin (n+1) => Fin C) i x)

theorem discrete_word (R D W : ℕ) (w : Weights C) (c : Fin C → Option (Bin d))
    {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (n : ℕ) : Discrete (word R D W w c β t n) :=
  Discrete.scale (retain_nonneg _ _ _) (Discrete.sum _ (L := back R D w c n)
    (choose_law (grouped_nonneg w c) hβ ht n).2.1 (discrete_back _ _ _ _ _))

theorem discrete_draw (P : Proposal n M ((d+2)^M)) (e : Pairs M → Code M d)
    {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (hz : Decodes P e β)
    (hp : 0 < P.mass) (R D W : ℕ) : Discrete (draw P e R D W β) := by
  let L := fun p (f : (Fin M → ℝ) → ℝ) =>
    word R D W (P.bin p) (pair (e p) p.1 p.2) β M n (fun x => f (P.z p x))
  refine Discrete.scale (retain_nonneg R (2*W) P.mass) (Discrete.mix (L := L)
    (fun p => div_nonneg ((pooled_law P e hβ hz).1 p) hp.le) ?_)
  intro p
  exact (discrete_word _ _ _ _ _ hβ.1 (Nat.cast_nonneg M) n).map (P.z p)

end
end MinimaxTesting.Cap
