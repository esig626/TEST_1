import Statement
import Statement.IntervalQuery
import Statement.IntervalPick

/-! One backward step uses one short increment row, then one queried letter
row. The table holds integer counts of the previously computed states. -/
set_option autoImplicit false
namespace MinimaxTesting.Interval
open MinimaxTesting.Convolution Tapes

variable {C d n D B R L : ℕ}

abbrev Layer := ℕ → State → ℕ
abbrev Blocks (B R : ℕ) := Random.Tape B R × Random.Tape B R
abbrev Paths (n B R : ℕ) := Fin n → Blocks B R

def caches (A : ℕ → ℕ) (l : Bin d → ℕ) (L : ℕ) (k : Bin d) :=
  saved A (l k) (l k + L)

def weight (a : Bin d → Cache) (T : Layer) (m : ℕ) (t : State) (k : Bin d) :=
  (a k).total * (if shift k (prev k t) = t then T m (prev k t) else 0)

def increment (a : Bin d → Cache) (T : Layer) (m : ℕ) (t : State)
    (x : Random.Tape B R) : Option (Bin d) :=
  select finProdFinEquiv.symm (weight a T m t) x

def step (C : ℕ) (a : Bin d → Cache) (l : Bin d → ℕ) (L : ℕ)
    (T : Layer) (m : ℕ) (t : State) (x : Blocks B R) :
    Query (Option (Bin d × Fin C)) :=
  match increment a T m t x.1 with
  | none => .done none
  | some k =>
    (call (a k) (l k) (l k + L) x.2).map fun y =>
      (index C y.1).map fun i => (k,i)

noncomputable section

/-- Only counts on earlier layers are read. The input can be zero-extended
outside the padded square because the mathematical table vanishes there. -/
def Correct (T : Layer) (D n : ℕ) (g : Bin d → ℝ) : Prop :=
  ∀ m < n, ∀ t, (T m t : ℝ) = (D:ℝ)^m * table g m t

structure Setup (A : ℕ → ℕ) (l : Bin d → ℕ) (L D B : ℕ) (v : Weights C)
    (c : Fin C → Option (Bin d)) (T : Layer) (n : ℕ) : Prop where
  rows : ∀ k, Implements A (l k) (l k + L) D B v c k
  counts : Correct T D n (grouped v c)
  positive : 0 < D
  fits : ∀ m ≤ n, D^m ≤ 2^B

variable {A : ℕ → ℕ} {l : Bin d → ℕ} {v : Weights C} {c : Fin C → Option (Bin d)}
  {T : Layer} {t : State}

theorem Setup.prev (h : Setup A l L D B v c T (n+1)) : Setup A l L D B v c T n :=
  ⟨h.rows, fun _ hm => h.counts _ (by omega), h.positive, fun _ hm => h.fits _ (by omega)⟩

theorem increment_spec (h : Setup A l L D B v c T (n+1))
    (ht : 0 < table (grouped v c) (n+1) t) (R : ℕ) :
    let g := grouped v c
    let a := caches A l L
    (∀ x : Random.Tape B R, ∀ k, increment a T n t x = some k →
      0 < g k ∧ 0 < table g n (prev k t)) ∧
    ∀ F : Bin d → ℝ,
      mean (fun x : Random.Tape B R => reward F (increment a T n t x)) =
        Cap.retain R (D^(n+1)) (table g (n+1) t) * ∑ k, transition g n t k * F k := by
  intro g a
  let f := fun k => g k * source (table g n) k t
  have hw (k) : (weight a T n t k:ℝ) = ((D^(n+1):ℕ):ℝ) * f k := by
    have he : ((a k).total : ℝ) = D * g k := (h.rows k).2.2.2.2.1
    rw [weight,Nat.cast_mul,he,Nat.cast_pow,pow_succ']
    unfold f source
    split
    · rw [h.counts n (by omega)]
      ring
    · simp
  have hb : (((D^(n+1):ℕ):ℝ)) * table g (n+1) t ≤ ↑(2^B:ℕ) :=
    (mul_le_of_le_one_right (by positivity) (Counts.table_le_one v c (n+1) t)).trans
      (by exact_mod_cast h.fits (n+1) le_rfl)
  obtain ⟨hp,hm⟩ := select_spec finProdFinEquiv.symm (weight a T n t) f
    (table g (n+1) t) (pow_pos h.positive (n+1)) hw (table.eq_2 _ _ _).symm ht hb R
  refine ⟨fun x k hk => ?_, hm⟩
  obtain ⟨hg,hs,_⟩ := (transition_law (grouped_nonneg v c) n t).2.2 k
    (div_pos (hp x k hk) ht)
  exact ⟨hg,hs⟩

theorem step_trace (h : Setup A l L D B v c T (n+1))
    (ht : 0 < table (grouped v c) (n+1) t) (x : Blocks B R) :
    let y := (step C (caches A l L) l L T n t x).run A
    y.2.length ≤ Nat.clog 2 L ∧
      ∀ z, y.1 = some z → 0 < table (grouped v c) n (prev z.1 t) := by
  cases he : increment (caches A l L) T n t x.1 with
  | none => simp [step,he,Query.run]
  | some k =>
    obtain ⟨hg,hs⟩ := (increment_spec h ht R).1 x.1 k he
    obtain ⟨_,_,_,_,ho,_⟩ := (h.rows k).2.2.2.2.2.2.2 hg
    have hb := (ho R x.2).2.2.1
    rw [Nat.add_sub_cancel_left] at hb
    simp only [step,he,Query.run_map]
    refine ⟨hb,fun z hz => ?_⟩
    obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact hs

theorem step_mean (h : Setup A l L D B v c T (n+1))
    (ht : 0 < table (grouped v c) (n+1) t) (R : ℕ) (F : Bin d × Fin C → ℝ) :
    let g := grouped v c
    let a := caches A l L
    mean (fun x : Blocks B R => reward F ((step C a l L T n t x).run A).1) =
      Cap.retain R (D^(n+1)) (table g (n+1) t) *
        ∑ k, transition g n t k *
          (Cap.retain R D (g k) * ∑ i, within v c k i * F (k,i)) := by
  intro g a
  let H (k : Bin d) := Cap.retain R D (g k) * ∑ i, within v c k i * F (k,i)
  rw [split_mean (Equiv.refl (Blocks B R)), ← (increment_spec h ht R).2 H]
  apply congrArg mean
  funext x
  change mean (fun y : Random.Tape B R =>
    reward F ((step C a l L T n t (x,y)).run A).1) =
    reward H (increment a T n t x)
  cases he : increment a T n t x with
  | none => simp [step,he,Query.run,reward,mean_const]
  | some k =>
    have hg := ((increment_spec h ht R).1 x k he).1
    obtain ⟨_,_,_,_,_,_,hm⟩ := (h.rows k).2.2.2.2.2.2.2 hg
    have hf (z : Option (Fin C)) :
        reward F (z.map fun i => (k,i)) = reward (fun i => F (k,i)) z := by
      cases z <;> rfl
    simp only [step,he,Query.run_map,hf]
    exact hm R (fun i => F (k,i))

end
end MinimaxTesting.Interval
