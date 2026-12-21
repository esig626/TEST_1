import Statement
import Statement.IntervalStep
import Statement.CapSteps

/-! Execute the capped backward recursion on two independent blocks
per letter. CDF work is bounded on every path before taking a mean. -/
set_option autoImplicit false
namespace MinimaxTesting.Interval
open MinimaxTesting.Convolution Tapes

variable {C d n D B R L : ℕ}

/-- Return the word in absolute code indices or a failure flag.
Nothing after the first rejection is queried. -/
def walk (C : ℕ) (a : Bin d → Cache) (l : Bin d → ℕ) (L : ℕ) (T : Layer) :
    (n : ℕ) → State → Paths n B R → Query (Option (Fin n → Fin C))
  | 0, _, _ => .done (some default)
  | n+1, t, x =>
    (step C a l L T n t (x 0)).bind fun
      | none => .done none
      | some z => (walk C a l L T n (prev z.1 t) (fun i => x i.succ)).map
        fun y => y.map (Fin.cons z.2)

noncomputable section
variable {A : ℕ → ℕ} {l : Bin d → ℕ} {v : Weights C} {c : Fin C → Option (Bin d)}
  {T : Layer} {t : State}

theorem walk_trace (h : Setup A l L D B v c T n)
    (ht : 0 < table (grouped v c) n t) (x : Paths n B R) :
    ((walk C (caches A l L) l L T n t x).run A).2.length ≤ n * Nat.clog 2 L := by
  induction n generalizing t with
  | zero => simp [walk,Query.run]
  | succ n ih =>
    obtain ⟨hb,hp⟩ := step_trace h ht (x 0)
    rw [walk, Query.run_bind, Nat.succ_mul, Nat.add_comm (n * Nat.clog 2 L)]
    dsimp only
    rw [List.length_append]
    refine Nat.add_le_add hb ?_
    cases he : ((step C (caches A l L) l L T n t (x 0)).run A).1 with
    | none => simp [Query.run]
    | some z =>
      simp only [Query.run_map]
      exact ih h.prev (hp z he) (fun i => x i.succ)

theorem walk_mean (h : Setup A l L D B v c T n)
    (ht : 0 < table (grouped v c) n t) (R : ℕ) (f : (Fin n → Fin C) → ℝ) :
    mean (fun x : Paths n B R =>
      reward f ((walk C (caches A l L) l L T n t x).run A).1) =
      Cap.back R D v c n t f := by
  induction n generalizing t with
  | zero =>
    simp only [walk,Query.run,reward,mean_const,Cap.back]
  | succ n ih =>
    let e : Blocks B R × Paths n B R ≃ Paths (n+1) B R :=
      Fin.consEquiv (fun _ => Blocks B R)
    let F := fun z : Bin d × Fin C =>
      Cap.back R D v c n (prev z.1 t) (fun w => f (Fin.cons z.2 w))
    rw [split_mean e.symm,Cap.back,← step_mean h ht R F]
    apply congrArg mean
    funext x
    let a := caches A l L
    change mean (fun y : Paths n B R =>
      reward f ((walk C a l L T (n+1) t (Fin.cons x y)).run A).1) =
        reward F ((step C a l L T n t x).run A).1
    simp only [walk,Query.run_bind,Fin.cons_zero,Fin.cons_succ]
    cases he : ((step C a l L T n t x).run A).1 with
    | none => simp [Query.run,reward,mean_const]
    | some z =>
      have hf (w : Option (Fin n → Fin C)) :
          reward f (w.map (Fin.cons z.2)) = reward (fun i => f (Fin.cons z.2 i)) w := by
        cases w <;> rfl
      simp only [Query.run_map,hf]
      exact ih h.prev ((step_trace h ht x).2 z he) _

end
end MinimaxTesting.Interval
