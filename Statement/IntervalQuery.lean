import Statement
import Statement.Interval

/-! Sequential composition records all probes, including those in
the step that rejects. -/
set_option autoImplicit false
namespace MinimaxTesting.Interval.Query

variable {α β : Type}

def bind (q : Query α) (f : α → Query β) : Query β :=
  match q with
  | .done a => f a
  | .ask j next => .ask j fun u => (next u).bind f

def map (q : Query α) (f : α → β) := q.bind fun a => .done (f a)

theorem run_bind (A : ℕ → ℕ) (q : Query α) (f : α → Query β) :
    (q.bind f).run A =
      let s := q.run A
      let t := (f s.1).run A
      (t.1, s.2 ++ t.2) := by
  induction q with
  | done => simp [bind, run]
  | ask j next ih => simp only [bind, run, ih, List.cons_append]

theorem run_map (A : ℕ → ℕ) (q : Query α) (f : α → β) :
    (q.map f).run A = (f (q.run A).1, (q.run A).2) := by
  simp only [map,run_bind,run,List.append_nil]

end MinimaxTesting.Interval.Query
