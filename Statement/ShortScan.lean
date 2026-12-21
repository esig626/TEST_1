import Statement
import Statement.ResourceSchedule
import Statement.WorkRow

/-! Count all summands of the short integer prefixes on one tape.
The list records the arguments j of accumulated w j. Each occurrence
costs j summands, including repeated evaluations of the total. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Short
open MinimaxTesting.Interval Tapes
open Resource.Input (scans)

variable {α ι : Type} {C B R : ℕ}

structure Trace (α : Type) where
  value : Option α
  lengths : List ℕ
  attempts : ℕ

/-- The width test reads the total. If the test succeeds, sample reads
the total for the rejection threshold and records the subsequent probes. -/
def scan (w : Fin C → ℕ) (x : Random.Tape B R) : Trace (Fin C) :=
  let q := Random.accumulated w
  let b := Nat.clog 2 (q C)
  if h : b ≤ B then
    let r := Random.sample C q b R (cut h x)
    ⟨index C r.value, C :: C :: r.probes, r.blocks⟩
  else ⟨none, [C], 0⟩

def choose (e : Fin C ≃ ι) (w : ι → ℕ) (x : Random.Tape B R) : Trace ι :=
  let s := scan (fun i => w (e i)) x
  ⟨s.value.map e, s.lengths, s.attempts⟩

def Agrees (C R : ℕ) (s : Trace α) (v : Option α) : Prop :=
  s.value = v ∧ s.attempts ≤ R ∧ (∀ j ∈ s.lengths, j ≤ C) ∧
  s.lengths.sum ≤ scans C

private theorem summands (js : List ℕ) (h : ∀ j ∈ js, j ≤ C) :
    js.sum ≤ C * js.length := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
      (h j List.mem_cons_self)

theorem scan_spec (w : Fin C → ℕ) (x : Random.Tape B R) :
    Agrees C R (scan w x) (pick w x) := by
  simp only [scan, pick]
  split
  · rename_i h
    obtain ⟨hb,_,hp,_,hi,_⟩ := Random.sample_spec (Random.accumulated_spec w)
      _ R (cut h x)
    have hw : Nat.clog 2 C ≤ Prefix.width C :=
      Nat.clog_le_of_le_pow (by exact_mod_cast (Prefix.width_bounds C).1)
    refine ⟨rfl,hb,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_rfl
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_rfl
      exact (hi j hj).2.le
    · have hl := (summands _ fun j hj => (hi j hj).2.le).trans
        (Nat.mul_le_mul_left C (hp.trans hw))
      simp only [List.sum_cons,scans,Nat.mul_add,Nat.mul_two]
      omega
  · refine ⟨rfl,Nat.zero_le _,?_,?_⟩
    · simp
    · simp only [List.sum_cons,List.sum_nil,add_zero,scans,Nat.mul_add,Nat.mul_two]
      omega

theorem choose_spec (e : Fin C ≃ ι) (w : ι → ℕ) (x : Random.Tape B R) :
    Agrees C R (choose e w x) (select e w x) := by
  obtain ⟨hv,h⟩ := scan_spec (fun i => w (e i)) x
  exact ⟨congrArg (Option.map e) hv,h⟩

end MinimaxTesting.Work.Short
