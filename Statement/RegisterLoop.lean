import Statement
import Statement.RegisterBounds
import Statement.RegisterCost

/-! Counted advances on a given tape. Keep the last register even on failure. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Register
open MinimaxTesting.Work.Register.Count

variable {α σ : Type} {M Q N t : ℕ} {u : Register M}

structure Trace (M : ℕ) where
  result : Result (Register M)
  last : Register M
  completed : ℕ
  operations : ℕ

def run (Q : ℕ) (a : σ → Result α) (f : α → Vector ℕ M) :
    (N : ℕ) → Register M → (Fin N → σ) → Trace M
  | 0, u, _ => ⟨(some u, 0),u,0,0⟩
  | N+1, u, x =>
    let r := a (x 0)
    match r.1 with
    | none => ⟨(none,r.2),u,0,0⟩
    | some v =>
      let z := Count.step Q u (f v)
      let w := run Q a f N z.1 (fun j => x j.succ)
      ⟨(w.result.1,r.2 + w.result.2),w.last,w.completed+1,z.2 + w.operations⟩

/-- Any prefix of any tape may be used, including the first failed draw.
The arithmetic counter charges the advances only. The oracle counter in the
result is exactly the original one, including the failed draw. -/
theorem run_spec (hM : 0 < M) (hQ : 0 < Q) (a : σ → Result α)
    (f : α → Vector ℕ M) (hu : Safe Q t u) (x : Fin N → σ) :
    let r := run Q a f N u x
    r.result = loop a (fun y v => advance Q y (f v)) N u x ∧
      r.completed ≤ N ∧
      r.result.1 = (if r.completed = N then some r.last else none) ∧
      r.operations = r.completed * stepOps M Q ∧
      Safe Q (t + r.completed) r.last := by
  induction N generalizing u t with
  | zero => exact ⟨rfl, le_rfl, rfl, (Nat.zero_mul _).symm, hu⟩
  | succ N ih =>
    rw [run, loop]
    dsimp only
    cases he : (a (x 0)).1 with
    | none => exact ⟨rfl, Nat.zero_le _, rfl, (Nat.zero_mul _).symm, hu⟩
    | some v =>
      obtain ⟨hr,hc,heq,ho,hs⟩ :=
        ih (safe_advance hM hQ hu (f v)) (fun j => x j.succ)
      simp only [step_spec]
      refine ⟨?_,Nat.succ_le_succ hc,?_,?_,?_⟩
      · rw [hr]
      · simpa only [Nat.succ.injEq] using heq
      · rw [ho, Nat.succ_mul, Nat.add_comm]
      · rwa [Nat.add_right_comm t 1] at hs

theorem tape_spec (hM : 0 < M) (hQ : 0 < Q) (a : σ → Result α)
    (f : α → Vector ℕ M) (x : Fin N → σ) :
    let r := run Q a f N (init M) x
    let y := loop a (fun u v => advance Q u (f v)) N (init M) x
    r.result = y ∧ r.completed ≤ N ∧
      r.result.1 = (if r.completed = N then some r.last else none) ∧
      r.operations = r.completed * stepOps M Q ∧
      r.operations ≤ N * (100 * (M+1)^4 * (digits M Q + 1)) ∧
      Safe Q r.completed r.last ∧
      ∀ v, y.1 = some v → Safe Q N v ∧ 0 < v.den := by
  intro r y
  obtain ⟨hr,hc,he,ho,hs⟩ := run_spec hM hQ a f (safe_init hM Q) x
  rw [Nat.zero_add] at hs
  refine ⟨hr,hc,he,ho,ho.le.trans (Nat.mul_le_mul hc (stepOps_le _ _)),hs,?_⟩
  intro v hv
  change r.result = y at hr
  change r.result.1 = (if r.completed = N then some r.last else none) at he
  rw [← hr, he] at hv
  split at hv
  · rename_i h
    have hv' : r.last = v := Option.some.inj hv
    subst v
    exact ⟨h ▸ hs, hs.positive⟩
  · contradiction

/-- Direct version for Work.feed. -/
theorem loop_positive {n d : ℕ} (hM : 0 < M) (hQ : 0 < Q)
    (a : σ → Result (Data M d n)) (J : ℕ)
    (e : Prefix.Pairs M → Prefix.Code M d) (x : Fin N → σ) (v : Register M)
    (hv : (loop a (feed Q J e) N (init M) x).1 = some v) :
    Safe Q N v ∧ 0 < v.den :=
  (tape_spec hM hQ a (vector J e) x).2.2.2.2.2.2 v hv

end MinimaxTesting.Work.Register
