import Statement
import Statement.RegisterLoop
import Statement.RegisterSpace

/-! Replay target for the arithmetic of the materialized optimizer. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Register
open MinimaxTesting.Work.Register.Count

def baseBits (L A B n d N : ℕ) := max (L*N) (A*(n*d) + B*n)

theorem uniform {M Q N t n d L A B J : ℕ} {u : Register M}
    (hM : 0 < M) (hQ : 0 < Q) (hL : factor M Q ≤ 2^L) (hA : J+1 ≤ 2^A)
    (hB : M ≤ 2^B) (hu : Safe Q t u) (ht : t < N)
    (e : Prefix.Pairs M → Prefix.Code M d) (x : Data M d n) :
    let H := baseBits L A B n d N
    let V := 2^H
    (∀ i, (vector J e x).get i ≤ V) ∧
      AdvanceSpace L V Q t u (vector J e x) ∧
      ceiling V (M+2) = 2^(H * (4*(M+2)^2)) := by
  intro H V
  have hb (i) : (vector J e x).get i ≤ V := by
    apply (vector_le J e x i).trans
    apply le_trans (b := 2^(A*(n*d) + B*n))
    · rw [pow_add, pow_mul 2 A (n*d), pow_mul 2 B n]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hA _) (Nat.pow_le_pow_left hB _)
    · exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hv : 2^(L*(t+1)) ≤ V := Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left L ht).trans (le_max_left _ _))
  exact ⟨hb,space hM hQ hL hu hv _ hb,(pow_mul _ _ _).symm⟩

def Guarantees : Prop :=
  (∀ {M Q : ℕ}, 0 < M → 0 < Q → ∀ b : ℕ → Vector ℕ M, ∀ t, Safe Q t (steps Q b t)) ∧
  (∀ {M Q t : ℕ} {u : Register M}, 0 < M → 0 < Q → Safe Q t u →
    ∀ b : Vector ℕ M, Safe Q (t+1) (advance Q u b)) ∧
  (∀ {M : ℕ} (Q : ℕ) (u : Register M) (b : Vector ℕ M),
    Count.step Q u b = (advance Q u b,stepOps M Q) ∧
      stepOps M Q ≤ 100 * (M+1)^4 * (digits M Q + 1)) ∧
  (∀ {M Q L t : ℕ} {u : Register M}, 0 < M → 0 < Q → factor M Q ≤ 2^L →
    Safe Q t u → Stored L t u) ∧
  (∀ {M Q L V t : ℕ} {u : Register M}, 0 < M → 0 < Q → factor M Q ≤ 2^L →
    Safe Q t u → 2^(L*(t+1)) ≤ V → ∀ b : Vector ℕ M, (∀ i, b.get i ≤ V) →
      AdvanceSpace L V Q t u b) ∧
  (∀ {M Q N t n d L A B J : ℕ} {u : Register M}, 0 < M → 0 < Q →
    factor M Q ≤ 2^L → J+1 ≤ 2^A → M ≤ 2^B → Safe Q t u → t < N →
    ∀ (e : Prefix.Pairs M → Prefix.Code M d) (x : Data M d n),
      let H := baseBits L A B n d N
      let V := 2^H
      (∀ i, (vector J e x).get i ≤ V) ∧ AdvanceSpace L V Q t u (vector J e x) ∧
        ceiling V (M+2) = 2^(H * (4*(M+2)^2))) ∧
  (∀ {α σ : Type} {M Q N : ℕ}, 0 < M → 0 < Q → ∀ (a : σ → Result α)
    (f : α → Vector ℕ M) (x : Fin N → σ),
    let r := run Q a f N (init M) x
    let y := loop a (fun u v => advance Q u (f v)) N (init M) x
    r.result = y ∧ r.completed ≤ N ∧
      r.result.1 = (if r.completed = N then some r.last else none) ∧
      r.operations = r.completed * stepOps M Q ∧
      r.operations ≤ N * (100 * (M+1)^4 * (digits M Q + 1)) ∧
      Safe Q r.completed r.last ∧
      ∀ v, y.1 = some v → Safe Q N v ∧ 0 < v.den) ∧
  (∀ {σ : Type} {M Q N n d : ℕ}, 0 < M → 0 < Q →
    ∀ (a : σ → Result (Data M d n)) (J : ℕ) (e : Prefix.Pairs M → Prefix.Code M d)
      (x : Fin N → σ) (v : Register M), (loop a (feed Q J e) N (init M) x).1 = some v →
      Safe Q N v ∧ 0 < v.den)

theorem guarantees : Guarantees :=
  ⟨safe_steps,safe_advance,fun {_} Q u b => ⟨step_spec Q u b,stepOps_le _ _⟩,
    stored,space,uniform,tape_spec,loop_positive⟩

end MinimaxTesting.Work.Register
