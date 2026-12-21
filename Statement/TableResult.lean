import Statement
import Statement.TableForward
import Statement.CountsBits

/-! Joint replay target for the executable forward preparation on each ordered
pair. The global counts sum the executions for distinct ordered labels only. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution Counts

def Costs (M d n : ℕ) (A : Prefix.Pairs M → ℕ → ℕ) : Prop :=
  let p := fun i j => schedule M d n (A (i,j))
  let q := M*(M-1)
  (∑ i, ∑ j ∈ Finset.univ.erase i, (p i j).calls) = q*(2*(d+1)^2) ∧
  (∑ i, ∑ j ∈ Finset.univ.erase i, (p i j).writes) =
    q*(3*(d+1)^2+(n+1)*(n*d+1)^2) ∧
  (∑ i, ∑ j ∈ Finset.univ.erase i, (p i j).steps) = q*(n*(n*d+1)^2*(d+1)^2)

theorem costs (M d n : ℕ) (A : Prefix.Pairs M → ℕ → ℕ) : Costs M d n A := by
  have h (v : ℕ) : (∑ i : Fin M, ∑ _j ∈ Finset.univ.erase i, v) = M*(M-1)*v := by
    simp [Finset.card_erase_of_mem, mul_assoc]
  unfold Costs
  simp only [(schedule_cost _ _ _ _).1, (schedule_cost _ _ _ _).2.1,
    (schedule_cost _ _ _ _).2.2, h, and_self]

def Guarantees : Prop :=
  (∀ n d s, (∃ x : Bin (n*d), state x = s) ↔ s ∈ box d n) ∧
  (∀ M d n A, let p := schedule M d n A
    p.calls = 2*(d+1)^2 ∧ p.writes = 3*(d+1)^2+(n+1)*(n*d+1)^2 ∧
      p.steps = n*(n*d+1)^2*(d+1)^2) ∧
  (∀ M d n A, Costs M d n A) ∧
  (∀ {s C a}, Dyadic s C a → ∃ A, Replies s C A a) ∧
  (∀ {M d s n : ℕ} {a A} (w : Weights ((d+2)^M))
      (ha : Prefix.close w ((1/2:ℝ)^s) a), Replies s ((d+2)^M) A a →
      ∀ {e : Prefix.Code M d} {i j : Fin M}, Ordered e i j →
    let p := grouped (Prefix.law w (delta_nonneg s) ha) (pair e i j)
    let G := (schedule M d n A).out
    let D := denom s ((d+2)^M)
    Inputs G M s a p ∧ Forward G D p ∧
      (0 < M → 0 < n → ∀ J, D ≤ 2^bitBound s J M n d ∧
        ∀ m ≤ n, D^m ≤ 2^bitBound s J M n d))

theorem guarantees : Guarantees := by
  refine ⟨covers,schedule_cost,costs,?_,?_⟩
  · intro s C a ha
    have h (j : ℕ) : ∃ u : ℕ, j ≤ C → u ≤ 2^s ∧ a j = (u:ℝ) / 2^s := by
      by_cases hj : j ≤ C
      · obtain ⟨u,hu⟩ := ha j hj
        exact ⟨u,fun _ => hu⟩
      · exact ⟨0,fun h => (hj h).elim⟩
    choose A hA using h
    exact ⟨A,hA⟩
  · intro M d s n a A w ha hA e i j ho p G D
    have hin : Inputs G M s a p := prepare w ha hA ho n
    refine ⟨hin,forward G (denom_pos _ _) (Prefix.law w (delta_nonneg s) ha)
      (pair e i j) hin.1 rfl,fun hm hn J => ?_⟩
    obtain ⟨h1,h2,_⟩ := bits s J d hm hn
    exact ⟨h1,h2⟩

end MinimaxTesting.Table
