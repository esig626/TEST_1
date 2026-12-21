import Statement
import Statement.TableInput

/-! Every padded row, including cells of mass zero, is available after
one run. The sums giving backward transition totals are stored already. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution

variable {n d C D : ℕ}

def Forward (G : Cache d n) (D : ℕ) (p : Bin d → ℝ) : Prop :=
  (∀ m (hm : m ≤ n), RepresentsLayer D m G.rows[m] p ∧
    ∀ x, read G.rows[m] x ≤ D^m) ∧
  ∀ m (hm : m < n) (x : Bin (n*d)),
    let v := G.rows[m]
    let total := read G.rows[m+1] x
    let u := partWeight G.bins v x
    (∑ k, u k) = total ∧
      (∀ r (h : r ≤ slots d), let work := cell G.bins v x r h
        work.steps = r ∧ work.out ≤ D^(m+1)) ∧
      ∀ k, u k ≤ D^(m+1) ∧
        (u k : ℝ) = (D:ℝ)^(m+1) * (p k * source (table p m) k (state x)) ∧
        (u k : ℝ) / total = transition p m (state x) k

theorem forward (G : Cache d n) (hd : 0 < D) (w : Weights C)
    (c : Fin C → Option (Bin d)) (hg : RepresentsBins D G.bins (grouped w c))
    (hG : G.rows = (build G.bins (n*d) n).out) :
    Forward G D (grouped w c) := by
  have hrow (m : ℕ) (hm : m ≤ n) : RepresentsLayer D m G.rows[m] (grouped w c) := by
    rw [hG]
    exact build_eq hg _ _ _ hm
  refine ⟨fun m hm => ⟨hrow m hm, layer_bound w c (hrow m hm)⟩, ?_⟩
  intro m hm x v total u
  have hv : RepresentsLayer D m v (grouped w c) := hrow m hm.le
  have ht : (∑ k, u k) = total := by
    apply Nat.cast_injective (R := ℝ)
    unfold total u
    rw [← cell_eq, ← layer_read, layer_eq hg hv, hrow (m+1) hm]
  obtain ⟨hb,hk⟩ := cell_bound w c hg hv x
  refine ⟨ht, fun r h => ⟨(dot_cost _ _ _).2.2,hb r h⟩,
    fun k => ⟨hk k, part_eq hg hv x k, ?_⟩⟩
  rw [← ht]
  exact transition_eq hd hg hv x k

theorem covers (n d : ℕ) (s : State) : (∃ x : Bin (n*d), state x = s) ↔ s ∈ box d n := by
  rw [mem_box]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨Nat.le_of_lt_succ x.1.isLt,Nat.le_of_lt_succ x.2.isLt⟩
  · rintro ⟨hl,hr⟩
    exact ⟨(⟨s.1,Nat.lt_succ_of_le hl⟩,⟨s.2,Nat.lt_succ_of_le hr⟩),rfl⟩

end MinimaxTesting.Table
