import Statement
import Statement.Table
import Statement.CountsTable

/-! Relate the vector computation to the probability convolution. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution

variable {a d C D m : ℕ} {p : Bin d → ℝ} {g : Square d} {v : Square a}

/-- The summand used for a backward increment, also produced by a forward step. -/
def partWeight (g : Square d) (v : Square a) (x : Bin a) (k : Bin d) : ℕ :=
  let xy := factors g v x k
  xy.1*xy.2

theorem first_read (x : Bin a) :
    read (first a).out x = if state x = (0,0) then 1 else 0 := by
  rw [read,first,fill_read]
  change (if state (finProdFinEquiv.symm (finProdFinEquiv x)) = (0,0) then 1 else 0) = _
  rw [Equiv.symm_apply_apply]

theorem layer_read (g : Square d) (v : Square a) (x : Bin a) :
    read (layer g v).out x = (cell g v x (slots d) le_rfl).out := by
  rw [read,layer,fill_read]
  change (cell g v (finProdFinEquiv.symm (finProdFinEquiv x)) (slots d) le_rfl).out = _
  rw [Equiv.symm_apply_apply]

theorem cell_eq (g : Square d) (v : Square a) (x : Bin a) :
    (cell g v x (slots d) le_rfl).out = ∑ k, partWeight g v x k := by
  rw [cell,dot_eq]
  exact (finProdFinEquiv.symm.sum_comp (partWeight g v x))

def RepresentsBins (D : ℕ) (g : Square d) (p : Bin d → ℝ) : Prop :=
  ∀ k, (read g k : ℝ) = D * p k

def RepresentsLayer (D m : ℕ) (v : Square a) (p : Bin d → ℝ) : Prop :=
  ∀ x, (read v x : ℝ) = (D:ℝ)^m * table p m (state x)

theorem part_eq (hg : RepresentsBins D g p) (hv : RepresentsLayer D m v p)
    (x : Bin a) (k : Bin d) :
    (partWeight g v x k : ℝ) =
      (D:ℝ)^(m+1) * (p k * source (table p m) k (state x)) := by
  simp only [partWeight, factors, source, Nat.cast_mul, hg k]
  split
  · rw [hv, pow_succ']
    change _ * (_ * table p m (prev k (state x))) = _
    ring
  · simp

theorem layer_eq (hg : RepresentsBins D g p) (hv : RepresentsLayer D m v p) :
    RepresentsLayer D (m+1) (layer g v).out p := by
  intro x
  rw [layer_read,cell_eq,Nat.cast_sum,table,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => part_eq hg hv x k

theorem build_eq (hg : RepresentsBins D g p) (a t i : ℕ) (hi : i ≤ t) :
    RepresentsLayer D i (build g a t).out[i] p := by
  induction t generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    intro x
    change (read (first a).out x : ℝ) = _
    rw [first_read,table,pow_zero,one_mul]
    split <;> simp
  | succ t ih =>
    by_cases h : i = t+1
    · subst i
      rw [build]
      dsimp only
      rw [Vector.getElem_push_eq]
      exact layer_eq hg (ih t le_rfl)
    · rw [build]
      dsimp only
      rw [Vector.getElem_push_lt (show i < t+1 by omega)]
      exact ih i (by omega)

/-- All predecessor weights are available by indexed reads. At zero total the
normalized identity uses real division by zero and no draw is required. -/
theorem transition_eq (hd : 0 < D) (hg : RepresentsBins D g p)
    (hv : RepresentsLayer D m v p) (x : Bin a) (k : Bin d) :
    (partWeight g v x k : ℝ) / (∑ j, partWeight g v x j : ℕ) =
      transition p m (state x) k := by
  rw [part_eq hg hv, ← cell_eq, ← layer_read, layer_eq hg hv, transition]
  exact mul_div_mul_left _ _ (by positivity)

theorem layer_bound (w : Weights C) (c : Fin C → Option (Bin d))
    (hv : RepresentsLayer D m v (grouped w c)) (x : Bin a) :
    read v x ≤ D^m := by
  have ht := (hv x).trans_le (mul_le_of_le_one_right (by positivity)
    (Counts.table_le_one w c m (state x)))
  exact_mod_cast ht

theorem cell_bound (w : Weights C) (c : Fin C → Option (Bin d))
    (hg : RepresentsBins D g (grouped w c)) (hv : RepresentsLayer D m v (grouped w c))
    (x : Bin a) :
    (∀ r (h : r ≤ slots d), (cell g v x r h).out ≤ D^(m+1)) ∧
      ∀ k, partWeight g v x k ≤ D^(m+1) := by
  have ht := layer_bound w c (layer_eq hg hv) x
  rw [layer_read] at ht
  constructor
  · exact fun _ h => (dot_mono _ h le_rfl).trans ht
  · rw [cell_eq] at ht
    exact fun k => (Finset.single_le_sum (f := partWeight g v x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans ht

end MinimaxTesting.Table
