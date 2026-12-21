import Statement
import Statement.GainTransition
import Statement.WorkData
import Statement.WorkLoop

/-! A materialized integer state. The denominators of both the weight
vector and the accumulated gain are explicit. -/
set_option autoImplicit false
namespace MinimaxTesting.Work
open MW MW.GainInt MinimaxTesting.Convolution
open Prefix (Pairs Code Proposal)

variable {M n d Q J : ℕ}

structure Register (M : ℕ) where
  weights : Vector ℕ M
  num : ℕ
  den : ℕ

def init (M : ℕ) : Register M := ⟨Vector.ofFn fun _ => 1,0,1⟩

def advance (Q : ℕ) (u : Register M) (b : Vector ℕ M) : Register M :=
  let a := u.weights.get
  let d := ∑ i, a i
  let D := d * M * Q^2
  ⟨Vector.ofFn (update Q d a b.get),u.num * D + u.den * score Q d a b.get,u.den * D⟩

def feed (Q J : ℕ) (e : Pairs M → Code M d) (u : Register M) (x : Data M d n) :=
  advance Q u (vector J e x)

noncomputable section
def value (u : Register M) : ℝ := (u.num:ℝ) / u.den

def represents (u : Register M) (w : Weights M) (y : ℝ) : Prop :=
  let d := ∑ i, u.weights.get i
  0 < d ∧ (∀ i, (u.weights.get i:ℝ) = d * w.val i) ∧ 0 < u.den ∧ value u = y

theorem ofFn_read (f : Fin M → ℕ) (i : Fin M) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp only [Vector.getElem_ofFn,Fin.eta]

theorem represents_init (hm : 0 < M) : represents (init M) (MW.start hm) 0 := by
  simp only [represents,init,ofFn_read,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,value,MW.start,Nat.cast_zero,Nat.cast_one,zero_div]
  exact ⟨hm,fun _ => (mul_inv_cancel₀ (by positivity)).symm,by decide,trivial⟩

theorem represents_step (hm : 0 < M) (hq : 0 < Q)
    {u : Register M} {w : Weights M} {y : ℝ} (hu : represents u w y)
    (b : Vector ℕ M) (z : Fin M → ℝ) {E : ℕ} (he : 0 < E)
    (hb : ∀ i, (b.get i:ℝ) = E * z i) :
    represents (advance Q u b) (GainInt.next hm hq w z)
      (y + avg w (roundGain hm hq w z)) := by
  have hz (i : Fin M) : 0 ≤ z i := by
    exact nonneg_of_mul_nonneg_right (by rw [← hb]; positivity : (0:ℝ) ≤ E * z i)
      (by positivity : (0:ℝ) < E)
  obtain ⟨hd,ha,hp,hy⟩ := hu
  have ht := transition hm hq u.weights.get b.get w z hz hd he ha hb
  simp only [represents,advance,ofFn_read]
  refine ⟨ht.2.2.1,ht.2.2.2.2,by positivity,?_⟩
  rw [← hy,ht.2.1]
  unfold value
  dsimp only
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  field_simp

end
end MinimaxTesting.Work
