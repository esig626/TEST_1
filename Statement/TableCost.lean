import Statement
import Statement.TableMass

/-! Exact arithmetic counts for the terminal and pooled stages, in addition
to the forward work recorded by Table.Costs. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution
open Prefix (Pairs)

variable {b d n M : ℕ} {α : Type}

theorem collect_cost (f : Fin b → Eval α) (r : ℕ) (h : r ≤ b) :
    (collect f r h).muls = ∑ i : Fin r, (f (i.castLE h)).muls ∧
    (collect f r h).adds = ∑ i : Fin r, (f (i.castLE h)).adds := by
  induction r with
  | zero => simp [collect]
  | succ r ih =>
    obtain ⟨hm,ha⟩ := ih (Nat.le_of_succ_le h)
    rw [collect, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => (f (i.castLE h)).adds)]
    exact ⟨congrArg (fun a => a + (f ⟨r,h⟩).muls) hm,
      congrArg (fun a => a + (f ⟨r,h⟩).adds) ha⟩

theorem sumUp_cost (f : Fin b → ℕ) (r : ℕ) (h : r ≤ b) :
    (sumUp f r h).muls = 0 ∧ (sumUp f r h).adds = r := by
  induction r with
  | zero => simp [sumUp]
  | succ r ih => simp only [sumUp,(ih (Nat.le_of_succ_le h)).2,and_self]

theorem powers_cost (b m : ℕ) :
    (powers b m).muls = m ∧ (powers b m).adds = 0 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih => simp only [powers,ih.1,and_self]

theorem scales_cost (M J n b : ℕ) :
    (scales M J n b).muls = b+b+n+(b+1)*2 ∧ (scales M J n b).adds = 0 := by
  simp only [scales,(powers_cost _ _).1,(powers_cost _ _).2,
    (collect_cost _ _ _).1,(collect_cost _ _ _).2,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero,and_self]

theorem finish_cost (z : Vector ℕ (n*d+1)) (G : Cache d n) :
    (finish z G).muls = slots (n*d) ∧ (finish z G).adds = slots (n*d) := by
  simp only [finish,tiles,(sumUp_cost _ _ _).1,(sumUp_cost _ _ _).2,
    (collect_cost _ _ _).1,(collect_cost _ _ _).2,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,
    mul_one,add_zero,zero_add,and_self]

def pairWork (v : ℕ) (p : Pairs M) := if p.1 = p.2 then 0 else v

theorem entry_cost (z : Vector ℕ (n*d+1)) (A : Pairs M → ℕ → ℕ) (p : Pairs M) :
    let e := entry (d := d) (n := n) z A p
    e.muls = pairWork (slots (n*d)) p ∧ e.adds = pairWork (slots (n*d)) p := by
  unfold entry pairWork
  split
  · exact ⟨rfl,rfl⟩
  · exact finish_cost _ _

theorem pairWork_sum (M v : ℕ) :
    (∑ i : Fin (M*M), pairWork v (finProdFinEquiv.symm i)) = M*(M-1)*v := by
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  have he (i : Fin M) : (∑ j : Fin M, pairWork v (i,j)) = (M-1)*v := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hh : ∀ j ∈ Finset.univ.erase i, pairWork v (i,j) = v := by
      intro j hj
      exact ite_eq_right ((Finset.mem_erase.mp hj).1.symm)
    rw [Finset.sum_congr rfl hh]
    simp [pairWork,Finset.card_erase_of_mem]
  simp [he,mul_assoc]

def Extra (M d n J : ℕ) (A : Pairs M → ℕ → ℕ) : Prop :=
  let p := assemble M d n J A
  let r := n*d
  let q := M*(M-1)
  p.muls = r+r+n+(r+1)*2 + q*(r+1)^2 ∧ p.adds = q*(r+1)^2 + M*M

theorem extra (M d n J : ℕ) (A : Pairs M → ℕ → ℕ) : Extra M d n J A := by
  unfold Extra
  simp only [assemble,(scales_cost _ _ _ _).1,(scales_cost _ _ _ _).2,
    (sumUp_cost _ _ _).1,(sumUp_cost _ _ _).2,(collect_cost _ _ _).1,(collect_cost _ _ _).2,
    (entry_cost _ _ _).1,(entry_cost _ _ _).2,Fin.castLE_refl,pairWork_sum,
    add_zero,zero_add,slots,sq,and_self]

end MinimaxTesting.Table
