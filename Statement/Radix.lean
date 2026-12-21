import Statement
import Statement.ConvolutionPair
import Statement.PairEstimate

/-! Explicit positions for the pair order used by the prefix sampler.
The first selected label occupies the highest digit and the second the
next highest. A diagonal pair uses the ordinary little-endian order. -/
set_option autoImplicit false

namespace MinimaxTesting.Work.Radix
open Prefix (Pairs Code)

variable {m M d : ℕ}

/-- The position of k after deleting i, used when the labels differ. -/
def remove (i k : ℕ) : ℕ := if k < i then k else k - 1

def position (p : Pairs M) (k : Fin M) : ℕ :=
  if p.1 = p.2 then k.val
  else if k = p.1 then M - 1
  else if k = p.2 then M - 2
  else remove (remove p.1.val p.2.val) (remove p.1.val k.val)

theorem position_lt (p : Pairs M) (k : Fin M) : position p k < M := by
  unfold position remove
  split_ifs <;> omega

private theorem remove_succAbove (i : Fin (m+1)) (k : Fin m) :
    remove i.val (i.succAbove k).val = k.val := by
  unfold Fin.succAbove remove
  split <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> split <;> omega

private def lower (i j : Fin (m+1)) (h : i ≠ j) : Fin m :=
  ⟨remove i.val j.val, by unfold remove; split <;> omega⟩

private theorem lift_lower (i j : Fin (m+1)) (h : i ≠ j) :
    i.succAbove (lower i j h) = j := by
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
  congr 1
  exact Fin.ext (remove_succAbove i l)

/-- The equivalence is a specification. Its forward map can be evaluated
with `position` and integer arithmetic alone. -/
noncomputable def codes : (M d : ℕ) → Pairs M → Code M d
  | 0, _, _ => finFunctionFinEquiv.symm
  | 1, _, _ => finFunctionFinEquiv.symm
  | _m+2, d, (i,j) =>
    if h : i = j then finFunctionFinEquiv.symm else Convolution.order d i (lower i j h)

theorem ordered (hM : 2 ≤ M) (d : ℕ) (p : Pairs M) (hp : p.1 ≠ p.2) :
    Convolution.Ordered (codes M d p) p.1 p.2 := by
  obtain _ | _ | m := M
  · omega
  · omega
  obtain ⟨i,j⟩ := p
  change i ≠ j at hp
  have h := Convolution.ordered d i (lower i j hp)
  rw [lift_lower] at h
  simpa only [codes, dite_eq_right hp] using h

private theorem low_digit (b x m r : ℕ) (hr : r < m) :
    x % b^m / b^r % b = x / b^r % b := by
  have hd : b^r * b ∣ b^m := by rw [← pow_succ]; exact pow_dvd_pow _ hr
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self]

private theorem order_digit (i : Fin (m+2)) (j : Fin (m+1)) (x : Fin ((d+2)^(m+2)))
    (k : Fin (m+2)) :
    (Convolution.order d i j x k).val =
      x.val / (d+2)^position (i,i.succAbove j) k % (d+2) := by
  let y : Fin ((d+2)*(d+2)) × Fin ((d+2)^m) :=
    finProdFinEquiv.symm (finCongr (by rw [pow_add,pow_two,mul_comm]) x)
  let z := finProdFinEquiv.symm y.1
  let f := finFunctionFinEquiv.symm y.2
  have he : Convolution.order d i j x =
      Fin.insertNth (α := fun _ => Fin (d+2)) i z.1
        (Fin.insertNth (α := fun _ => Fin (d+2)) j z.2 f) := rfl
  rw [he]
  have hji := Fin.succAbove_ne i j
  simp only [position, ite_eq_right (Ne.symm hji)]
  by_cases h : k = i
  · subst k
    rw [Fin.insertNth_apply_same, ite_eq_left rfl]
    change z.1.val = x.val / (d+2)^(m+1) % (d+2)
    rw [← Nat.mod_eq_of_lt z.1.isLt]
    change x.val / (d+2)^m / (d+2) % (d+2) = _
    rw [Nat.div_div_eq_div_mul, pow_succ (d+2) m]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  rw [Fin.insertNth_apply_succAbove, ite_eq_right h]
  by_cases hl : l = j
  · subst l
    rw [Fin.insertNth_apply_same, ite_eq_left rfl]
    rfl
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hl
  rw [Fin.insertNth_apply_succAbove, ite_eq_right (mt Fin.succAbove_right_inj.mp hl),
    remove_succAbove, remove_succAbove, remove_succAbove]
  exact low_digit (d+2) x.val m r.val r.isLt

theorem digit_formula (p : Pairs M) (x : Fin ((d+2)^M)) (k : Fin M) :
    (codes M d p x k).val = x.val / (d+2)^position p k % (d+2) := by
  obtain _ | _ | m := M
  · exact Fin.elim0 k
  · have h : p.1 = p.2 := Fin.ext (by omega)
    rw [position, ite_eq_left h]
    rfl
  obtain ⟨i,j⟩ := p
  by_cases h : i = j
  · simp only [codes, dite_eq_left h, position, ite_eq_left h]
    rfl
  have hr := order_digit i (lower i j h) x k
  rw [lift_lower] at hr
  simpa only [codes, dite_eq_right h] using hr

end MinimaxTesting.Work.Radix
