import Statement
import Statement.ConvolutionPrefix
import Statement.ConvolutionTilt
import Statement.PushforwardGrid

/-! Pair projections of the rounded alphabet. For each distinct pair,
moving its two digits to the most significant positions makes each bin
an interval, of length equal to the number of remaining digit tuples. -/
set_option autoImplicit false
namespace MinimaxTesting.Convolution
noncomputable section

variable {M d : ℕ}

def digitPair (a b : Fin (d+2)) : Option (Bin d) :=
  Fin.cases none (fun i => Fin.cases none (fun j => some (i,j)) b) a

def pair (e : Prefix.Code M d) (i j : Fin M) (x : Fin ((d+2)^M)) : Option (Bin d) :=
  digitPair (e x i) (e x j)

theorem digitPair_iff (a b : Fin (d+2)) (k : Bin d) :
    digitPair a b = some k ↔ (a,b) = (k.1.succ,k.2.succ) := by
  obtain ⟨k,l⟩ := k
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [digitPair, Ne.symm (Fin.succ_ne_zero k), Ne.symm (Fin.succ_ne_zero l)]

theorem represents {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (e : Prefix.Code M d)
    (i j : Fin M) :
    Represents β M (fun x => Prefix.decode β e x i) (fun x => Prefix.decode β e x j)
      (pair e i j) := by
  refine ⟨fun x => ⟨(Prefix.decode_bounds hβ e x i).1,
    (Prefix.decode_bounds hβ e x j).1⟩, ?_, ?_⟩
  · intro x
    unfold pair Prefix.decode
    cases e x i using Fin.cases <;> cases e x j using Fin.cases <;>
      simp [digitPair,Prefix.level]
  · intro x k hx
    obtain ⟨ha,hb⟩ := Prod.mk.inj ((digitPair_iff _ _ _).mp hx)
    simp [Prefix.decode,ha,hb,Prefix.level]

/-- Length and left endpoint in a radix order with the pair digits first. -/
def width (M d : ℕ) := (d+2)^(M-2)

def left (M : ℕ) (k : Bin d) : ℕ :=
  width M d * (finProdFinEquiv (k.1.succ,k.2.succ)).val

def Ordered (e : Prefix.Code M d) (i j : Fin M) : Prop :=
  ∀ k : Bin d, left M k + width M d ≤ (d+2)^M ∧
    ∀ x, pair e i j x = some k ↔ left M k ≤ x.val ∧ x.val < left M k + width M d

variable {m : ℕ}

/-- Pull out digit i, then digit j in the remaining tuple. -/
def order (d : ℕ) (i : Fin (m+2)) (j : Fin (m+1)) : Prefix.Code (m+2) d :=
  let e₁ := (Fin.insertNthEquiv (fun _ => Fin (d+2)) i).symm
  let e₂ := (Fin.insertNthEquiv (fun _ => Fin (d+2)) j).symm
  let e₃ := e₁.trans ((Equiv.refl _).prodCongr e₂)
  let e₄ := e₃.trans (Equiv.prodAssoc _ _ _).symm
  let e₅ := e₄.trans (finProdFinEquiv.prodCongr finFunctionFinEquiv)
  ((e₅.trans finProdFinEquiv).trans
    (finCongr (by rw [pow_add, pow_two, Nat.mul_comm ((d+2)^m)]))).symm

private theorem block_iff {L B : ℕ} (a b : Fin B) (r : Fin L) :
    a = b ↔ L * b.val ≤ r.val + L * a.val ∧ r.val + L * a.val < L * b.val + L := by
  constructor
  · rintro rfl
    omega
  · rintro ⟨hl,hu⟩
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with h | h | h
    · have hh := Nat.mul_le_mul_left L h
      rw [Nat.mul_succ] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_left L h
      rw [Nat.mul_succ] at hh
      omega

theorem ordered (d : ℕ) (i : Fin (m+2)) (j : Fin (m+1)) :
    Ordered (order d i j) i (i.succAbove j) := by
  intro k
  let a := finProdFinEquiv (k.1.succ,k.2.succ)
  constructor
  · have hh := Nat.mul_le_mul_left ((d+2)^m) a.isLt
    rw [Nat.mul_succ] at hh
    rw [pow_add,pow_two]
    exact hh
  · intro x
    obtain ⟨y,rfl⟩ := (order d i j).symm.surjective x
    rw [pair,Equiv.apply_symm_apply,digitPair_iff, ← finProdFinEquiv.injective.eq_iff]
    let r := finFunctionFinEquiv (fun l : Fin m => y (i.succAbove (j.succAbove l)))
    exact block_iff (finProdFinEquiv (y i,y (i.succAbove j))) a r

theorem exists_ordered (d : ℕ) (i j : Fin M) (hij : i ≠ j) :
    ∃ e : Prefix.Code M d, Ordered e i j := by
  cases M with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases m with
    | zero => exact (hij (Fin.ext (by omega))).elim
    | succ m =>
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      exact ⟨order d i l, ordered d i l⟩

end
end MinimaxTesting.Convolution
