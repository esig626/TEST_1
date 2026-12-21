import Statement
import Statement.RandomResult
import Statement.SamplingBudget

/-! Retained mass at a single adaptive choice using a block of fair bits. -/
set_option autoImplicit false
namespace MinimaxTesting.Cap
open Random
noncomputable section

def fraction (R : ℕ) : ℝ := 1 - 1 / (2:ℝ)^R

def keep (R T : ℕ) : ℝ :=
  if T = 0 then 1 else
    let b := Nat.clog 2 T
    1 - (((2^b-T)^R : ℕ) : ℝ) / Fintype.card (Tape b R)

theorem fraction_mem (R : ℕ) : fraction R ∈ Set.Icc (0:ℝ) 1 := by
  have ht : (1:ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht),
    sub_le_self _ (by positivity)⟩

theorem keep_mem (R T : ℕ) : keep R T ∈ Set.Icc (fraction R) 1 := by
  unfold keep
  split
  · exact ⟨(fraction_mem R).2,le_rfl⟩
  rename_i ht
  have h := Random.width (Nat.pos_of_ne_zero ht)
  refine ⟨sub_le_sub_left ?_ _,sub_le_self _ (by positivity)⟩
  rw [tape_size,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast rejection_bound h.2.le R

theorem kept_weight {C : ℕ} {w : Fin C → ℕ} {p : ℕ → ℕ}
    (h : IsPrefix w p) (ht : 0 < p C) (R : ℕ) (i : Fin C) :
    keep R (p C) * ((w i:ℝ) / p C) = subLaw C p (Nat.clog 2 (p C)) R i := by
  let b := Nat.clog 2 (p C)
  have hb : p C ≤ 2^b := (Random.width ht).1
  have hp : (0:ℝ) < p C := by exact_mod_cast ht
  have he : (Fintype.card (Tape b R) : ℝ) - ((2^b-p C)^R : ℕ) =
      (copies (p C) b R:ℝ) * p C := by
    apply sub_eq_iff_eq_add.mpr
    rw [tape_size, add_comm]
    exact_mod_cast draw_partition hb R
  have hf : (0:ℝ) < Fintype.card (Tape b R) := by rw [tape_size]; positivity
  rw [keep, ite_eq_right ht.ne', subLaw, hits_some h hb]
  dsimp only
  rw [← div_self hf.ne', ← sub_div, he, Nat.cast_mul]
  field_simp
  exact mul_right_comm _ _ _

/-- Integer counters are presented as exact scaled totals. -/
def retain (R D : ℕ) (mass : ℝ) := keep R ⌊(D:ℝ) * mass⌋₊

theorem retain_weight {C : ℕ} {w : Fin C → ℕ} {p : ℕ → ℕ}
    (h : IsPrefix w p) (ht : 0 < p C) (R D : ℕ) (x : Fin C → ℝ) (s : ℝ)
    (htot : (p C:ℝ) = D*s) (hw : ∀ i, (w i:ℝ) = D*x i) (i : Fin C) :
    retain R D s * (x i / s) = subLaw C p (Nat.clog 2 (p C)) R i := by
  have hd : (D:ℝ) ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at htot
    exact ht.ne' (by exact_mod_cast htot)
  rw [← kept_weight h ht, retain, ← htot, Nat.floor_natCast,hw,htot,mul_div_mul_left _ _ hd]

end
end MinimaxTesting.Cap
