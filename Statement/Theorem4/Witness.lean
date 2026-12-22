import Statement.Theorem4.Target
import Statement.Theorem4.Frame
import Statement.Theorem4.Leaves
import Statement.Theorem4.Schedule

/-! Realise each pair of parameters by two normalised laws on a common finite layout. -/
set_option autoImplicit false
open scoped Classical
open Set
namespace MinimaxTesting.Theorem4.Frame
noncomputable section
variable {D m n : ℕ} {d β a b : ℝ}

private theorem raw_valid (V : Draw D d) (m n : ℕ) (hn : 100 ≤ n) (hd : 0 < d)
    (hk : (D:ℝ)*(2*d) ≤ 1/1000) (hβ : β = 1 - 1/(5*(n:ℝ))) :
    (∀ i : Site D m, 0 ≤ V.raw n β i) ∧ (∑ i : Site D m, V.raw n β i) = 1 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hb : 0 ≤ β := by
    rw [hβ,sub_nonneg,div_le_iff₀ (by positivity : (0:ℝ) < 5*n)]
    linarith
  constructor
  · have hm (i : Bool) : 0 ≤ V.main i := by
      cases i
      · change 0 ≤ V.R.core V.u
        linarith [(V.R.main V.u).1]
      · change 0 ≤ V.L.core V.t
        linarith [(V.L.main V.t).1]
    have hu (i : Bool × Fin D) : 0 ≤ V.aux i := by
      unfold Draw.aux
      split
      · exact le_trans (by positivity) (V.L.mass V.t i.2).1
      · exact le_trans (by positivity) (V.R.mass V.u i.2).1
    rintro (_ | ((_ | (i | _)) | ((_ | (i | _)) | _))) <;>
      simp only [Draw.raw, Sum.elim_inl, Sum.elim_inr] <;>
      first | exact hb | exact le_rfl | exact div_nonneg (hm _) (by positivity) |
        exact div_nonneg (hu _) (by positivity)
  · simp only [Draw.raw, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
      Fintype.sum_prod_type, Fintype.sum_bool, Draw.main, Draw.aux, Bool.false_eq_true,
      ite_true, ite_false, Finset.sum_const_zero, zero_add, add_zero, ← Finset.sum_div]
    rw [hβ]
    field_simp
    linarith only [V.L.total V.t,V.R.total V.u]

structure Built (V : Draw D d) (s : Schedule.Data n (90000*D)) (b β : ℝ) where
  W : Pair V s.m n s.a b β
  y₁ : First → ℝ
  y₂ : Second D → ℝ
  y₃ : Fin s.m → ℝ
  good₁ : Leaves.Good n s.a s.w₁ y₁
  good₂ : Leaves.Good n s.a s.w₂ y₂
  good₃ : Leaves.Good n s.a s.w₃ y₃
  eq : W.q = weights n s.a s.w₁ s.w₂ s.w₃ y₁ y₂ y₃

theorem build (V : Draw D d) (s : Schedule.Data n (90000*D))
    (hD : 1 ≤ D) (hd : d = 1 / (10000*D:ℝ)) (hd₀ : 0 < d)
    (hk : (D:ℝ)*(2*d) ≤ 1/1000)
    (hβ : β = 1 - 1/(5*(n:ℝ))) (hb : 0 < b) (hb2 : b^2 = β^(n-2)) :
    Nonempty (Built V s b β) := by
  have hn : 100 ≤ n := by have := s.hn; omega
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have he (i : Bool) (t : Param) : b * Real.exp (signed i t) ∈ Icc (0.87:ℝ) 0.93 := by
    apply Leaves.ratio_bounds hn hβ hb hb2
    unfold signed
    split <;> constructor <;> linarith [t.property.1,t.property.2]
  have hm (i) : V.main i ∈ Icc (0.999:ℝ) 1 := by
    have hle : (0.999:ℝ) ≤ 1-D*(2*d) := by linarith
    cases i
    · exact ⟨hle.trans (V.R.main V.u).1, (V.R.main V.u).2⟩
    · exact ⟨hle.trans (V.L.main V.t).1, (V.L.main V.t).2⟩
  have hu (i : Bool × Fin D) : V.aux i ∈ Icc (999/1000*(1/(10000*D:ℝ))) (2*(1/(10000*D:ℝ))) := by
    rw [← hd]
    unfold Draw.aux
    split
    · exact V.L.mass V.t i.2
    · exact V.R.mass V.u i.2
  obtain ⟨y₁,h₁,g₁⟩ := Leaves.principal hn s.ha s.first s.pow₁ s.centre
    V.main (fun i => signed i (V.arg i)) (fun i => he i (V.arg i)) hm
  obtain ⟨y₂,h₂,g₂⟩ := Leaves.auxiliary hD hn s.ha s.second s.pow₂ s.centre
    V.aux (fun i => signed i.1 (V.loc i)) (fun i => he i.1 (V.loc i)) hu
  let y₃ (_ : Fin s.m) := s.w₃ / n / s.m
  have g₃ : Leaves.Good n s.a s.w₃ y₃ := Leaves.last hn s.ha s.third s.pow₃ s.centre s.hm s.last
  let q := weights n s.a s.w₁ s.w₂ s.w₃ y₁ y₂ y₃
  have hp (i : Site D s.m) : 0 ≤ q i := by
    rcases i with _ | ((_ | i) | ((_ | i) | (_ | i)))
    · exact s.ha.le
    · exact s.ha.le.trans g₁.centre
    · exact (g₁.pos i).le
    · exact s.ha.le.trans g₂.centre
    · exact (g₂.pos i).le
    · exact s.ha.le.trans g₃.centre
    · exact (g₃.pos i).le
  have hsum : ∑ i, q i = 1 := by
    simp only [q, weights, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      g₁.sum, g₂.sum, g₃.sum]
    refine Eq.trans ?_ s.total
    ring
  obtain ⟨hr,hs⟩ := raw_valid V s.m n hn hd₀ hk hβ
  exact ⟨⟨⟨q, hr, hs, hp, hsum, rfl, h₁, h₂⟩, y₁,y₂,y₃,g₁,g₂,g₃,rfl⟩⟩

end
end MinimaxTesting.Theorem4.Frame
