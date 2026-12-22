import Statement.Theorem4.Target

/-! Padding a prescribed list of rare-site masses to a full block. -/
set_option autoImplicit false
open Set
open scoped Classical

namespace MinimaxTesting.Theorem4.Leaves
noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ} {a w : ℝ}

def scale (n : ℕ) (a w : ℝ) := (w/a)^n * n / w

structure Good (n : ℕ) (a w : ℝ) (y : ι → ℝ) : Prop where
  pos : ∀ i, 0 < y i
  sum : ∑ i, y i = w / n
  centre : a ≤ w * (1 - 1 / (n:ℝ))
  interval : ∀ i, (n:ℝ) * (w*(1-1/(n:ℝ)))^(n-1) * y i / a^n ∈ Icc (0.02:ℝ) 0.105

theorem of_scale (hn : 2 ≤ n) (ha : 0 < a) (hw : 0 < w) (hc : 3 ≤ (w/a)^n)
    (hpow : (1-1/(n:ℝ))^(n-1) ∈ Icc (0.36:ℝ) 0.375)
    (y : ι → ℝ) (hs : ∑ i, y i = w / n)
    (h : ∀ i, scale n a w * y i ∈ Icc (0.06:ℝ) 0.28)
    (hlarge : 100 ≤ n) : Good n a w y := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hlarge
  have hn₀ : (0:ℝ) < n := by linarith
  have hsc : 0 < scale n a w := by unfold scale; positivity
  have hp : 0.99 ≤ 1 - 1/(n:ℝ) := by
    have := (div_le_iff₀ hn₀).mpr (show (1:ℝ) ≤ 0.01 * n by linarith)
    linarith
  have hcast : n - 1 + 1 = n := by omega
  refine ⟨fun i => pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (h i).1) hsc.le,
    hs, ?_, ?_⟩
  · by_contra! hx
    have hlt := (div_lt_one ha).mpr hx
    rw [mul_div_right_comm] at hlt
    have h₀ : 0 ≤ 1 - 1/(n:ℝ) := by linarith
    have h₁ := pow_lt_one₀ (mul_nonneg (div_pos hw ha).le h₀) hlt (by omega : n ≠ 0)
    rw [mul_pow] at h₁
    have h₂ : (0.36:ℝ)*0.99 ≤ (1-1/(n:ℝ))^n := by
      have h₃ := mul_le_mul hpow.1 hp (by norm_num) (pow_nonneg h₀ _)
      rwa [← pow_succ, hcast] at h₃
    linarith [mul_le_mul hc h₂ (by norm_num) (by positivity)]
  · intro i
    have he : (n:ℝ) * (w*(1-1/(n:ℝ)))^(n-1) * y i / a^n =
        scale n a w * y i * (1-1/(n:ℝ))^(n-1) := by
      rw [mul_pow, scale, div_pow, show w^n = w^(n-1)*w by rw [← pow_succ, hcast]]
      field_simp
    rw [he]
    constructor
    · exact le_trans (by norm_num : (0.02:ℝ) ≤ 0.06 * 0.36)
        (mul_le_mul (h i).1 hpow.1 (by norm_num) (by linarith [(h i).1]))
    · exact le_trans (mul_le_mul (h i).2 hpow.2 (by linarith [hpow.1]) (by norm_num))
        (by norm_num)

theorem pad (hn : 100 ≤ n) (ha : 0 < a) (hw : 0 < w) (hc : 3 ≤ (w/a)^n)
    (hpow : (1-1/(n:ℝ))^(n-1) ∈ Icc (0.36:ℝ) 0.375)
    {l : ℕ} (hl : 0 < l) (y : ι → ℝ)
    (h : ∀ i, scale n a w * y i ∈ Icc (0.06:ℝ) 0.28)
    (hr : (w/a)^n - ∑ i, scale n a w * y i ∈ Icc ((l:ℝ)*0.06) (l*0.28)) :
    ∃ v : ι ⊕ Fin l → ℝ, (∀ i, v (.inl i) = y i) ∧ Good n a w v := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl₀ : 0 < (l:ℝ) := by exact_mod_cast hl
  let r := (w/n - ∑ i, y i) / l
  have he : (l:ℝ) * (scale n a w * r) = (w/a)^n - ∑ i, scale n a w * y i := by
    rw [← Finset.mul_sum, mul_left_comm]
    unfold r
    rw [mul_div_cancel₀ _ hl₀.ne', mul_sub]
    congr 1
    unfold scale
    field_simp
  rw [← he] at hr
  let v : ι ⊕ Fin l → ℝ := Sum.elim y (fun _ => r)
  refine ⟨v,fun _ => rfl,of_scale (by omega) ha hw hc hpow v ?_ ?_ hn⟩
  · simp only [v, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r, mul_div_cancel₀ _ hl₀.ne',
      add_sub_cancel]
  · rintro (i|i)
    · exact h i
    · exact ⟨le_of_mul_le_mul_left hr.1 hl₀, le_of_mul_le_mul_left hr.2 hl₀⟩

theorem ratio_bounds {β b t : ℝ} (hn : 100 ≤ n) (hβ : β = 1 - 1/(5*(n:ℝ)))
    (hb : 0 < b) (hb2 : b^2 = β^(n-2)) (ht : t ∈ Icc (-0.01:ℝ) 0.01) :
    b * Real.exp t ∈ Icc (0.87:ℝ) 0.93 := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hβ₀ : 0 < β := by
    rw [hβ, sub_pos, div_lt_iff₀ (by positivity : (0:ℝ) < 5*n)]
    linarith
  have hlow := one_add_mul_sub_le_pow (by linarith : -1 ≤ β) (n-2)
  have hweak : (0.8:ℝ) ≤ β^(n-2) := by
    apply le_trans _ hlow
    rw [hβ,Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
    field_simp
    linarith
  have hstrong : β^(n-2) ≤ 1/1.196 := by
    have h := pow_le_pow_left₀ hβ₀.le
      (hβ.trans_le (Real.one_sub_le_exp_neg _)) (n-2)
    apply h.trans
    rw [← Real.exp_natCast_mul, mul_neg, Real.exp_neg, one_div (1.196:ℝ)]
    apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1.196)).mpr
    apply le_trans _ (Real.add_one_le_exp _)
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    field_simp
    linarith
  have bl : 0.89 ≤ b := by nlinarith
  have bu : b ≤ 0.92 := by nlinarith
  have el : 0.99 ≤ Real.exp t := by linarith [Real.add_one_le_exp t,ht.1]
  have eu : Real.exp t ≤ 1 / 0.99 := by
    have : 0.99 ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t),ht.2]
    rw [Real.exp_neg] at this
    rw [one_div]
    exact (le_inv_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 0.99)).mpr this
  exact ⟨le_trans (by norm_num : (0.87:ℝ) ≤ 0.89 * 0.99)
    (mul_le_mul bl el (by norm_num) hb.le),
    le_trans (mul_le_mul bu eu (Real.exp_pos _).le (by norm_num)) (by norm_num)⟩

private theorem scaled_atom {c b t : ℝ} (hn : 100 ≤ n) (ha : 0 < a)
    (hw : w ∈ Icc a (1.001*a)) (hr : b * Real.exp t ∈ Icc (0.87:ℝ) 0.93)
    (hc : 0 ≤ c) :
    scale n a w * (c/(10*n) * (a*b*Real.exp t)) ∈
      Icc ((w/a)^n*c * 0.086) ((w/a)^n*c * 0.093) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw₀ := ha.trans_le hw.1
  have he : scale n a w * (c/(10*n) * (a*b*Real.exp t)) =
      ((w/a)^n*c) * (a*(b*Real.exp t)/(10*w)) := by
    unfold scale
    field_simp
  have hh : 0 ≤ (w/a)^n*c := by positivity
  rw [he]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hh
    rw [le_div_iff₀ (by positivity : 0 < 10*w)]
    linarith only [hw.2, ha, mul_le_mul_of_nonneg_left hr.1 ha.le]
  · apply mul_le_mul_of_nonneg_left _ hh
    rw [div_le_iff₀ (by positivity : 0 < 10*w)]
    linarith only [hw.1, mul_le_mul_of_nonneg_left hr.2 ha.le]

theorem principal (hn : 100 ≤ n) (ha : 0 < a) (hw : w ∈ Icc a (1.001*a))
    (hc : (w/a)^n = 3) (hpow : (1-1/(n:ℝ))^(n-1) ∈ Icc (0.36:ℝ) 0.375)
    {b : ℝ} (c t : Bool → ℝ)
    (hr : ∀ i, b * Real.exp (t i) ∈ Icc (0.87:ℝ) 0.93)
    (hm : ∀ i, c i ∈ Icc (0.999:ℝ) 1) :
    ∃ v : Bool ⊕ Fin 9 → ℝ, (∀ i, v (.inl i) = c i/(10*n) * (a*b*Real.exp (t i))) ∧
      Good n a w v := by
  let y (i : Bool) := c i/(10*n) * (a*b*Real.exp (t i))
  have hy (i) : scale n a w * y i ∈ Icc (0.25:ℝ) 0.28 := by
    have h := scaled_atom (c := c i) hn ha hw (hr i) (by linarith [(hm i).1])
    rw [hc] at h
    unfold y
    constructor <;> linarith [h.1,h.2,(hm i).1,(hm i).2]
  apply pad hn ha (ha.trans_le hw.1) hc.ge hpow (by decide : 0 < 9) y
  · exact fun i => ⟨(by norm_num : (0.06:ℝ) ≤ 0.25).trans (hy i).1,(hy i).2⟩
  · rw [Fintype.sum_bool, hc]
    constructor <;> norm_num <;> linarith [(hy true).1,(hy true).2,(hy false).1,(hy false).2]

theorem auxiliary {D : ℕ} (hD : 1 ≤ D) (hn : 100 ≤ n) (ha : 0 < a)
    (hw : w ∈ Icc a (1.001*a)) (hc : (w/a)^n = ((90000*D:ℕ):ℝ)/10)
    (hpow : (1-1/(n:ℝ))^(n-1) ∈ Icc (0.36:ℝ) 0.375)
    {b : ℝ} (c t : Bool × Fin D → ℝ)
    (hr : ∀ i, b * Real.exp (t i) ∈ Icc (0.87:ℝ) 0.93)
    (hm : ∀ i, c i ∈ Icc (999/1000*(1/(10000*D:ℝ))) (2*(1/(10000*D:ℝ)))) :
    ∃ v : (Bool × Fin D) ⊕ Fin (89998*D) → ℝ,
      (∀ i, v (.inl i) = c i/(10*n) * (a*b*Real.exp (t i))) ∧ Good n a w v := by
  let y (i : Bool × Fin D) := c i/(10*n) * (a*b*Real.exp (t i))
  have hD₀ : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hy (i) : scale n a w * y i ∈ Icc (0.06:ℝ) 0.28 := by
    have hi := hm i
    rw [mem_Icc] at hi
    have h := scaled_atom (c := c i) hn ha hw (hr i) (by
      apply le_trans _ hi.1
      positivity)
    rw [hc] at h
    push_cast at h
    field_simp at hi
    unfold y
    constructor <;> linarith [h.1,h.2,hi.1,hi.2]
  apply pad hn ha (ha.trans_le hw.1) (by rw [hc]; push_cast; linarith [show (1:ℝ) ≤ D by exact_mod_cast hD])
    hpow (by omega : 0 < 89998*D) y hy
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hy i).2)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hy i).1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hh hl
  rw [hc]
  push_cast
  constructor <;> linarith

theorem last {m : ℕ} (hn : 100 ≤ n) (ha : 0 < a) (hw : 0 < w)
    (hc : 3 ≤ (w/a)^n) (hpow : (1-1/(n:ℝ))^(n-1) ∈ Icc (0.36:ℝ) 0.375)
    (hm : 0 < m) (hr : (w/a)^n ∈ Icc (0.09*(m:ℝ)) (0.11*(m:ℝ))) :
    Good n a w (fun _ : Fin m => w / n / m) := by
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  apply of_scale (by omega) ha hw hc hpow _ _ _ hn
  · simp [mul_div_cancel₀ _ hm₀.ne']
  · intro i
    have he : scale n a w * (w / n / m) = (w/a)^n / m := by unfold scale; field_simp
    rw [he,mem_Icc,le_div_iff₀ hm₀,div_le_iff₀ hm₀]
    constructor <;> linarith [hr.1,hr.2]

end
end MinimaxTesting.Theorem4.Leaves
