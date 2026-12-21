import Statement
import Statement.Realization

/-! Countable joint prescription on both growth grids. -/
open Filter Topology
open scoped Classical
namespace MinimaxTesting.Realization
noncomputable section

/-- true selects the exponential regime and false the linear regime. -/
def size (b : Bool) (γ : ℝ) (n : ℕ) : ℕ :=
  if b then ⌈Real.exp (n * γ)⌉₊ else ⌈(n : ℝ) * γ⌉₊

theorem size_tendsto {γ : ℝ} (h : 0 < γ) (b : Bool) :
    Tendsto (size b γ) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * γ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h
  cases b
  · exact tendsto_nat_ceil_atTop.comp ht
  · exact tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp ht)

private theorem ceil_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a + 1 ≤ b) :
    ⌈a⌉₊ < ⌈b⌉₊ := by
  have h := ((Nat.ceil_lt_add_one ha).trans_le hab).trans_le (Nat.le_ceil b)
  exact_mod_cast h

theorem size_lt_same (b : Bool) {a c : ℝ} (ha : 0 < a) (hac : a < c) :
    ∀ᶠ n in atTop, size b a n < size b c n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (c-a)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hac)
  filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  change 1 ≤ (n : ℝ) * (c-a) at hn
  have h0 : 0 ≤ (n : ℝ) * a := by positivity
  cases b
  · exact ceil_lt h0 (by linarith)
  · apply ceil_lt (Real.exp_pos _).le
    rw [show (n : ℝ) * c = n*a + n*(c-a) by ring, Real.exp_add]
    have h1 : 1 ≤ Real.exp (n*a) := Real.one_le_exp_iff.mpr h0
    have h2 : 2 ≤ Real.exp (n*(c-a)) := by linarith [Real.add_one_le_exp (n*(c-a))]
    nlinarith

theorem size_lt_cross {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n in atTop, size false a n < size true c n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (c^2/4)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop a)] with n hn
  change a ≤ (n : ℝ) * (c^2/4) at hn
  apply ceil_lt (show 0 ≤ (n : ℝ) * a by positivity)
  rw [show (n : ℝ) * c = n*c/2 + n*c/2 by ring, Real.exp_add]
  have h0 : 0 ≤ (n : ℝ) * c := by positivity
  have h := pow_le_pow_left₀ (show 0 ≤ (n : ℝ)*c/2+1 by positivity)
    (Real.add_one_le_exp ((n : ℝ)*c/2)) 2
  nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)]

theorem paths_distinct {b d : Bool} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : (b,a) ≠ (d,c)) : ∀ᶠ n in atTop, size b a n ≠ size d c n := by
  by_cases hb : b = d
  · subst d
    rcases lt_trichotomy a c with hlt|he|hgt
    · exact (size_lt_same b ha hlt).mono fun _ h' => h'.ne
    · exact (h (by rw [he])).elim
    · exact (size_lt_same b hc hgt).mono fun _ h' => h'.ne'
  cases b <;> cases d <;> try contradiction
  · exact (size_lt_cross ha hc).mono fun _ h' => h'.ne
  · exact (size_lt_cross hc ha).mono fun _ h' => h'.ne'

/-- Along any countably indexed collection of distinct growth paths, prescribe
an arbitrary unit-interval sequence for each path. One fixed family realizes
them all, eventually up to the pointwise correction factor 1−1/M. -/
theorem prescribe (b : ℕ → Bool) (γ : ℕ → ℝ) (hp : ∀ i, 0 < γ i)
    (hd : Function.Injective fun i => (b i,γ i)) (u : ℕ → ℕ → ℝ)
    (hu : ∀ i n, u i n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Family, ∀ i : ℕ,
      let m := size (b i) (γ i)
      (∀ᶠ n in atTop, risk A n (m n) = u i n * (1 - (m n : ℝ)⁻¹)) ∧
      ∀ a : ℝ, onPath (risk A) m a ↔ Tendsto (u i) atTop (𝓝 a) := by
  let m (i : ℕ) := size (b i) (γ i)
  let val (n M : ℕ) := if h : ∃ j, m j n = M then u (Nat.find h) n else 0
  have hv (n M : ℕ) : val n M ∈ Set.Icc (0 : ℝ) 1 := by
    unfold val
    split
    · exact hu _ _
    · simp
  have he (n M : ℕ) (hn : 0 < n) (hm : 2 ≤ M) :
      ∃ E : Experiment ℕ n M, E.minimaxRisk = val n M * (1 - (M : ℝ)⁻¹) := by
    have hM : 1 < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
    have h : 0 ≤ 1 - (M : ℝ)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hM).le
    exact (exact_range hn hm _).mpr ⟨mul_nonneg (hv n M).1 h,
      mul_le_of_le_one_left h (hv n M).2⟩
  choose A hA using he
  refine ⟨A, fun i => ?_⟩
  have hm : Tendsto (m i) atTop atTop := size_tendsto (hp i) _
  have hsep : ∀ᶠ n in atTop, ∀ j ∈ Finset.range i, m j n ≠ m i n := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact paths_distinct (hp j) (hp i) (hd.ne (Finset.mem_range.mp hj).ne)
  have hh : ∀ᶠ n in atTop, risk A n (m i n) = u i n * (1 - (m i n : ℝ)⁻¹) := by
    filter_upwards [hsep, eventually_gt_atTop 0, hm.eventually (eventually_ge_atTop 2)]
      with n hs hn hmn
    have hx : ∃ j, m j n = m i n := ⟨i,rfl⟩
    have hi : Nat.find hx = i := by
      refine le_antisymm (Nat.find_min' hx rfl) (le_of_not_gt ?_)
      intro hlt
      exact hs _ (Finset.mem_range.mpr hlt) (Nat.find_spec hx)
    simp only [risk, dite_eq_left (And.intro hn hmn), hA, val, dite_eq_left hx, hi]
  refine ⟨hh, fun a => ?_⟩
  have ht : Tendsto (fun n => 1 - (m i n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm) :
        Tendsto (fun n => (m i n : ℝ)⁻¹) atTop (𝓝 0))
  change Tendsto (fun n => risk A n (m i n)) atTop (𝓝 a) ↔ _
  have hh' : (fun n => risk A n (m i n)) =ᶠ[atTop] (fun n => u i n * (1 - (m i n : ℝ)⁻¹)) := hh
  rw [tendsto_congr' hh']
  constructor
  · intro h
    have h' := h.div ht one_ne_zero
    rw [div_one] at h'
    apply h'.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop 2)] with n hmn
    have hM : 1 < (m i n : ℝ) := by exact_mod_cast (show 1 < m i n by omega)
    exact mul_div_cancel_right₀ _ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hM)).ne'
  · intro h
    simpa only [mul_one] using h.mul ht

end
end MinimaxTesting.Realization
