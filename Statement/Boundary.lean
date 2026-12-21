import Statement
import Statement.RatePaths

/-!
Simultaneous realization on all positive rates. Comparisons with finitely many
cuts eventually stabilize on the exact ceiling grids. The selector M > n²
eventually distinguishes the two grids for each fixed positive rate.
-/

open Filter Topology
open scoped Classical
namespace MinimaxTesting.Realization
noncomputable section

/-- A path follows a prescribed sequence up to the random guessing factor.
The second clause transfers every real limit in both directions. -/
def Follows (A : Family) (m : ℕ → ℕ) (u : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, risk A n (m n) = u n * (1 - (m n : ℝ)⁻¹)) ∧
  ∀ r : ℝ, onPath (risk A) m r ↔ Tendsto u atTop (𝓝 r)

private theorem follows_of_eventually {A : Family} {m : ℕ → ℕ} {u : ℕ → ℝ}
    (hm : Tendsto m atTop atTop)
    (h : ∀ᶠ n in atTop, risk A n (m n) = u n * (1 - (m n : ℝ)⁻¹)) :
    Follows A m u := by
  refine ⟨h, fun r => ?_⟩
  have ht : Tendsto (fun n => 1 - (m n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm) :
        Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0))
  have hh : (fun n => risk A n (m n)) =ᶠ[atTop] (fun n => u n * (1 - (m n : ℝ)⁻¹)) := h
  unfold onPath
  rw [tendsto_congr' hh]
  constructor
  · intro hr
    have h' := hr.div ht one_ne_zero
    rw [div_one] at h'
    apply h'.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop 2)] with n hmn
    have hM : 1 < (m n : ℝ) := by exact_mod_cast (show 1 < m n by omega)
    exact mul_div_cancel_right₀ _ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hM)).ne'
  · intro hr
    simpa only [mul_one] using hr.mul ht

private theorem regime_eventually (e : Bool) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n in atTop, decide (n ^ 2 < size e γ n) = e := by
  cases e
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop γ)] with n hn
    have h : size false γ n ≤ n ^ 2 := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_pow, sq]
      exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
    simp [h.not_gt]
  · have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (Real.one_lt_exp_iff.mpr hγ)
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have h : n ^ 2 < size true γ n := by
      apply Nat.lt_ceil.mpr
      rw [Nat.cast_pow, Real.exp_natCast_mul]
      exact (div_lt_one (pow_pos (Real.exp_pos _) _)).mp hn
    simp [h]

/-- The position of x relative to a cut y, retaining exact equality. -/
def side {α : Type*} [LinearOrder α] (x y : α) : Ordering :=
  if x < y then .lt else if x = y then .eq else .gt

private theorem side_eventually (e : Bool) {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∀ᶠ n in atTop, side (size e γ n) (size e c n) = side γ c := by
  rcases lt_trichotomy γ c with h|h|h
  · filter_upwards [size_lt_same e hγ h] with n hn
    simp [side, h, hn]
  · subst c
    exact Eventually.of_forall fun n => by simp [side]
  · filter_upwards [size_lt_same e hc h] with n hn
    simp [side, h.not_gt, h.ne', hn.not_gt, hn.ne']

/-- One sequence can be assigned to each possible pattern of comparisons with
finitely many positive cuts. The same array works on the entire continuum of
positive rates in both regimes, including the cut points themselves. -/
theorem prescribe_regions {ι : Type*} [Finite ι]
    (cut : Bool → ι → ℝ) (hc : ∀ e i, 0 < cut e i)
    (u : Bool → (ι → Ordering) → ℕ → ℝ)
    (hu : ∀ e s n, u e s n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Family, ∀ (e : Bool) (γ : ℝ), 0 < γ →
      Follows A (size e γ) (u e fun i => side γ (cut e i)) := by
  let table (n M : ℕ) :=
    let e := decide (n ^ 2 < M)
    u e (fun i => side M (size e (cut e i) n)) n
  have he (n M : ℕ) (hn : 0 < n) (hm : 2 ≤ M) :
      ∃ E : Experiment ℕ n M, E.minimaxRisk = table n M * (1 - (M : ℝ)⁻¹) := by
    have hM : 1 < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
    have h : 0 ≤ 1 - (M : ℝ)⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hM).le
    have hv : table n M ∈ Set.Icc (0 : ℝ) 1 := hu _ _ _
    exact (exact_range hn hm _).mpr ⟨mul_nonneg hv.1 h, mul_le_of_le_one_left h hv.2⟩
  choose A hA using he
  refine ⟨A, fun e γ hγ => ?_⟩
  have hm := size_tendsto hγ e
  have hs : ∀ᶠ n in atTop, ∀ i, side (size e γ n) (size e (cut e i) n) = side γ (cut e i) :=
    eventually_all.mpr fun i => side_eventually e hγ (hc e i)
  apply follows_of_eventually hm
  filter_upwards [regime_eventually e hγ, hs, eventually_gt_atTop 0,
    hm.eventually (eventually_ge_atTop 2)] with n heq hn hp hm'
  simp only [risk, dite_eq_left (And.intro hp hm'), hA, table, heq, hn]

private theorem side_lt (x y : ℝ) : side x y = .lt ↔ x < y := by
  unfold side
  split_ifs <;> simp_all

private theorem side_eq (x y : ℝ) : side x y = .eq ↔ x = y := by
  unfold side
  split_ifs <;> simp_all
  exact ne_of_lt ‹x < y›

/-- A joint replay target for finite partitions and the two-cut case. Each
regime has its own lower cut a, upper cut b and interior value p. The sequences
u and v at the cuts need agree only when a = b. The limit test includes every
real r, so r = 0 and r = 1 give the two rate sets even for exceptional endpoints. -/
theorem boundary :
    (∀ {ι : Type*} [Finite ι] (cut : Bool → ι → ℝ), (∀ e i, 0 < cut e i) →
      ∀ u : Bool → (ι → Ordering) → ℕ → ℝ, (∀ e s n, u e s n ∈ Set.Icc (0 : ℝ) 1) →
      ∃ A : Family, ∀ (e : Bool) (γ : ℝ), 0 < γ →
        Follows A (size e γ) (u e fun i => side γ (cut e i))) ∧
    (∀ a b p : Bool → ℝ, (∀ e, 0 < a e) → (∀ e, a e ≤ b e) →
      (∀ e, p e ∈ Set.Icc (0 : ℝ) 1) →
      ∀ u v : Bool → ℕ → ℝ, (∀ e n, u e n ∈ Set.Icc (0 : ℝ) 1) →
      (∀ e n, v e n ∈ Set.Icc (0 : ℝ) 1) → (∀ e, a e = b e → u e = v e) →
      ∃ A : Family, ∀ (e : Bool) (γ : ℝ), 0 < γ →
        let m := size e γ
        let w := if γ < a e then (fun _ : ℕ => (0 : ℝ)) else if γ = a e then u e
          else if γ < b e then (fun _ => p e) else if γ = b e then v e else (fun _ => 1)
        Follows A m w ∧ ∀ r : ℝ, onPath (risk A) m r ↔
          (γ < a e ∧ 0 = r) ∨ (γ = a e ∧ Tendsto (u e) atTop (𝓝 r)) ∨
          (a e < γ ∧ γ < b e ∧ p e = r) ∨ (γ = b e ∧ Tendsto (v e) atTop (𝓝 r)) ∨
          (b e < γ ∧ 1 = r)) := by
  refine ⟨prescribe_regions, ?_⟩
  intro a b p ha hab hp u v hu hv huv
  let cut (e i : Bool) := if i then b e else a e
  have hc : ∀ e i, 0 < cut e i := by
    intro e i
    cases i
    · exact ha e
    · exact (ha e).trans_le (hab e)
  let val (e : Bool) (s : Bool → Ordering) :=
    if s false = .lt then (fun _ : ℕ => (0 : ℝ)) else if s false = .eq then u e
    else if s true = .lt then (fun _ => p e) else if s true = .eq then v e else (fun _ => 1)
  have hval : ∀ e s n, val e s n ∈ Set.Icc (0 : ℝ) 1 := by
    intro e s n
    unfold val
    split_ifs
    · simp
    · exact hu e n
    · exact hp e
    · exact hv e n
    · simp
  obtain ⟨A,hA⟩ := prescribe_regions cut hc val hval
  refine ⟨A, fun e γ hγ => ?_⟩
  have h := hA e γ hγ
  simp only [val, cut, Bool.false_eq_true, ite_false, ite_true, side_lt, side_eq] at h
  refine ⟨h, fun r => ?_⟩
  rw [h.2 r]
  rcases lt_trichotomy γ (a e) with hl|he|hg
  · have hl' := hl.trans_le (hab e)
    simp [hl, hl.ne, hl.not_gt, hl'.ne, hl'.not_gt]
  · subst γ
    rcases (hab e).eq_or_lt with hab'|hab'
    · simp [hab', huv e hab']
    · simp [hab'.ne, hab'.not_gt]
  · rcases lt_trichotomy γ (b e) with hl'|he'|hg'
    · simp [hg, hg.not_gt, hg.ne', hl', hl'.ne, hl'.not_gt]
    · subst γ
      simp [hg.not_gt, hg.ne']
    · simp [hg.not_gt, hg.ne', hg', hg'.not_gt, hg'.ne']

end
end MinimaxTesting.Realization
