import Statement
import Statement.MaskIntersection

/-! Expand the contribution of the nonblank observations by their number. -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace MinimaxTesting.Mask
noncomputable section

/-- Binomial coefficients with blank weight b and informative factor a. -/
def bin (b a : ℝ) (n l : ℕ) := (n.choose l : ℝ) * b ^ (n-l) * a ^ l

@[simp] theorem bin_zero (b a : ℝ) (n : ℕ) : bin b a n 0 = b ^ n := by simp [bin]

private theorem bin_step (b a : ℝ) (n l : ℕ) :
    bin b a (n+1) (l+1) = b * bin b a n (l+1) + a * bin b a n l := by
  by_cases h : l+1 ≤ n
  · have he : n - l = n - (l+1) + 1 := by omega
    simp only [bin, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, he, pow_succ]
    ring
  · have hz := Nat.choose_eq_zero_of_lt (show n < l+1 by omega)
    simp only [bin, Nat.choose_succ_succ, hz, Nat.cast_add, Nat.cast_zero,
      Nat.add_sub_add_right, pow_succ]
    ring

private theorem sum_bin_step (b a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ range (n+2), bin b a (n+1) l * f l) =
    b * (∑ l ∈ range (n+1), bin b a n l * f l) +
      a * (∑ l ∈ range (n+1), bin b a n l * f (l+1)) := by
  have he : (∑ l ∈ range (n+1), bin b a n (l+1) * f (l+1)) + bin b a n 0 * f 0 =
      ∑ l ∈ range (n+1), bin b a n l * f l := by
    rw [← sum_range_succ' (fun l => bin b a n l * f l), sum_range_succ]
    simp [bin]
  rw [sum_range_succ']
  simp only [bin_step, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← he, bin_zero, bin_zero, pow_succ]
  ring

variable {W : Type*} [Fintype W] {M q : ℕ} (D : Design W M q) (P : Law W)

def observedMask (z : W × Fin M) := mask D (.inr z)

/-- Shift tuples still occur in this intermediate expression. -/
def observedSum (p : ℝ) (s : Finset (Fin M)) (l : ℕ) :=
  countSum p (fun z : W × Fin M => P.val z.1) (observedMask D) s l

theorem bin_expansion (p : ℝ) (s : Finset (Fin M)) (n : ℕ) :
    countSum p (factor D P) (mask D) s n =
      ∑ l ∈ range (n+1), bin (1-D.rate) (D.rate/q) n l * observedSum D P p s l := by
  induction n generalizing s with
  | zero => simp [observedSum, countSum_zero]
  | succ n ih =>
    rw [countSum_succ, Fintype.sum_sum_type, Fintype.sum_unique, sum_bin_step]
    simp only [factor, mask, inter_univ, ih]
    congr 1
    simp only [observedSum, countSum_succ, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
    rcases z with ⟨x,u⟩
    simp only [observedMask, mask]
    ring

end

noncomputable section

variable {W : Type*} {M q n l : ℕ} (D : Design W M q)

/-- Distinct shifts of any two masks share at most one label. -/
def Separated : Prop :=
  ∀ (x y : W) (u v : Fin M), u ≠ v →
    (observedMask D (x,u) ∩ observedMask D (y,v)).card ≤ 1

private theorem card_common_shift [NeZero M] (x : Fin l → W) (u : Fin M) :
    (survivors (observedMask D) univ (fun j => (x j,u))).card =
      (survivors D.sets univ x).card := by
  apply card_equiv (Equiv.subRight u)
  intro i
  simp [observedMask, mask]

private theorem sum_shifts [NeZero M] (hD : Separated D) (p : ℝ) (hl : 0 < l)
    (x : Fin l → W) :
    (∑ u : Fin l → Fin M,
      gap p (survivors (observedMask D) univ (fun j => (x j, u j))).card) =
      M * gap p (survivors D.sets univ x).card := by
  let i : Fin l := ⟨0,hl⟩
  let C (a : Fin M) := fun _ : Fin l => a
  have hi : Function.Injective C := fun _ _ he => congrFun he i
  rw [← sum_subset (s₁ := univ.image C) (subset_univ _), sum_image hi.injOn]
  · simp only [C, card_common_shift, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  intro u _ hu
  obtain ⟨j,hj⟩ : ∃ j, u i ≠ u j := by
    by_contra! hc
    exact hu (mem_image.mpr ⟨u i, mem_univ _, funext hc⟩)
  have hle : (survivors (observedMask D) univ (fun j => (x j, u j))).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (hD (x i) (x j) _ _ hj)
    intro k hk
    exact mem_inter.mpr ⟨(mem_survivors.mp hk).2 i, (mem_survivors.mp hk).2 j⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h|h <;> simp [h]

variable [Fintype W] (P : Law W)

/-- l independent words from the hidden law. -/
def moment (p : ℝ) (l : ℕ) := countSum p P.val D.sets univ l

theorem moment_one (p : ℝ) : moment D P p 1 = gap p q := by
  rw [moment, countSum_succ]
  simp only [countSum_zero, univ_inter, D.card, ← sum_mul, P.total, one_mul]

theorem observed_eq [NeZero M] (hD : Separated D) (p : ℝ) (hl : 0 < l) :
    observedSum D P p univ l = M * moment D P p l := by
  let e : ((Fin l → W) × (Fin l → Fin M)) ≃ (Fin l → W × Fin M) :=
    (Equiv.arrowProdEquivProdArrow (Fin l) (fun _ => W) (fun _ => Fin M)).symm
  unfold observedSum moment countSum
  rw [← e.sum_comp (fun x => (∏ j, P.val (x j).1) *
    gap p (survivors (observedMask D) univ x).card), Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change (∑ u : Fin l → Fin M, (∏ j, P.val (x j)) *
    gap p (survivors (observedMask D) univ (fun j => (x j,u j))).card) = _
  rw [← Finset.mul_sum, sum_shifts D hD p hl]
  ring

variable [NeZero M] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Both exact scores in terms of the unshifted word intersection counts. The l = 1
term in the sum uses the constant moment gap p q, independently of the hidden law. -/
theorem score_series (hD : Separated D) (hn : 0 < n) {p : ℝ} (hp : p = 0 ∨ 1 ≤ p) :
    score (row D P hn) p =
    (1-D.rate)^n * (gap p M / M) +
      ∑ k ∈ range n, bin (1-D.rate) (D.rate/q) n (k+1) * moment D P p (k+1) := by
  rw [row_count D P hn hp, bin_expansion, sum_range_succ', add_comm, mul_add,
    bin_zero, Finset.mul_sum]
  congr 1
  · simp only [observedSum, countSum_zero, card_univ, Fintype.card_fin]
    ring
  refine sum_congr rfl fun k _ => ?_
  rw [observed_eq D P hD p (Nat.succ_pos k)]
  have hM : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  field_simp

end
end MinimaxTesting.Mask
