import Statement
import Statement.RegisterBounds
import Statement.RegisterTrials

/-! From register invariants to explicit storage widths, including every
partial sum and the factors in the rational accumulation. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Register
open MW.GainInt
variable {M Q L V t : ℕ} {u : Register M}

def width (L t : ℕ) := L * (t * (t+1) / 2 + t + 1) + 1

def Stored (L t : ℕ) (u : Register M) : Prop :=
  totalWeight u ≤ 2^(L*(t+1)) ∧
  u.den < 2^width L t ∧ u.den * t < 2^width L t ∧ u.num < 2^width L t

theorem factor_info (hM : 0 < M) (hQ : 0 < Q) :
    2 ≤ factor M Q ∧ M * Q ≤ factor M Q := by
  unfold factor
  constructor
  · rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  · exact Nat.mul_le_mul ((Nat.le_self_pow (by decide : 2 ≠ 0) M).trans (by omega))
      (Nat.le_self_pow (by decide : 4 ≠ 0) Q)

theorem expand {x n : ℕ} (hL : factor M Q ≤ 2^L) (h : x ≤ factor M Q ^ n) :
    x ≤ 2^(L*n) := by
  rw [pow_mul]
  exact h.trans (Nat.pow_le_pow_left hL _)

theorem stored (hM : 0 < M) (hQ : 0 < Q) (hL : factor M Q ≤ 2^L) (hu : Safe Q t u) :
    Stored L t u := by
  let K := factor M Q
  obtain ⟨h2,hMQ⟩ := factor_info hM hQ
  have hk : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) h2
  have ht : t ≤ K^t := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2 t)
  let b := t * (t+1) / 2
  have hf : K^(b + t + 1) < 2^width L t := by
    refine lt_of_le_of_lt (expand hL (le_refl (K^(b+t+1)))) ?_
    unfold width
    rw [pow_succ 2 (L*_)]
    have h : 0 < (2:ℕ)^(L*(b+t+1)) := by positivity
    exact lt_of_eq_of_lt (show 2^(L*(b+t+1)) = 2^(L*(b+t+1))*1 by ring)
      (Nat.mul_lt_mul_of_pos_left (by decide) h)
  have hdt : u.den * t ≤ K^(b+t) := by
    rw [pow_add]
    exact Nat.mul_le_mul hu.denom ht
  refine ⟨expand hL (hu.weight.trans ?_), ?_, ?_, hu.numer.trans_lt ?_⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ hQ).trans hMQ)
  · exact (hu.denom.trans (Nat.pow_le_pow_right hk (by unfold b; omega))).trans_lt hf
  · exact (hdt.trans (Nat.pow_le_pow_right hk (by omega))).trans_lt hf
  · rw [show t * M * Q * u.den = u.den * t * (M*Q) by ring]
    apply lt_of_le_of_lt _ hf
    rw [pow_succ K (b+t)]
    exact Nat.mul_le_mul hdt hMQ

/-- V covers 2^(L(t+1)) and the largest fresh vector entry. -/
def AdvanceSpace (L V Q t : ℕ) (u : Register M) (b : Vector ℕ M) : Prop :=
  let a := u.weights.get
  let d := totalWeight u
  let D := d * M * Q^2
  let C := numerator Q d a b.get
  let c := score Q d a b.get
  let W := 2^width L (t+1)
  Stored L t u ∧ Stored L (t+1) (advance Q u b) ∧
  SearchSpace V Q d a b.get ∧
  D ≤ 2^(L*(t+1)) ∧
  (∀ i, C i ≤ M^2 * Q^3 ∧ M^2 * Q^4 + C i ≤ factor M Q) ∧
  (∀ I : Finset (Fin M), (∑ i ∈ I, a i) ≤ 2^(L*(t+1)) ∧
    (∑ i ∈ I, ticks Q d a b.get i) ≤ M^2 * Q^3 ∧
    (∑ i ∈ I, a i * C i) ≤ 2^(L*(t+2)) ∧
    (∑ i ∈ I, update Q d a b.get i) ≤ 2^(L*(t+2))) ∧
  u.num * D < W ∧ u.den * c < W ∧ u.den * D < W

theorem space (hM : 0 < M) (hQ : 0 < Q) (hL : factor M Q ≤ 2^L) (hu : Safe Q t u)
    (hV : 2^(L*(t+1)) ≤ V) (b : Vector ℕ M) (hb : ∀ i, b.get i ≤ V) :
    AdvanceSpace L V Q t u b := by
  let a := u.weights.get
  let d := totalWeight u
  let D := d * M * Q^2
  let c := score Q d a b.get
  have ht := stored hM hQ hL hu
  have ht' := stored hM hQ hL (safe_advance hM hQ hu b)
  obtain ⟨h2,hMQ⟩ := factor_info hM hQ
  have hk : factor M Q ≤ V := by
    apply hL.trans (le_trans _ hV)
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_succ]; omega)
  have hm := (Nat.le_mul_of_pos_right M hQ).trans (hMQ.trans hk)
  have hq := (Nat.le_mul_of_pos_left Q hM).trans (hMQ.trans hk)
  obtain ⟨hn,hs,hD,_,_⟩ := stage hM hQ hu b
  have hs' : c ≤ 2^(L*(t+2)) := by
    apply expand hL
    apply hs.trans
    rw [show t+2 = t+1+1 by rfl, pow_succ' _ (t+1)]
    exact Nat.mul_le_mul hMQ hD
  refine ⟨ht,ht',search_space hM hQ (h2.trans hk) hm hq (ht.1.trans hV)
    a b.get (get_le u) hb,expand hL hD,fun i => ⟨hn i,?_⟩,?_,?_,?_,ht'.2.1⟩
  · have h := (hn i).trans
      (Nat.mul_le_mul_left (M^2) (Nat.pow_le_pow_right hQ (by decide : 3 ≤ 4)))
    unfold factor
    rw [mul_assoc 2, two_mul]
    exact Nat.add_le_add_left h _
  · intro I
    have huI := Finset.subset_univ I
    refine ⟨(Finset.sum_le_sum_of_subset huI).trans ht.1,
      (Finset.sum_le_sum_of_subset huI).trans ?_,(Finset.sum_le_sum_of_subset huI).trans hs',
      (Finset.sum_le_sum_of_subset huI).trans ?_⟩
    · exact (Nat.le_add_left _ _).trans (hn ⟨0,hM⟩)
    · have h := ht'.1
      simp only [totalWeight, advance, ofFn_read] at h
      exact h
  · exact (Nat.le_add_right (u.num * D) (u.den * c)).trans_lt ht'.2.2.2
  · exact (Nat.le_add_left (u.den * c) (u.num * D)).trans_lt ht'.2.2.2

/-- No assumptions on the code order, the draw, or the proposal mass. -/
theorem vector_le {n d : ℕ} (J : ℕ) (e : Prefix.Pairs M → Prefix.Code M d)
    (x : Data M d n) (i : Fin M) :
    (vector J e x).get i ≤ (J+1)^(n*d)*M^n := by
  have h (k : Fin (d+2)) : component J M k ≤ M * (J+1)^d := by
    unfold component
    split
    · exact Nat.zero_le _
    · have hk : k.val-1 ≤ d := by omega
      dsimp only
      apply Nat.mul_le_mul_left
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ J) _)).trans_eq
        (by rw [← pow_add, Nat.add_sub_of_le hk])
  rw [vector, ofFn_read]
  calc
    _ ≤ ∏ _j : Fin n, M * (J+1)^d :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ _ => h _)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
        Nat.mul_comm d n, Nat.mul_comm]

end MinimaxTesting.Work.Register
