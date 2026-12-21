import Statement
import Statement.RegisterCost

/-! Sizes in the counted threshold tests. Bound the factors of products
separately, since the final product can vanish. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Register
open MW.GainInt
open MinimaxTesting.Work.Register.Count (digits)

variable {M Q V d : ℕ}

def ceiling (V p : ℕ) := V ^ (4*p^2)

/-- Powers include every partial multiplication from the initial one.
The partial sums allow arbitrary orders of accumulation. -/
def TrialSpace (V Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) (k : ℕ) : Prop :=
  let p := M + 2
  let x := coord Q d a b
  let A := 2 * Q * b i
  let B := k * mass b
  let S := ∑ j, x j ^ p
  let W := ceiling V p
  k ≤ V^4 ∧
  (∀ (I : Finset (Fin M)) (J : Fin M → Finset (Fin M)),
    (∑ r ∈ I, ∑ j ∈ J r, min (b r) (b j)) ≤ V^3) ∧
  A ≤ V^3 ∧ B ≤ V^7 ∧
  (∀ j, M * (Q-1) * a j + d ≤ V^3 ∧ x j ≤ V^4 ∧
    ∀ r ≤ p*(p-1), x j ^ r ≤ W) ∧
  (∀ I : Finset (Fin M), (∑ j ∈ I, x j ^ p) ≤ V^(4*p+1)) ∧
  (∀ r ≤ p, A ^ r ≤ W ∧ (A-B) ^ r ≤ W) ∧
  (∀ r ≤ p-1, S ^ r ≤ W) ∧
  A^p * x i ^ (p*(p-1)) ≤ W ∧ (A-B)^p * S^(p-1) ≤ W

theorem pow_within {x m r p : ℕ} (hv : 0 < V) (hx : x ≤ V^m)
    (hr : m * r ≤ 4*p^2) : x^r ≤ ceiling V p := by
  apply (Nat.pow_le_pow_left hx r).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hv hr

theorem trial_space (hM : 0 < M) (hQ : 0 < Q) (hV : 2 ≤ V) (hm : M ≤ V) (hq : Q ≤ V)
    (hd : d ≤ V) (a b : Fin M → ℕ) (ha : ∀ j, a j ≤ d) (hb : ∀ j, b j ≤ V)
    (i : Fin M) (k : ℕ) (hk : k < 2^digits M Q) :
    TrialSpace V Q d a b i k := by
  obtain ⟨_,_,hA,hB,hS,hL,hR⟩ := sizes hM hQ hV hm hq hd a b ha hb i k hk
  let p := M + 2
  have hv : 0 < V := by omega
  have hp : 1 ≤ p := by unfold p; omega
  have hp' : p ≤ p^2 := Nat.le_self_pow (by decide) _
  refine ⟨trial_le hM hQ hV hm hq k hk,?_,hA,hB,?_,?_,?_,?_,hL,hR⟩
  · intro I J
    have hx (r : Fin M) : (∑ j ∈ J r, min (b r) (b j)) ≤ V * V := by
      calc
        _ ≤ ∑ _j ∈ J r, V := Finset.sum_le_sum fun j _ => (min_le_right _ _).trans (hb j)
        _ ≤ ∑ _j : Fin M, V := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = M * V := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hm
    calc
      _ ≤ ∑ _r ∈ I, V * V := Finset.sum_le_sum fun r _ => hx r
      _ ≤ ∑ _r : Fin M, V * V := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = M * (V * V) := by simp
      _ ≤ V * (V * V) := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  · intro j
    have hx := coord_le hM hQ hm hq hd a b ha hb j
    refine ⟨?_,hx,fun r hr => pow_within hv hx ?_⟩
    · have hh : M * (Q-1) + 1 ≤ M * Q := by
        calc
          _ ≤ M * (Q-1) + M := Nat.add_le_add_left hM _
          _ = _ := by rw [← mul_add_one, Nat.sub_add_cancel (show 1 ≤ Q from hQ)]
      calc
        _ ≤ M * (Q-1) * d + d := Nat.add_le_add_right (Nat.mul_le_mul_left _ (ha j)) _
        _ = (M * (Q-1) + 1) * d := by ring
        _ ≤ (V * V) * V := Nat.mul_le_mul (hh.trans (Nat.mul_le_mul hm hq)) hd
        _ = _ := by ring
    · exact Nat.mul_le_mul_left 4 (hr.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  · exact fun I => (Finset.sum_le_sum_of_subset (Finset.subset_univ I)).trans hS
  · intro r hr
    have h : 3*r ≤ 4*p^2 := by change r ≤ p at hr; omega
    exact ⟨pow_within hv hA h,pow_within hv ((Nat.sub_le _ _).trans hA) h⟩
  · intro r hr
    apply pow_within hv hS
    change (4*p+1) * r ≤ 4*p^2
    have hh : (4*p+1) * (p-1) + (4*p+1) = 4*p^2+p := by
      rw [← mul_add_one, Nat.sub_add_cancel hp]
      ring
    change r ≤ p-1 at hr
    exact (Nat.mul_le_mul_left _ hr).trans (by omega)

/-- All shift magnitudes and every visited midpoint, including on an
all-reject or an all-accept branch. -/
def SearchSpace (V Q d : ℕ) (a b : Fin M → ℕ) : Prop :=
  2^digits M Q ≤ V^4 ∧
    ∀ i, let r := traced (accepts Q d a b i) (digits M Q) 0
         r.1 = ticks Q d a b i ∧ r.2.length = digits M Q ∧
         ∀ k ∈ r.2, TrialSpace V Q d a b i k

theorem search_space (hM : 0 < M) (hQ : 0 < Q) (hV : 2 ≤ V) (hm : M ≤ V) (hq : Q ≤ V)
    (hd : d ≤ V) (a b : Fin M → ℕ) (ha : ∀ j, a j ≤ d) (hb : ∀ j, b j ≤ V) :
    SearchSpace V Q d a b := by
  constructor
  · have h : 0 < M * Q^2 := by positivity
    calc
      2^digits M Q = 2^(M * Q^2).log2 * 2 := pow_succ _ _
      _ ≤ M * Q^2 * 2 := Nat.mul_le_mul_right _ (Nat.log2_self_le h.ne')
      _ ≤ V * V^2 * V := Nat.mul_le_mul (Nat.mul_le_mul hm (Nat.pow_le_pow_left hq _)) hV
      _ = _ := by ring
  · intro i
    obtain ⟨ht,hl,hk⟩ := traced_spec (accepts Q d a b i) (digits M Q) 0
    refine ⟨ht,hl,fun k h => trial_space hM hQ hV hm hq hd a b ha hb i k ?_⟩
    simpa only [zero_add] using hk k h

end MinimaxTesting.Work.Register
