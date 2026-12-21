import Statement
import Statement.GainInteger

/-! Bounds on the integer operands in the binary search. -/
set_option autoImplicit false

namespace MinimaxTesting.MW.GainInt
variable {M Q V d : ℕ}

theorem coord_le (hM : 0 < M) (hQ : 0 < Q) (hm : M ≤ V) (hq : Q ≤ V) (hd : d ≤ V)
    (a b : Fin M → ℕ) (ha : ∀ j, a j ≤ d) (hb : ∀ j, b j ≤ V) (i : Fin M) :
    coord Q d a b i ≤ V^4 := by
  have h : M * (Q-1) + 1 ≤ M * Q := by
    calc
      _ ≤ M * (Q-1) + M := Nat.add_le_add_left hM _
      _ = _ := by rw [← mul_add_one, Nat.sub_add_cancel (show 1 ≤ Q by omega)]
  calc
    _ ≤ (M * (Q-1) * d + d) * V := Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ha i)) _) (hb i)
    _ = ((M * (Q-1) + 1) * d) * V := by ring
    _ ≤ ((V * V) * V) * V := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (h.trans (Nat.mul_le_mul hm hq)) hd)
    _ = _ := by ring

theorem mass_le (hm : M ≤ V) (b : Fin M → ℕ) (hb : ∀ j, b j ≤ V) :
    mass b ≤ V^3 := by
  have h (i : Fin M) : (∑ j ∈ Finset.univ.erase i, min (b i) (b j)) ≤ M * V := by
    calc
      _ ≤ ∑ _j ∈ (Finset.univ.erase i), V := Finset.sum_le_sum fun j _ =>
        (min_le_right _ _).trans (hb j)
      _ ≤ ∑ _j : Fin M, V := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = M * V := by simp
  calc
    _ ≤ ∑ _j : Fin M, M * V := Finset.sum_le_sum fun i _ => h i
    _ = M * (M * V) := by simp
    _ ≤ V * (V * V) := Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hm)
    _ = _ := by ring

theorem trial_le (hM : 0 < M) (hQ : 0 < Q) (hV : 2 ≤ V) (hm : M ≤ V) (hq : Q ≤ V)
    (k : ℕ) (hk : k < 2^((M * Q^2).log2 + 1)) :
    k ≤ V^4 := by
  have h : 0 < M * Q^2 := by positivity
  calc
    _ ≤ 2^((M * Q^2).log2 + 1) := hk.le
    _ = 2^(M * Q^2).log2 * 2 := pow_succ _ _
    _ ≤ (M * Q^2) * 2 := Nat.mul_le_mul_right _ (Nat.log2_self_le h.ne')
    _ ≤ (V * V^2) * V := Nat.mul_le_mul (Nat.mul_le_mul hm (Nat.pow_le_pow_left hq 2)) hV
    _ = _ := by ring

theorem products_le {p : ℕ} (hp : 1 ≤ p) (hV : 2 ≤ V) (hm : M ≤ V)
    (x : Fin M → ℕ) (hx : ∀ j, x j ≤ V^4) (i : Fin M) (A B : ℕ) (hA : A ≤ V^3) :
    let S := ∑ j, x j ^ p
    S ≤ V^(4*p+1) ∧ A^p * x i ^ (p * (p-1)) ≤ V^(4*p^2) ∧
      (A-B)^p * S^(p-1) ≤ V^(4*p^2) := by
  intro S
  have hv : 0 < V := by omega
  have hs : S ≤ V^(4*p+1) := by
    calc
      _ ≤ ∑ _j : Fin M, (V^4)^p := Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hx j) p
      _ = M * (V^4)^p := by simp
      _ ≤ V * (V^4)^p := Nat.mul_le_mul_right _ hm
      _ = _ := by rw [pow_succ _ (4*p), pow_mul, mul_comm]
  refine ⟨hs, ?_, ?_⟩
  · calc
      _ ≤ (V^3)^p * (V^4)^(p * (p-1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hA _) (Nat.pow_le_pow_left (hx i) _)
      _ = V^(3*p + 4*(p*(p-1))) := by rw [pow_add V (3*p), pow_mul V 3, pow_mul V 4]
      _ ≤ _ := Nat.pow_le_pow_right hv (by
        have h : p * (p-1) + p = p^2 := by rw [← mul_add_one, Nat.sub_add_cancel hp, sq]
        omega)
  · calc
      _ ≤ (V^3)^p * (V^(4*p+1))^(p-1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans hA) _)
          (Nat.pow_le_pow_left hs _)
      _ = V^(3*p + (4*p+1)*(p-1)) := by rw [pow_add V (3*p), pow_mul V 3, pow_mul V (4*p+1)]
      _ ≤ _ := Nat.pow_le_pow_right hv (by
        have h : (4*p+1) * (p-1) + (4*p+1) = 4*p^2+p := by
          rw [← mul_add_one, Nat.sub_add_cancel hp]
          ring
        omega)

theorem sizes (hM : 0 < M) (hQ : 0 < Q) (hV : 2 ≤ V) (hm : M ≤ V) (hq : Q ≤ V)
    (hd : d ≤ V) (a b : Fin M → ℕ) (ha : ∀ j, a j ≤ d) (hb : ∀ j, b j ≤ V) (i : Fin M)
    (k : ℕ) (hk : k < 2^((M * Q^2).log2 + 1)) :
    let p := M + 2
    let x := coord Q d a b
    let A := 2 * Q * b i
    let B := k * mass b
    let S := ∑ j, x j ^ p
    x i ≤ V^4 ∧ mass b ≤ V^3 ∧ A ≤ V^3 ∧ B ≤ V^7 ∧
      S ≤ V^(4*p+1) ∧ A^p * x i ^ (p * (p-1)) ≤ V^(4*p^2) ∧
      (A-B)^p * S^(p-1) ≤ V^(4*p^2) := by
  intro p x A B S
  have hx : ∀ j, x j ≤ V^4 := coord_le hM hQ hm hq hd a b ha hb
  have hy := mass_le hm b hb
  have hA : A ≤ V^3 := (Nat.mul_le_mul (Nat.mul_le_mul hV hq) (hb i)).trans_eq (by ring)
  have hB : B ≤ V^7 := (Nat.mul_le_mul (trial_le hM hQ hV hm hq k hk) hy).trans_eq (by ring)
  exact ⟨hx i, hy, hA, hB, products_le (p := p) (by unfold p; omega) hV hm x hx i A B hA⟩

/-- Binary search instrumented with the list of tested thresholds. -/
def traced (f : ℕ → Bool) : ℕ → ℕ → ℕ × List ℕ
  | 0, lo => (lo, [])
  | h+1, lo =>
    let mid := lo + 2^h
    let r := traced f h (if f mid then mid else lo)
    (r.1, mid :: r.2)

theorem traced_spec (f : ℕ → Bool) (h lo : ℕ) :
    let r := traced f h lo
    r.1 = search f h lo ∧ r.2.length = h ∧ ∀ k ∈ r.2, k < lo + 2^h := by
  induction h generalizing lo with
  | zero => simp [traced, search]
  | succ h ih =>
    let mid := lo + 2^h
    let lo' := if f mid then mid else lo
    have hlo : lo' ≤ lo + 2^h := by unfold lo' mid; split; exact le_rfl; exact Nat.le_add_right _ _
    obtain ⟨he, hl, hb⟩ := ih lo'
    rw [traced, search]
    refine ⟨he, congrArg Nat.succ hl, fun k hk => ?_⟩
    rw [pow_succ]
    rcases List.mem_cons.mp hk with heq | ht
    · rw [heq]
      have : 0 < 2^h := by positivity
      omega
    · exact (hb k ht).trans_le (by omega)

end MinimaxTesting.MW.GainInt
