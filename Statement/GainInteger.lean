import Statement
import Statement.GainRound

/-! Clearing the denominators of the weights and of one input vector. -/
set_option autoImplicit false

namespace MinimaxTesting.MW.GainInt
variable {M Q : ℕ}

/-- Twice the mass in units of the sample numerator. -/
def mass (b : Fin M → ℕ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, min (b i) (b j)

/-- Numerator of a weighted smoothed coordinate. -/
def coord (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) : ℕ :=
  (M * (Q-1) * a i + d) * b i

/-- Check the sign before using natural subtraction. -/
def check (p : ℕ) (x : Fin M → ℕ) (i : Fin M) (A B : ℕ) : Bool :=
  decide (B ≤ A ∧ A ^ p * x i ^ (p * (p-1)) ≤
    (A-B) ^ p * (∑ j, x j ^ p) ^ (p-1))

def accepts (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) (k : ℕ) : Bool :=
  if mass b = 0 then decide (k = 0)
  else check (M+2) (coord Q d a b) i (2 * Q * b i) (k * mass b)

theorem check_iff {p : ℕ} (hp : 1 < p) (x : Fin M → ℕ) (i : Fin M) (A B : ℕ) :
    check p x i A B = true ↔
      (A : ℝ) * Power.normal (p : ℝ) (fun j => (x j : ℝ)) i ≤ (A : ℝ) - B := by
  rw [check, decide_eq_true_eq,
    Power.normal_test hp (fun j => Nat.cast_nonneg (x j)) i (Nat.cast_nonneg A), sub_nonneg]
  by_cases h : B ≤ A
  · have h' : (B : ℝ) ≤ A := by exact_mod_cast h
    rw [and_iff_right h, and_iff_right h', ← Nat.cast_sub h]
    norm_cast
  · have h' : ¬(B : ℝ) ≤ A := by exact_mod_cast h
    simp [h, h']

theorem mass_eq (b : Fin M → ℕ) (z : Fin M → ℝ) {e : ℕ}
    (hb : ∀ j, (b j : ℝ) = e * z j) :
    (mass b : ℝ) = 2 * e * Power.pairMass z := by
  rw [mass, Power.pairMass]
  push_cast
  rw [show 2 * (e : ℝ) * ((∑ i, ∑ j ∈ Finset.univ.erase i, min (z i) (z j)) / 2) =
    (e : ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i, min (z i) (z j)) by ring]
  simp_rw [hb, Finset.mul_sum, mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) e)]

theorem coord_eq (hM : 0 < M) (hQ : 0 < Q) (a b : Fin M → ℕ) (w : Weights M)
    (z : Fin M → ℝ) {d e : ℕ} (ha : ∀ j, (a j : ℝ) = d * w.val j)
    (hb : ∀ j, (b j : ℝ) = e * z j) (i : Fin M) :
    (coord Q d a b i : ℝ) =
      ((M : ℝ) * Q * d * e) * ((smooth hM (resolution hQ) w).val i * z i) := by
  have hm : (0 : ℝ) < M := by positivity
  have hq : (0 : ℝ) < Q := by positivity
  simp only [coord, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hQ, Nat.cast_one, ha, hb, smooth]
  field_simp

theorem accepts_iff (hM : 0 < M) (hQ : 0 < Q) (a b : Fin M → ℕ) (w : Weights M)
    (z : Fin M → ℝ) (hz : ∀ j, 0 ≤ z j) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : ∀ j, (a j : ℝ) = d * w.val j) (hb : ∀ j, (b j : ℝ) = e * z j)
    (i : Fin M) (k : ℕ) :
    accepts Q d a b i k = true ↔
      (k : ℝ) / Q ≤ Power.gain (smooth hM (resolution hQ) w) z i := by
  have hq : (0 : ℝ) < Q := by positivity
  have him : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let u := smooth hM (resolution hQ) w
  let x := fun j => u.val j * z j
  have hx (j) : 0 ≤ x j := mul_nonneg (u.nonnegative j) (hz j)
  have hH := mass_eq b z hb
  have h0 : mass b = 0 ↔ Power.pairMass z = 0 := by
    rw [← Nat.cast_eq_zero (R := ℝ), hH, mul_eq_zero, or_iff_right (by positivity)]
  unfold accepts
  split
  · rename_i hy
    rw [Power.gain, show Power.pairMass z = 0 from h0.mp hy]
    simp [div_le_iff₀ hq]
  · rename_i hy
    have hh := Power.deficit_bounds u hz him
    have hp : 0 < Power.pairMass z := lt_of_le_of_ne (hh.1.trans hh.2)
      (Ne.symm (mt h0.mpr hy))
    have hscale : 0 < (M : ℝ) * Q * d * e := by positivity
    have hx' : (fun j => (coord Q d a b j : ℝ)) =
        fun j => ((M : ℝ) * Q * d * e) * x j := funext (coord_eq hM hQ a b w z ha hb)
    rw [check_iff (by omega), hx', Power.normal_scale (by omega) hscale hx]
    push_cast
    rw [hb, hH]
    change _ ↔ (k : ℝ) / Q ≤ (z i - z i * Power.normal ((M : ℝ) + 2) x i) / Power.pairMass z
    rw [le_div_iff₀ hp]
    conv_rhs => rw [le_sub_comm, ← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (Q : ℝ) * e)]
    have heq : 2 * (Q : ℝ) * e * ((k : ℝ) / Q * Power.pairMass z) =
        (k : ℝ) * (2 * e * Power.pairMass z) := by field_simp
    rw [mul_sub (2 * (Q : ℝ) * e), heq, ← mul_assoc (2 * (Q : ℝ) * e) (z i),
      mul_assoc (2 * (Q : ℝ)) (e : ℝ) (z i)]

/-- Inspect the remaining bits from high to low. -/
def search (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | h+1, lo =>
    let mid := lo + 2^h
    search f h (if f mid then mid else lo)

theorem search_eq {f : ℕ → Bool} {t : ℕ} (hf : ∀ k, f k = true ↔ k ≤ t)
    (h lo : ℕ) (hlo : lo ≤ t) (hhi : t < lo + 2^h) : search f h lo = t := by
  induction h generalizing lo with
  | zero =>
    rw [search]
    rw [pow_zero] at hhi
    omega
  | succ h ih =>
    rw [pow_succ] at hhi
    rw [search]
    dsimp only
    split
    · rename_i he
      exact ih _ ((hf _).mp he) (by omega)
    · rename_i he
      exact ih _ hlo (lt_of_not_ge (mt (hf _).mpr he))

def ticks (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) : ℕ :=
  search (accepts Q d a b i) ((M * Q^2).log2 + 1) 0

def numerator (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) : ℕ :=
  M * (Q-1) * ticks Q d a b i + ∑ j, ticks Q d a b j

theorem tick_iff (hQ : 0 < Q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (M / (1 / Q))) (k : ℕ) :
    (k : ℝ) / Q ≤ r ↔ k ≤ tick M Q r := by
  have hq : (0 : ℝ) < Q := by positivity
  constructor
  · intro hk
    have h := (div_le_iff₀ hq).mp (hk.trans hr.2)
    rw [one_div, div_inv_eq_mul, mul_assoc, ← sq] at h
    have hb : k ≤ M * Q^2 := by exact_mod_cast h
    exact Nat.le_findGreatest (P := fun j => (j : ℝ) / Q ≤ r) hb hk
  · intro hk
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hk) hq.le).trans (tick_bounds hQ hr).1

theorem ticks_eq (hM : 0 < M) (hQ : 0 < Q) (a b : Fin M → ℕ) (w : Weights M)
    (z : Fin M → ℝ) (hz : ∀ j, 0 ≤ z j) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : ∀ j, (a j : ℝ) = d * w.val j) (hb : ∀ j, (b j : ℝ) = e * z j)
    (i : Fin M) :
    ticks Q d a b i = tick M Q (Power.gain (smooth hM (resolution hQ) w) z i) := by
  have hr := raw_bounds hM (resolution hQ) w hz i
  apply search_eq (fun k => (accepts_iff hM hQ a b w z hz hd he ha hb i k).trans
    (tick_iff hQ hr k)) _ _ (Nat.zero_le _)
  rw [zero_add]
  exact lt_of_le_of_lt (Nat.findGreatest_le _) Nat.lt_log2_self

theorem numerator_eq (hM : 0 < M) (hQ : 0 < Q) (a b : Fin M → ℕ) (w : Weights M)
    (z : Fin M → ℝ) (hz : ∀ j, 0 ≤ z j) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : ∀ j, (a j : ℝ) = d * w.val j) (hb : ∀ j, (b j : ℝ) = e * z j)
    (i : Fin M) :
    roundGain hM hQ w z i = (numerator Q d a b i : ℝ) / (M * (Q : ℝ)^2) := by
  have hq : (0 : ℝ) < Q := by positivity
  have hm : (0 : ℝ) < M := by positivity
  simp only [roundGain, pull, rawGrid, numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
    Nat.cast_sub hQ, Nat.cast_one, ticks_eq hM hQ a b w z hz hd he ha hb, ← Finset.sum_div]
  field_simp

end MinimaxTesting.MW.GainInt
