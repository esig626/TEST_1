import Statement
import Statement.ConvolutionBackward

/-! Endpoint tilting by the minimum of two products of grid levels. -/
set_option autoImplicit false
namespace MinimaxTesting.Convolution
noncomputable section

variable {C d : ℕ} {β t : ℝ} {u v : Fin C → ℝ} {c : Fin C → Option (Bin d)}

/-- A code is needed only for letters that can contribute to the pair minimum. -/
structure Represents (β t : ℝ) (u v : Fin C → ℝ) (c : Fin C → Option (Bin d)) : Prop where
  nonneg : ∀ i, 0 ≤ u i ∧ 0 ≤ v i
  discard : ∀ i, c i = none → u i = 0 ∨ v i = 0
  levels : ∀ i k, c i = some k → u i = t * β^k.1.val ∧ v i = t * β^k.2.val

def tilt (β t : ℝ) (n : ℕ) (s : State) : ℝ :=
  t^n * min (β^s.1) (β^s.2)

theorem decode (hc : Represents β t u v c) (n : ℕ) (x : Fin n → Fin C) :
    let a := ∏ j, u (x j)
    let b := ∏ j, v (x j)
    (finish c n x = none → a = 0 ∨ b = 0) ∧
      ∀ s, finish c n x = some s → a = t^n * β^s.1 ∧ b = t^n * β^s.2 := by
  induction n with
  | zero =>
    refine ⟨by simp [finish], fun s hs => ?_⟩
    simp [finish] at hs
    subst s
    simp
  | succ n ih =>
    dsimp only
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, finish]
    have hx := ih (Fin.tail x)
    cases hi : c (x 0) with
    | none =>
      rcases hc.discard _ hi with he | he <;> simp [he]
    | some k =>
      cases hs : finish c n (Fin.tail x) with
      | none =>
        rcases hx.1 hs with he | he
        · refine ⟨fun _ => Or.inl ?_, by simp⟩
          exact mul_eq_zero_of_right _ he
        · refine ⟨fun _ => Or.inr ?_, by simp⟩
          exact mul_eq_zero_of_right _ he
      | some s =>
        obtain ⟨ha,hb⟩ := hx.2 s hs
        obtain ⟨hu,hv⟩ := hc.levels _ _ hi
        refine ⟨by simp, fun r hr => ?_⟩
        simp at hr
        subst r
        change u (x 0) * (∏ j, u (Fin.tail x j)) = _ ∧
          v (x 0) * (∏ j, v (Fin.tail x j)) = _
        rw [hu,hv,ha,hb]
        simp only [shift, pow_succ, pow_add]
        constructor <;> ring

theorem tilt_eq (ht : 0 ≤ t) (hc : Represents β t u v c) (n : ℕ) (x : Fin n → Fin C) :
    (∑ s ∈ box d n, if finish c n x = some s then tilt β t n s else 0) =
      min (∏ j, u (x j)) (∏ j, v (x j)) := by
  have hx := decode hc n x
  cases hs : finish c n x with
  | none =>
    rcases hx.1 hs with he | he
    · have hb := Finset.prod_nonneg (s := Finset.univ) fun j _ => (hc.nonneg (x j)).2
      simp [he, min_eq_left hb]
    · have ha := Finset.prod_nonneg (s := Finset.univ) fun j _ => (hc.nonneg (x j)).1
      simp [he, min_eq_right ha]
  | some s =>
    obtain ⟨ha,hb⟩ := hx.2 s hs
    rw [ha,hb]
    simp [finish_mem c n x s hs, tilt, mul_min_of_nonneg _ _ (pow_nonneg ht n)]

def terminal (p : Bin d → ℝ) (β t : ℝ) (n : ℕ) (s : State) : ℝ :=
  table p n s * tilt β t n s

def total (p : Bin d → ℝ) (β t : ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ box d n, terminal p β t n s

def choose (p : Bin d → ℝ) (β t : ℝ) (n : ℕ) (s : State) : ℝ :=
  terminal p β t n s / total p β t n

theorem choose_law {p : Bin d → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hβ : 0 ≤ β) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ total p β t n ∧ (∀ s, 0 ≤ choose p β t n s) ∧
    (0 < total p β t n → ∑ s ∈ box d n, choose p β t n s = 1) ∧
    (∀ s, 0 < choose p β t n s → 0 < table p n s) := by
  have ht0 (s) : 0 ≤ terminal p β t n s :=
    mul_nonneg (table_nonneg hp _ _) (mul_nonneg (pow_nonneg ht _)
      (le_min (pow_nonneg hβ _) (pow_nonneg hβ _)))
  have hz : 0 ≤ total p β t n := Finset.sum_nonneg fun s _ => ht0 s
  refine ⟨hz, fun s => div_nonneg (ht0 s) hz, ?_, ?_⟩
  · intro h
    unfold choose
    rw [← Finset.sum_div]
    exact div_self h.ne'
  · intro s hs
    rcases (table_nonneg hp n s).eq_or_lt with he | he
    · simp [choose,terminal,← he] at hs
    · exact he

/-- The output law evaluated against a test function. -/
def sample (w : Weights C) (c : Fin C → Option (Bin d)) (β t : ℝ)
    (n : ℕ) (f : (Fin n → Fin C) → ℝ) : ℝ :=
  ∑ s ∈ box d n, choose (grouped w c) β t n s * backward w c n s f

theorem weighted (w : Weights C) (ht : 0 ≤ t) (hc : Represents β t u v c)
    (n : ℕ) (f : (Fin n → Fin C) → ℝ) :
    (∑ s ∈ box d n, terminal (grouped w c) β t n s * backward w c n s f) =
      Prefix.pathMean w n (fun x => min (∏ j, u (x j)) (∏ j, v (x j)) * f x) := by
  have he (s : State) :
      terminal (grouped w c) β t n s * backward w c n s f =
        ∑ x : Fin n → Fin C, (∏ j, w.val (x j)) *
          ((if finish c n x = some s then tilt β t n s else 0) * f x) := by
    rw [terminal, mul_assoc, mul_left_comm, backward_mass, Prefix.pathMean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> ring
  simp_rw [he]
  rw [Finset.sum_comm, Prefix.pathMean]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, tilt_eq ht hc]

theorem total_eq (w : Weights C) (ht : 0 ≤ t) (hc : Represents β t u v c) (n : ℕ) :
    total (grouped w c) β t n =
      Prefix.pathMean w n (fun x => min (∏ j, u (x j)) (∏ j, v (x j))) := by
  have he (s : State) : terminal (grouped w c) β t n s * backward w c n s (fun _ => 1) =
      terminal (grouped w c) β t n s := by
    rcases (table_nonneg (grouped_nonneg w c) n s).eq_or_lt with h | h
    · simp [terminal, ← h]
    · rw [backward_one w c n s h, mul_one]
  simpa only [he, mul_one, total] using weighted w ht hc n (fun _ => 1)

theorem sample_eq (w : Weights C) (ht : 0 ≤ t) (hc : Represents β t u v c)
    (n : ℕ) (f : (Fin n → Fin C) → ℝ) :
    sample w c β t n f =
      Prefix.pathMean w n (fun x => min (∏ j, u (x j)) (∏ j, v (x j)) * f x) /
        total (grouped w c) β t n := by
  rw [← weighted w ht hc n f, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [choose, div_mul_eq_mul_div]

end
end MinimaxTesting.Convolution
