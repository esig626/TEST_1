import Statement
import Statement.FiniteOptimizer

/-! One-step bounds for a sequential optimizer on a finite proposal. -/
set_option autoImplicit false
namespace MinimaxTesting.MW
noncomputable section
variable {M D : ℕ}

def pot (v w : Weights M) (α : ℝ) := avg v (fun i => Real.log (w.val i)) / α

theorem pot_start (hM : 0 < M) (α : ℝ) (v : Weights M) :
    pot v (start hM) α = -(Real.log M / α) := by
  simp [pot, avg, start, ← Finset.sum_mul, v.sum_one, Real.log_inv, neg_div]

theorem pot_le (v w : Weights M) {α : ℝ} (hα : 0 < α)
    (hw : ∀ i, 0 < w.val i) : pot v w α ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (avg_le v ?_) hα.le
  intro i
  apply Real.log_nonpos (hw i).le
  exact (Finset.single_le_sum (f := w.val) (fun j _ => w.nonnegative j)
    (Finset.mem_univ i)).trans_eq w.sum_one

theorem online_step (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (w v : Weights M) (hw : ∀ i, 0 < w.val i)
    {z : Fin M → ℝ} (hz : ∀ i, 0 ≤ z i)
    (g : Fin M → ℝ) (hg : ∀ i, 0 ≤ g i) (hb : ∀ i, g i ≤ M/η)
    (ha : ∀ i, |g i - pull η (Power.gain (smooth hM hη w) z) i| ≤ η)
    {α : ℝ} (hα : 0 < α) (hstep : α * (M/η) ≤ η) :
    Power.normalized v z - 3*η + pot v w α ≤
      avg w g + pot v (step w g hg α hα) α ∧
    avg w g ≤ Power.normalized (smooth hM hη w) z + η := by
  let r := pull η (Power.gain (smooth hM hη w) z)
  have hc := mix_support hM hη w hz
  have h := one_step w v g hg α hα hw (fun i =>
    (mul_le_mul_of_nonneg_left (hb i) hα.le).trans hstep)
  have hu : Power.normalized v z - 2*η ≤ avg v g := by
    have he : avg v r ≤ avg v g + η := avg_bound v fun i => by
      have := (abs_le.mp (ha i)).1
      unfold r
      linarith
    have hx := (mix_support hM hη v hz).2.2.2.1
    have ht : Power.normalized (smooth hM hη v) z ≤ avg v r := hc.2.2.1 v
    linarith
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hη.2)
    have hn : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0,hM⟩, Finset.mem_univ _⟩
    have h2 := mul_le_mul_of_nonneg_left (Power.normalize v hz hn).1.2 hη.1.le
    have hl : Power.normalized v z - 3 * η ≤ (1-η) * avg v g := by
      linarith [sq_nonneg η]
    rw [mul_comm, ← le_div_iff₀ hα, sub_div] at h
    unfold pot
    linarith
  · have he : avg w g ≤ avg w r + η := avg_bound w fun i => by
      have := (abs_le.mp (ha i)).2
      unfold r
      linarith
    exact he.trans_eq (congrArg (· + η) hc.2.1)

theorem shift_square (π : Weights D) (f : Fin D → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    avg π (fun i => (a + (f i - avg π f))^2) ≤ a^2 + 1 := by
  have h : avg π (fun i => (a + (f i - avg π f))^2) =
      avg π (fun i => f i ^ 2 + (2*a-2*avg π f)*f i + (a-avg π f)^2) :=
    congrArg (avg π) (funext fun i => by ring)
  rw [h]
  have hb : avg π (fun i => f i ^ 2) ≤ 1 :=
    avg_le π fun i => by nlinarith [(hf i).1, (hf i).2]
  have hlin (b : ℝ) : ∑ i, π.val i * (b*f i) = b * avg π f := by
    rw [avg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [avg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, π.sum_one, one_mul]
  unfold avg at hlin hb
  rw [hlin]
  linarith only [hb, sq_nonneg (∑ i, π.val i * f i)]

end
end MinimaxTesting.MW
