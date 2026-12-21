import Statement
import Statement.PowerSupport

/-! Optimization of normalized deficits on a finite probability space. -/
set_option autoImplicit false
namespace MinimaxTesting.MW
noncomputable section
variable {M D : ℕ}

def smooth (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (w : Weights M) :
    Weights M where
  val i := (1-η)*w.val i + η/M
  nonnegative i := add_nonneg (mul_nonneg (sub_nonneg.mpr hη.2) (w.nonnegative i))
    (div_nonneg hη.1.le (Nat.cast_nonneg M))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, w.sum_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hM.ne' : (M : ℝ) ≠ 0)]
    ring

def pull (η : ℝ) (r : Fin M → ℝ) (i : Fin M) : ℝ :=
  (1-η)*r i + (η/M) * ∑ j, r j

theorem avg_pull (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (w : Weights M) (r : Fin M → ℝ) :
    avg w (pull η r) = avg (smooth hM hη w) r := by
  simp only [avg, smooth, pull, mul_add, add_mul, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, w.sum_one, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mix_support (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (w : Weights M) {z : Fin M → ℝ} (hz : ∀ i, 0 ≤ z i) :
    let F := fun v => Power.normalized (smooth hM hη v) z
    let g := pull η (Power.gain (smooth hM hη w) z)
    (∀ i, g i ∈ Set.Icc (0 : ℝ) (M/η)) ∧
      avg w g = F w ∧ (∀ v, F v ≤ avg v g) ∧
      Power.normalized w z - η ≤ F w ∧ F w ≤ 1 := by
  let u := smooth hM hη w
  let r := Power.gain u z
  have hn : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0,hM⟩, Finset.mem_univ _⟩
  obtain ⟨hr,he,hl⟩ := Power.gain_support hn u hz
  have hb := (Power.normalize u hz hn).1.2
  have h0 := hη.1
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hp : 0 ≤ (η/M : ℝ) := by positivity
  have h1 := sub_nonneg.mpr hη.2
  have hbound (i : Fin M) : r i ≤ M / η := by
    have ha : (η / M) * r i ≤ 1 :=
      calc
        _ ≤ u.val i * r i := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg h1 (w.nonnegative i))) (hr i)
        _ ≤ avg u r := Finset.single_le_sum (f := fun j => u.val j * r j)
          (fun j _ => mul_nonneg (u.nonnegative j) (hr j)) (Finset.mem_univ i)
        _ ≤ 1 := he.le.trans hb
    rw [div_mul_eq_mul_div,div_le_iff₀ hm,one_mul,mul_comm] at ha
    exact (le_div_iff₀ h0).mpr ha
  have hsum : (η/M) * ∑ j, r j ≤ η * (M/η) := by
    have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbound j)) hp
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,div_mul_cancel₀ _ hm.ne'] at h
    exact h
  refine ⟨fun i => ⟨add_nonneg (mul_nonneg h1 (hr i))
    (mul_nonneg hp (Finset.sum_nonneg fun j _ => hr j)), ?_⟩,
    (avg_pull hM hη w r).trans he, fun v => (hl _).trans_eq (avg_pull hM hη v r).symm,
    ?_, hb⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left (hbound i) h1) hsum).trans (by linarith)
  · have hle : (1-η) * avg w r ≤ avg u r := by
      rw [avg, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp) (hr i)
    have hs := (mul_le_mul_of_nonneg_left (hl w) h1).trans (hle.trans_eq he)
    have hu := mul_le_mul_of_nonneg_left (Power.normalize w hz hn).1.2 h0.le
    change Power.normalized w z - η ≤ Power.normalized u z
    linarith

end
end MinimaxTesting.MW
