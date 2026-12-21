import Statement
import Statement.OnlineTail

/-! A sequential proposal optimizer with an explicit finite failure bound. -/
set_option autoImplicit false
namespace MinimaxTesting.MW
noncomputable section
variable {M D : ℕ}

theorem online (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (π : Weights D) (z : Fin D → Fin M → ℝ) (hz : ∀ j i, 0 ≤ z j i)
    (G : Weights M → Fin D → Fin M → ℝ) (hg : ∀ w j i, 0 ≤ G w j i)
    (hb : ∀ w j i, G w j i ≤ M/η)
    (ha : ∀ w j i, |G w j i - pull η (Power.gain (smooth hM hη w) (z j)) i| ≤ η)
    (N : ℕ) (hN : 0 < N) (hsteps : Real.log M ≤ (η^2 / M) * η * N) :
    let p := sSup (Set.range (objective π z))
    let next := fun w j => step w (G w j) (hg w j) (η^2/M) (by have := hη.1; positivity)
    let cost := fun w j => avg w (G w j)
    failure π next cost (N*(p - 6*η)) (N*(p + 2*η)) N (start hM) 0 ≤
      2 / (N * η^2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have he := hη.1
  let α := η^2 / M
  have hα : 0 < α := by unfold α; positivity
  let F := objective π z
  let p := sSup (Set.range F)
  have hi : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0,hM⟩, Finset.mem_univ _⟩
  have hF : BddAbove (Set.range F) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨w,rfl⟩
    exact avg_le π fun j => (Power.normalize w (hz j) hi).1.2
  obtain ⟨_, ⟨v,rfl⟩, hv⟩ := exists_lt_of_lt_csSup
    (s := Set.range F) ⟨_,Set.mem_range_self (start hM)⟩ (sub_lt_self p he)
  let f (j : Fin D) := Power.normalized v (z j)
  let g (w : Weights M) (j : Fin D) := Power.normalized (smooth hM hη w) (z j)
  let next (w : Weights M) (j : Fin D) := step w (G w j) (hg w j) α hα
  let cost (w : Weights M) (j : Fin D) := avg w (G w j)
  let l := N*(p-6*η)
  let u := N*(p+2*η)
  have hs : α * (M/η) ≤ η := by
    unfold α
    exact le_of_eq (by field_simp)
  have h1 : l + N * η + 0 ≤ (0:ℝ) + pot v (start hM) α + N * (avg π f - 3*η) := by
    have hs' : Real.log M / α ≤ η * N := by
      rw [div_le_iff₀ hα]
      change Real.log M ≤ α * η * N at hsteps
      linarith
    rw [pot_start]
    change p - η < avg π f at hv
    unfold l
    linarith [mul_le_mul_of_nonneg_left hv.le hn.le]
  have hr := tail π next cost l u (N*η) (by positivity)
    (fun w => pot v w α) (fun w hw => pot_le v w hα hw)
    (fun w hw j i => step_pos w _ (hg w j) α hα i (hw i))
    f g (fun j => (Power.normalize v (hz j) hi).1)
    (fun w j => (Power.normalize _ (hz j) hi).1)
    η p (fun w => le_csSup hF (Set.mem_range_self (smooth hM hη w)))
    (fun w hw j => online_step hM hη w v hw (hz j) (G w j) (hg w j) (hb w j)
      (ha w j) hα hs)
    N (start hM) (fun _ => inv_pos.mpr hm) 0 0 0 h1 (by unfold u; linarith)
  rw [zero_pow (by decide : 2 ≠ 0), zero_add, zero_add] at hr
  change failure π next cost l u N (start hM) 0 ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  linarith

end
end MinimaxTesting.MW
