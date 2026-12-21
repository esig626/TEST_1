import Statement
import Statement.CapRows

/-! The decoded vector for the optimizer has bounded integer coordinates
over one common denominator, including words with a discarded symbol. -/
set_option autoImplicit false
namespace MinimaxTesting.Cap
open Prefix Counts
noncomputable section

theorem scaled_prod {D : ℕ} {α : Type} (s : Finset α) (x : α → ℝ)
    (h : ∀ a, Scaled D (x a)) :
    Scaled (D^s.card) (∏ a ∈ s, x a) := by
  choose y hy using h
  refine ⟨∏ i ∈ s, y i, ?_⟩
  simp only [Nat.cast_prod, hy, Finset.prod_mul_distrib, Finset.prod_const, Nat.cast_pow]

theorem word_data {M n d J : ℕ} (hj : 0 < J) (e : Code M d)
    (x : Fin n → Fin ((d+2)^M)) :
    ∃ a : Fin M → ℕ, ∀ i,
      (a i : ℝ) = (((J+1)^(n*d) : ℕ) : ℝ) * ∏ j, decode (Power.ratio J) e (x j) i ∧
      a i ≤ (J+1)^(n*d)*M^n := by
  let β := Power.ratio J
  have hs (i : Fin M) (j : Fin n) : Scaled ((J+1)^d) (decode β e (x j) i) := by
    unfold decode level
    split
    · exact Scaled.zero _
    · let a := (e (x j) i).val - 1
      have ha : a ≤ d := by unfold a; omega
      have hx : Scaled ((J+1)^d) (β^a) :=
        ⟨J^a * (J+1)^(d-a), by rw [Nat.cast_pow (J+1)]; exact power_eq hj ha⟩
      simpa only [one_mul] using (Scaled.nat M).mul hx
  have hp (i : Fin M) : Scaled ((J+1)^(n*d)) (∏ j, decode β e (x j) i) := by
    have ht := scaled_prod Finset.univ _ (hs i)
    rw [Finset.card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm d n] at ht
    exact ht
  unfold Scaled at hp
  choose a he using hp
  refine ⟨a, fun i => ⟨he i, ?_⟩⟩
  have hb := (vector_bounds (Power.grid_budget hj n 0).1 e x i).2
  exact_mod_cast (he i).trans_le (mul_le_mul_of_nonneg_left hb (by positivity))

end
end MinimaxTesting.Cap
