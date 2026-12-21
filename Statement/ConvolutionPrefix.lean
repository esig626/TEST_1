import Statement
import Statement.Convolution

/-! Contiguous pair bins from corrected cumulative queries. -/
set_option autoImplicit false
namespace MinimaxTesting.Convolution
noncomputable section

variable {C d : ℕ}

/-- The corrected endpoint is the cumulative mass of the corrected law. -/
theorem corrected_cdf (w : Weights C) {δ : ℝ} (hd : 0 ≤ δ) {a : ℕ → ℝ}
    (ha : Prefix.close w δ a) (j : ℕ) (hj : j ≤ C) :
    Prefix.cdf (Prefix.law w hd ha) j = Prefix.endpoint C δ a j := by
  induction j with
  | zero => simp [Prefix.cdf, Prefix.endpoint, ha.1]
  | succ j ih =>
    have he := Prefix.increment (Prefix.law w hd ha) ⟨j,hj⟩
    change Prefix.cdf (Prefix.law w hd ha) (j+1) - Prefix.cdf (Prefix.law w hd ha) j =
      Prefix.endpoint C δ a (j+1) - Prefix.endpoint C δ a j at he
    rw [ih (by omega)] at he
    linarith only [he]

theorem interval_mass (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d)
    {l r : ℕ} (hl : l ≤ r) (hc : ∀ i, c i = some k ↔ l ≤ i.val ∧ i.val < r) :
    grouped w c k = Prefix.cdf w r - Prefix.cdf w l := by
  rw [grouped, Prefix.cdf, Prefix.cdf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [part, hc]
  by_cases h : i.val < l
  · simp [h, h.not_ge, h.trans_le hl]
  · simp [h, le_of_not_gt h]

theorem interval_cdf (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d)
    {l r j : ℕ} (hl : l ≤ j) (hr : j ≤ r)
    (hc : ∀ i, c i = some k ↔ l ≤ i.val ∧ i.val < r) :
    (∑ i, if i.val < j then within w c k i else 0) =
      (Prefix.cdf w j - Prefix.cdf w l) / grouped w c k := by
  rw [Prefix.cdf, Prefix.cdf, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [within, part, hc]
  by_cases h : i.val < j
  · by_cases g : i.val < l
    · simp [h, g, g.not_ge]
    · simp [h, g, le_of_not_gt g, h.trans_le hr]
  · simp [h, show ¬ i.val < l by omega]

/-- For an interval bin, two corrected endpoints give its marginal and each
intermediate endpoint gives the conditional CDF. The identity at zero mass
uses zero division, and the sampling law is invoked only at positive mass. -/
theorem interval_queries (w : Weights C) {δ : ℝ} (hd : 0 ≤ δ) {a : ℕ → ℝ}
    (ha : Prefix.close w δ a) (c : Fin C → Option (Bin d)) (k : Bin d)
    {l r : ℕ} (hl : l ≤ r) (hr : r ≤ C)
    (hc : ∀ i, c i = some k ↔ l ≤ i.val ∧ i.val < r) :
    let v := Prefix.law w hd ha
    let e := Prefix.endpoint C δ a
    grouped v c k = e r - e l ∧
      ∀ j, l ≤ j → j ≤ r → (∑ i, if i.val < j then within v c k i else 0) =
        (e j - e l) / (e r - e l) := by
  dsimp only
  have he := interval_mass (Prefix.law w hd ha) c k hl hc
  rw [corrected_cdf w hd ha _ hr, corrected_cdf w hd ha _ (hl.trans hr)] at he
  refine ⟨he, fun j h1 h2 => ?_⟩
  rw [interval_cdf _ c k h1 h2 hc, he, corrected_cdf w hd ha _ (h2.trans hr),
    corrected_cdf w hd ha _ (hl.trans hr)]

end
end MinimaxTesting.Convolution
