import Statement
import Statement.ConvolutionProposal

/-! Joint replay target for T14. -/
set_option autoImplicit false
namespace MinimaxTesting.Convolution
open Prefix (Pairs Proposal)
noncomputable section

theorem convolution :
    (∀ d n, Fintype.card (Bin d) = (d+1)^2 ∧
      (box d n).card = (n*d+1)^2 ∧
      (Finset.range (n+1) ×ˢ box d n).card = (n+1)*(n*d+1)^2) ∧
    (∀ {d : ℕ} (p : Bin d → ℝ) (n : ℕ) (s : State),
      s ∉ box d n → table p n s = 0) ∧
    (∀ {d : ℕ} {p : Bin d → ℝ}, (∀ k, 0 ≤ p k) → ∀ n s,
      0 ≤ table p n s ∧
      (∀ k, 0 ≤ transition p n s k) ∧
      (0 < table p (n+1) s → ∑ k, transition p n s k = 1) ∧
      (∀ k, 0 < transition p n s k → 0 < p k ∧ 0 < table p n (prev k s) ∧
        shift k (prev k s) = s)) ∧
    (∀ {C d : ℕ} (w : Weights C) (c : Fin C → Option (Bin d)) (k : Bin d),
      0 ≤ grouped w c k ∧
      (∀ i, 0 ≤ within w c k i) ∧
      (0 < grouped w c k → ∑ i, within w c k i = 1) ∧
      (∀ i, 0 < within w c k i → c i = some k)) ∧
    (∀ {d : ℕ} {β t : ℝ} {p : Bin d → ℝ}, (∀ k, 0 ≤ p k) → 0 ≤ β → 0 ≤ t → ∀ n,
      0 ≤ total p β t n ∧ (∀ s, 0 ≤ choose p β t n s) ∧
      (0 < total p β t n → ∑ s ∈ box d n, choose p β t n s = 1) ∧
      (∀ s, 0 < choose p β t n s → 0 < table p n s)) ∧
    (∀ {C d : ℕ} (w : Weights C) (c : Fin C → Option (Bin d))
        (n : ℕ) (s : State) (f : (Fin n → Fin C) → ℝ),
      table (grouped w c) n s * backward w c n s f =
        Prefix.pathMean w n (fun x => if finish c n x = some s then f x else 0)) ∧
    (∀ {C d : ℕ} {β t : ℝ} {u v : Fin C → ℝ} {c : Fin C → Option (Bin d)}
        (w : Weights C), 0 ≤ β → 0 ≤ t → Represents β t u v c → ∀ n f,
      let A := total (grouped w c) β t n
      let F := Prefix.pathMean w n (fun x => min (∏ j, u (x j)) (∏ j, v (x j)) * f x)
      A = Prefix.pathMean w n (fun x => min (∏ j, u (x j)) (∏ j, v (x j))) ∧
      sample w c β t n f = F / A ∧ A * sample w c β t n f = F) ∧
    (∀ {C d : ℕ} (w : Weights C) {δ : ℝ} (hd : 0 ≤ δ) {a : ℕ → ℝ}
        (ha : Prefix.close w δ a) (c : Fin C → Option (Bin d)) (k : Bin d)
        {l r : ℕ}, l ≤ r → r ≤ C → (∀ i, c i = some k ↔ l ≤ i.val ∧ i.val < r) →
      let v := Prefix.law w hd ha
      let e := Prefix.endpoint C δ a
      grouped v c k = e r - e l ∧
        ∀ j, l ≤ j → j ≤ r → (∑ i, if i.val < j then within v c k i else 0) =
          (e j - e l) / (e r - e l)) ∧
    (∀ {M d : ℕ} {β : ℝ}, β ∈ Set.Icc (0:ℝ) 1 → ∀ (e : Prefix.Code M d) (i j : Fin M),
      Represents β M (fun x => Prefix.decode β e x i) (fun x => Prefix.decode β e x j)
        (pair e i j)) ∧
    (∀ {m : ℕ} (d : ℕ) (i : Fin (m+2)) (j : Fin (m+1)),
      Ordered (order d i j) i (i.succAbove j)) ∧
    (∀ {M : ℕ} (d : ℕ) (i j : Fin M), i ≠ j → ∃ e : Prefix.Code M d, Ordered e i j) ∧
    (∀ {M n d : ℕ} {β : ℝ} (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d),
      β ∈ Set.Icc (0:ℝ) 1 → Decodes P e β →
      (∀ f, (∑ p, pairWeight P e β p * pairSample P e β p f) = P.evaluate f) ∧
      (∑ p, pairWeight P e β p) = P.mass ∧
      (∀ p, 0 ≤ pairWeight P e β p) ∧
      (0 < P.mass → ∑ p, pairWeight P e β p / P.mass = 1) ∧
      ∀ f, (∑ p, (pairWeight P e β p / P.mass) * pairSample P e β p f) =
        P.evaluate f / P.mass) := by
  exact ⟨sizes, outside,
    fun hp n s => ⟨table_nonneg hp n s, transition_law hp n s⟩,
    fun w c k => ⟨grouped_nonneg w c k, within_law w c k⟩,
    choose_law, backward_mass,
    fun w hβ ht hc n f => ⟨total_eq w ht hc n, sample_eq w ht hc n f, restore w hβ ht hc n f⟩,
    interval_queries, represents, ordered, exists_ordered,
    fun P e hβ hz => ⟨pooled P e hβ hz, pooled_mass P e hβ hz, pooled_law P e hβ hz⟩⟩

end
end MinimaxTesting.Convolution
