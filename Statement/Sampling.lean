import Statement
import Statement.ConvolutionResult
import Statement.PairSampler

/-! Joint target for the prefix oracle, the finite law, and the probability
of a terminal failure under the optimized sampler. -/
set_option autoImplicit false
open MeasureTheory
namespace MinimaxTesting
open Prefix MinimaxTesting.Convolution
noncomputable section
universe u

theorem sampling :
    (∀ {C : ℕ} (w : Weights C) {δ : ℝ} (hd : 0 ≤ δ)
      {a : ℕ → ℝ} (ha : close w δ a),
      (∑ i, |(law w hd ha).val i - w.val i|) ≤ 6 * C * δ ∧
      ∀ {B : ℝ}, 0 ≤ B → ∀ (n : ℕ) (f : (Fin n → Fin C) → ℝ),
      (∀ x, |f x| ≤ B) →
      |pathMean (law w hd ha) n f - pathMean w n f| ≤ n * (6 * C * δ * B)) ∧
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M) (β : ℝ) (d : ℕ),
    Nonempty (Code M d) ∧ ∀ e : Code M d,
    Measurable (encode E β e) ∧
    (∀ z i, decode β e (encode E β e z) i =
      Power.grid β d M (E.letterDensity E.meanLaw i z)) ∧
    (∀ k, cdf (bins E β e) k = (E.meanLaw : Measure X).real {z | (encode E β e z).val < k}) ∧
    (∀ f : (Fin M → ℝ) → ℝ,
      pathMean (bins E β e) n (fun x => f (fun i => ∏ j, decode β e (x j) i)) =
        ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))) ∧
    (β ∈ Set.Icc (0:ℝ) 1 →
      (∀ x i, decode β e x i ∈ Set.Icc (0:ℝ) M) ∧
      (∀ (x : Fin n → Fin ((d+2)^M)) i,
        (∏ j, decode β e (x j) i) ∈ Set.Icc (0:ℝ) ((M:ℝ)^n)) ∧
      ∀ {δ : ℝ} (hd : 0 ≤ δ) {a : ℕ → ℝ} (ha : close (bins E β e) δ a)
        {B : ℝ}, 0 ≤ B → ∀ f : (Fin M → ℝ) → ℝ,
        (∀ v : Fin M → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) ((M:ℝ)^n)) → |f v| ≤ B) →
        |pathMean (law (bins E β e) hd ha) n (fun x => f (fun i => ∏ j, decode β e (x j) i)) -
          ∫ x, f (E.rounded β d x) ∂Measure.pi (fun _ : Fin n => (E.meanLaw : Measure X))| ≤
          n * (6 * ((d+2)^M : ℕ) * δ * B))) ∧
    (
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
        P.evaluate f / P.mass)) ∧
    (∀ {n M : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M),
      E.totalOverlap E.meanLaw = 0 → E.minimaxRisk = 0 ∧ good E 0 0 0) ∧
    (∀ {n M d : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M) {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (e : Pairs M → Code M d) {δ : ℝ} (hd : 0 ≤ δ) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, close (bins E β (e p)) δ (a p))
    {η : ℝ} (hη : η ∈ Set.Ioc (0:ℝ) 1) (_hs : 440 * (M:ℝ)^3 * η ≤ 1)
    (_hA : 0 < E.totalOverlap E.meanLaw) (_hb : 1-η ≤ β^n)
    (_hr : prefixRadius n M d δ ≤ η * E.totalOverlap E.meanLaw)
    (_ht : (M:ℝ)^2 * (β^d * (M:ℝ)^n) ≤ η * E.totalOverlap E.meanLaw)
    (hM : 0 < M) (G : Weights M → (Fin M → ℝ) → Fin M → ℝ)
    (hg : ∀ w z i, 0 ≤ G w z i)
    (_hu : ∀ w z, (∀ i, 0 ≤ z i) → ∀ i, G w z i ≤ M/η)
    (_he : ∀ w z, (∀ i, 0 ≤ z i) → ∀ i,
      |G w z i - MW.pull η (Power.gain (MW.smooth hM hη w) z) i| ≤ η)
    (N : ℕ) (_hN : 0 < N) (_hsteps : Real.log M ≤ (η^2 / M) * η * N),
    let P := approx E hβ e hd ha
    let next := fun w z => MW.step w (G w z) (hg w z) (η^2/M) (by have := hη.1; positivity)
    let cost := fun w z => MW.avg w (G w z)
    0 < P.mass ∧ (∑ p, pairWeight P e β p) = P.mass ∧
      run (drawPair P e β) next cost (fun y => ¬good E P.mass η (y/N)) N (MW.start hM) 0 ≤
        2 / (N * η^2)) := by
  exact ⟨fun {_} w {_} hd {_} ha => ⟨law_error w hd ha, prefix_error w hd ha⟩,
    pushforward, convolution, zero_mass, sampler⟩

end
end MinimaxTesting
