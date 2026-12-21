import Statement
import Statement.CountsPrefix
import Statement.CountsRows

/-! Replay target for all integer weights of the finite tilted proposal. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
open MinimaxTesting.Convolution
open Prefix (Pairs Proposal)
noncomputable section
universe u

def Guarantees : Prop :=
    (∀ {D : ℕ} {x : ℝ}, Scaled D x → ∀ {B : ℕ}, x ≤ (B : ℝ) →
      ∃ k : ℕ, (k : ℝ) = D * x ∧ k ≤ D*B) ∧
    (∀ {s C : ℕ} {a : ℕ → ℝ} (w : Weights C)
        (ha : Prefix.close w ((1/2:ℝ)^s) a), Dyadic s C a →
      let v := Prefix.law w (delta_nonneg s) ha
      let D := denom s C
      (∀ j ≤ C, (numerator s a j : ℝ) = D * Prefix.endpoint C ((1/2:ℝ)^s) a j ∧
        numerator s a j ≤ D) ∧
      (∀ i, Scaled D (v.val i)) ∧
      Random.IsPrefix (fun i => ⌊(D:ℝ)*v.val i⌋₊) (numerator s a) ∧
      ∀ {d : ℕ} (c : Fin C → Option (Bin d)) (k : Bin d) {l r : ℕ},
        l ≤ r → r ≤ C → (∀ i, c i = some k ↔ l ≤ i.val ∧ i.val < r) →
        let u := fun i => ⌊(D:ℝ)*part v c k i⌋₊
        let q := binPrefix s a l r
        Random.IsPrefix u q ∧ (q C:ℝ) = D * grouped v c k ∧
          (∀ i, (u i:ℝ) = D * part v c k i) ∧ q C ≤ D) ∧
    (∀ {C s l L : ℕ} {a : ℕ → ℝ} {u : Fin C → ℕ} (hr : l+L ≤ C),
      Random.IsPrefix u (binPrefix s a l (l+L)) →
      let q := fun j => numerator s a (l+j) - numerator s a l
      let index := fun i : Fin L => (⟨l+i.val, by omega⟩ : Fin C)
      Random.IsPrefix (fun i => u (index i)) q ∧ q L = binPrefix s a l (l+L) C) ∧
    (∀ {J a b : ℕ}, 0 < J → a ≤ b →
      ((J^a * (J+1)^(b-a) : ℕ) : ℝ) = ((J+1 : ℕ) : ℝ)^b * Power.ratio J ^ a) ∧
    (∀ {C d D J : ℕ} {w : Weights C}, (∀ i, Scaled D (w.val i)) → 0 < J →
        ∀ (c : Fin C → Option (Bin d)) (M n : ℕ),
      let g := grouped w c
      let W := terminalDenom D J n d
      let β := Power.ratio J
      (∀ k i, Scaled D (part w c k i)) ∧
      (∀ k, Scaled D (g k) ∧ g k ≤ 1) ∧
      (∀ t k, Scaled (D^(n+1)) (g k * source (table g n) k t)) ∧
      (∀ t, Scaled (D^n) (table g n t) ∧ table g n t ≤ 1) ∧
      (∑ t ∈ box d n, table g n t) ≤ 1 ∧
      (∀ t, Scaled W (terminal g β M n t)) ∧
      Scaled W (total g β M n) ∧ total g β M n ≤ (M:ℝ)^n) ∧
    (∀ {n M d D J : ℕ} (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d),
      (∀ p : Pairs M, p.1 ≠ p.2 → ∀ i, Scaled D ((P.bin p).val i)) →
      0 < J → Decodes P e (Power.ratio J) →
      let W := terminalDenom D J n d
      let β := Power.ratio J
      (∀ p, Scaled (2*W) (pairWeight P e β p) ∧ pairWeight P e β p ≤ (M:ℝ)^n) ∧
      Scaled (2*W) P.mass ∧ P.mass ≤ (M:ℝ)^(n+2)) ∧
    (∀ s J d {M n : ℕ}, 0 < M → 0 < n →
      let D := denom s ((d+2)^M)
      let W := terminalDenom D J n d
      let B := 2^bitBound s J M n d
      D ≤ B ∧ (∀ m ≤ n, D^m ≤ B) ∧ W*M^n ≤ B ∧ 2*W*M^(n+2) ≤ B) ∧
    (∀ {n M d J s : ℕ} {X : Type u} [MeasurableSpace X] (E : Experiment X n M) (hJ : 0 < J)
      (e : Pairs M → Prefix.Code M d) {a : Pairs M → ℕ → ℝ}
      (ha : ∀ p, Prefix.close (Prefix.bins E (Power.ratio J) (e p)) ((1/2:ℝ)^s) (a p)),
      (∀ p : Pairs M, p.1 ≠ p.2 → Dyadic s ((d+2)^M) (a p)) →
      Rows (Prefix.approx E (Power.grid_budget hJ n 0).1 e (delta_nonneg s) ha) e s J)

theorem guarantees : Guarantees.{u} := by
  refine ⟨Scaled.bound, ?_, shorten, fun hJ ha => power_eq hJ ha, ?_, ?_, bits, rows⟩
  · intro s C a w ha h
    exact ⟨fun _ hj => numerator_eq h hj,law_scaled w ha h,numerator_prefix w ha h,
      fun c k => interval w ha h c k⟩
  · intro C d D J w hw hJ c M n
    have hg := grouped_scaled hw c
    exact ⟨part_scaled hw c,fun k => ⟨hg k,grouped_le_one w c k⟩,
      step_scaled hg n,fun t => ⟨table_scaled hg n t,table_le_one w c n t⟩,
      sum_table_le_one w c n,terminal_scaled hg hJ M n,total_scaled hg hJ M n,
      total_le w c (Power.grid_budget hJ n 0).1 M n⟩
  · intro n M d D J P e hp hJ hz
    have hβ := (Power.grid_budget hJ n 0).1
    exact ⟨fun p => ⟨pair_scaled P e hp hJ p,pair_le P e hβ p⟩,mass_scaled P e hp hJ hz,
      mass_le P e hβ hz⟩

end
end MinimaxTesting.Counts
