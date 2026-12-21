import Statement
import Statement.RandomRational
import Statement.RandomTree

/-! Combined replay target for T18. -/
set_option autoImplicit false
namespace MinimaxTesting.Random
open Finset

def Guarantees : Prop :=
    (∀ {C : ℕ} (a : Fin C → ℚ≥0),
      0 < ∏ i, (a i).den ∧ ∀ i, (a i).den ∣ ∏ j, (a j).den) ∧
    (∀ {C : ℕ} (a : Fin C → ℚ≥0), 0 < ∑ i, (a i : ℝ) → ∀ {D : ℕ}, 0 < D →
      (∀ i, (a i).den ∣ D) →
      let w := integerWeights a D
      let p := accumulated w
      IsPrefix w p ∧ 0 < p C ∧ ∀ i, (w i : ℝ) / p C = (a i : ℝ) / ∑ j, (a j : ℝ)) ∧
    (∀ {C : ℕ} {w : Fin C → ℕ} {p : ℕ → ℕ}, IsPrefix w p →
      p C = ∑ i, w i ∧
      (∀ t, t < p C →
        let s := lookup p C t
        s.2.length ≤ Nat.clog 2 C ∧ (∀ j ∈ s.2, 0 < j ∧ j < C) ∧
        ∃ i : Fin C, s.1 = i.val ∧ 0 < w i ∧ p i.val ≤ t ∧ t < p (i.val+1)) ∧
      ∀ f : ℕ → ℕ, (∑ t ∈ range (p C), f (lookup p C t).1) = ∑ i, w i * f i.val) ∧
    (∀ {T : ℕ}, 0 < T → T ≤ 2^(Nat.clog 2 T) ∧ 2^(Nat.clog 2 T) < 2*T) ∧
    (∀ b R, Fintype.card (Tape b R) = 2^(R*b)) ∧
    (∀ {T b : ℕ}, T ≤ 2^b → 2^b ≤ 2*T → ∀ R : ℕ,
      (∀ x : Tape b R,
        let s := draw T b R x
        s.2 ≤ R ∧ s.2 * b ≤ R*b ∧ (s.1 = none → s.2 = R) ∧
        ∀ t, s.1 = some t → t < T) ∧
      (∀ f : Option ℕ → ℕ, (∑ x : Tape b R, f (draw T b R x).1) =
        (2^b-T)^R * f none + copies T b R * ∑ t ∈ range T, f (some t)) ∧
      (0 < R → 0 < copies T b R) ∧
      2^(R*b) = (2^b-T)^R + copies T b R * T ∧ 2^R * (2^b-T)^R ≤ 2^(R*b)) ∧
    (∀ {C b : ℕ} {w : Fin C → ℕ} {p : ℕ → ℕ} (h : IsPrefix w p) (hT : 0 < p C),
      p C ≤ 2^b → 2^b ≤ 2*p C → ∀ R : ℕ,
      (∀ x : Tape b R,
        let s := sample C p b R x
        s.blocks ≤ R ∧ s.blocks*b ≤ R*b ∧ s.probes.length ≤ Nat.clog 2 C ∧
        s.blocks + s.probes.length ≤ R + Nat.clog 2 C ∧
        (∀ j ∈ s.probes, 0 < j ∧ j < C) ∧
        ((s.value = none ∧ s.blocks = R ∧ s.probes = []) ∨
          ∃ i : Fin C, s.value = some i.val ∧ 0 < w i)) ∧
      (∀ f : Option ℕ → ℕ, (∑ x : Tape b R, f (sample C p b R x).value) =
        (2^b-p C)^R * f none + copies (p C) b R * ∑ i, w i * f (some i.val)) ∧
      hits C p b R none = (2^b-p C)^R ∧
      (∀ i : Fin C, hits C p b R (some i.val) = copies (p C) b R * w i) ∧
      accepted C p b R = copies (p C) b R * p C ∧
      (0 < R → 0 < accepted C p b R ∧ ∀ i : Fin C,
        (hits C p b R (some i.val) : ℝ) / accepted C p b R = (w i : ℝ) / p C) ∧
      (hits C p b R none : ℝ) / Fintype.card (Tape b R) ≤ 1 / 2^R ∧
      Submass (1 / 2^R) (idealLaw h hT) (subLaw C p b R)) ∧
    (∀ {δ : ℝ} {H : ℕ}, 0 ≤ δ → ∀ t : Tree δ H,
      0 ≤ t.capped ∧ t.capped ≤ t.ideal ∧ t.ideal ≤ 1 ∧ t.ideal - t.capped ≤ H * δ)

theorem guarantees : Guarantees := by
  exact ⟨common_scale, rational,
    fun h => ⟨h.total, fun _ ht => lookup_spec h ht, lookup_sum h⟩,
    width, tape_size,
    fun hb hb' R => ⟨draw_spec _ _ R, draw_sum hb R, copies_pos _ _,
      draw_partition hb R, rejection_bound hb' R⟩,
    fun h hT hb hb' R => ⟨sample_spec h _ R, sample_sum h hb R, hits_none h hb R,
      hits_some h hb R, accepted_eq h hb R, conditional h hT hb, failure h hb hb' R,
      subLaw_spec h hT hb hb' R⟩,
    tree_bound⟩

end MinimaxTesting.Random
