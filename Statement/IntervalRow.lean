import Statement
import Statement.Interval
import Statement.TapesRow
import Statement.CountsPrefix
import Statement.Retention

/-! A direct letter sampler on the natural code indices, including rejection.
The dense weights and clipped prefix specify the law but are absent from
the input of the query program. -/
set_option autoImplicit false
namespace MinimaxTesting.Interval
open MinimaxTesting.Convolution Tapes Counts

variable {C d s l r B R : ℕ}

/-- Use the cached total to choose the trial width. The last branch is
unreachable when the integer denominator fits the common bit bound. -/
def call (a : Cache) (l r : ℕ) (x : Random.Tape B R) : Query (Option ℕ × ℕ) :=
  if h : Nat.clog 2 a.total ≤ B then draw a l r (cut h x)
  else .done (none, 0)

noncomputable section

/-- Evaluate on the common padded tape, keeping the rejection flag. -/
def output (C : ℕ) (A : ℕ → ℕ) (a : Cache) (l r : ℕ) (x : Random.Tape B R) :=
  index C ((call a l r x).run A).1.1

/-- The quantitative tape specification for an already initialized cache.
The successful branch weights are unconditional, so no assumption on
the number of retries is needed. -/
def Implements (A : ℕ → ℕ) (l r D B : ℕ) (v : Weights C)
    (c : Fin C → Option (Bin d)) (k : Bin d) : Prop :=
  let a := saved A l r
  let u := fun i => ⌊(D:ℝ) * part v c k i⌋₊
  let q := clipped A l r
  let g := grouped v c k
  (prepare l r).run A = (a, [l,r]) ∧
    Random.IsPrefix u q ∧ (∀ i, (u i:ℝ) = D * part v c k i) ∧
    q C = a.total ∧ (a.total:ℝ) = D * g ∧ a.total ≤ D ∧
    Nat.clog 2 a.total ≤ B ∧
    (0 < g → ∃ row : Row B C,
      row.w = u ∧ row.p = q ∧ row.b = Nat.clog 2 a.total ∧
      (∀ R (x : Random.Tape B R),
        let s := (call a l r x).run A
        s.1 = ((row.call x).value, (row.call x).blocks) ∧
        s.1.2 * row.b ≤ B * R ∧ s.2.length ≤ Nat.clog 2 (r-l) ∧
        (∀ j ∈ s.2, l < j ∧ j < r) ∧ (s.1.1 = none → s.2 = [])) ∧
      (∀ R i, Random.subLaw C row.p row.b R i =
        Cap.retain R D g * within v c k i) ∧
      ∀ R (f : Fin C → ℝ),
        mean (fun x : Random.Tape B R => reward f (output C A a l r x)) =
          Cap.retain R D g * ∑ i, within v c k i * f i)

/-- Extract a numerical answer from the dyadic input of T20.
For a supplied numerator the extraction is the identity. -/
def digits (s : ℕ) (z : ℕ → ℝ) (j : ℕ) := ⌊(2:ℝ)^s * z j⌋₊

theorem digits_eq {z : ℕ → ℝ} {j m : ℕ} (h : z j = (m:ℝ) / 2^s) :
    digits s z j = m := by
  rw [digits, h, mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]

theorem implements (w : Weights C) {z : ℕ → ℝ}
    (hz : Prefix.close w ((1/2:ℝ)^s) z) (hd : Dyadic s C z)
    (c : Fin C → Option (Bin d)) (k : Bin d)
    (hl : l ≤ r) (hr : r ≤ C) (hc : ∀ i, c i = some k ↔ l ≤ i.val ∧ i.val < r)
    (hb : denom s C ≤ 2^B) :
    Implements (digits s z) l r (denom s C) B (Prefix.law w (delta_nonneg s) hz) c k := by
  let v := Prefix.law w (delta_nonneg s) hz
  let A := digits s z
  let D := denom s C
  let a := saved A l r
  let u := fun i => ⌊(D:ℝ) * part v c k i⌋₊
  let q := clipped A l r
  let g := grouped v c k
  have hs : Random.IsPrefix u q ∧ (q C:ℝ) = D * g ∧
      (∀ i, (u i:ℝ) = D * part v c k i) ∧ q C ≤ D :=
    Counts.interval w hz hd c k hl hr hc
  obtain ⟨hp,ht,hu,hD⟩ := hs
  have he : q C = a.total := clipped_total A l hr
  have hw : Nat.clog 2 a.total ≤ B := Nat.clog_le_of_le_pow
    (he.symm.trans_le (hD.trans hb))
  refine ⟨prepare_spec A l r, hp, hu, he, ?_, he.symm.trans_le hD, hw, ?_⟩
  · exact (congrArg Nat.cast he.symm).trans ht
  intro hg
  have hpos : 0 < q C := by
    have hD' : (0:ℝ) < D := by exact_mod_cast denom_pos s C
    rw [← Nat.cast_pos (α := ℝ), ht]
    exact mul_pos hD' hg
  let row : Row B C := ⟨u,q,Nat.clog 2 a.total,hp,hpos,hw⟩
  have heq (R : ℕ) (x : Random.Tape B R) :
      let t := (call a l r x).run A
      t.1 = ((row.call x).value, (row.call x).blocks) ∧
      t.1.2 * row.b ≤ B * R ∧ t.2.length ≤ Nat.clog 2 (r-l) ∧
      (∀ j ∈ t.2, l < j ∧ j < r) ∧ (t.1.1 = none → t.2 = []) := by
    obtain ⟨he',hl',hi,hf⟩ := draw_spec hl hr hp (cut hw x)
    dsimp only
    rw [call,dite_eq_left hw,he']
    exact ⟨rfl,(call_spec row x).1,hl',hi,hf⟩
  have hm (R : ℕ) (i : Fin C) :
      Random.subLaw C row.p row.b R i = Cap.retain R D g * within v c k i := by
    change Random.subLaw C q (Nat.clog 2 a.total) R i = _
    rw [← he]
    exact (Cap.retain_weight hp hpos R D (part v c k) g ht hu i).symm
  refine ⟨row,rfl,rfl,rfl,heq,hm,?_⟩
  intro R f
  have ho (x : Random.Tape B R) : output C A a l r x = index C (row.call x).value :=
    congrArg (fun p : Option ℕ × ℕ => index C p.1) (heq R x).1
  change mean (fun x : Random.Tape B R => reward f (output C A a l r x)) =
    Cap.retain R D g * ∑ i, within v c k i * f i
  simp_rw [ho]
  rw [row_mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hm,mul_assoc]

end
end MinimaxTesting.Interval
