import Statement.Theorem4.Target
import Statement.Theorem4.Frame
import Statement.Theorem4.Tails

/-! The two paired probability tables meet the hypotheses of the tail estimates. -/
set_option autoImplicit false

open MeasureTheory
open scoped Classical

namespace MinimaxTesting.Theorem4.Realize
open MinimaxTesting.Theorem4.Frame Atoms

variable {D m n : ℕ} {d a b β γ : ℝ} {V : Draw D d}
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable (W : Pair V m n a b β) (e : Site D m ↪ X)

private theorem base_r : mass (W.law e) (e bulk) = β := by
  rw [Pair.law, mass_table]
  rfl

private theorem base_q : mass (W.alt e) (e bulk) = a := by
  rw [Pair.alt, mass_table, W.base]

private theorem main_lower (hd : (D : ℝ) * (2 * d) ≤ 1/1000) (i : Bool) :
    0.999 / (10 * (n : ℝ)) ≤ mass (W.law e) (e (primary i)) := by
  rw [Pair.law, mass_table]
  change _ ≤ V.main i / (10 * (n : ℝ))
  apply div_le_div_of_nonneg_right _ (by positivity)
  cases i with
  | false =>
    change (0.999 : ℝ) ≤ V.R.core V.u
    linarith only [hd, (V.R.main V.u).1]
  | true =>
    change (0.999 : ℝ) ≤ V.L.core V.t
    linarith only [hd, (V.L.main V.t).1]

private theorem main_ratio (hn : 100 ≤ n) (hd : (D : ℝ) * (2 * d) ≤ 1/1000)
    (i : Bool) :
    mass (W.alt e) (e (primary i)) / mass (W.law e) (e (primary i)) =
      rate a b i (V.arg i) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := lt_of_lt_of_le (by positivity) (main_lower W e hd i)
  rw [Pair.law, mass_table] at hp
  rw [Pair.alt, Pair.law, mass_table, mass_table, W.pr]
  change V.main i / (10 * (n : ℝ)) * _ / (V.main i / (10 * (n : ℝ))) = _
  exact mul_div_cancel_left₀ _ hp.ne'

private theorem lower_sign (i : Bool) (t : Param) : -0.01 ≤ signed i t := by
  cases i
  · change -0.01 ≤ -t.val
    exact neg_le_neg t.property.2.le
  · change -0.01 ≤ t.val
    linarith only [t.property.1]

private theorem other_ratio (i : X) (hi : i ≠ e bulk) (hp : 0 < mass (W.law e) i) :
    ∃ r : ℝ, -0.01 ≤ r ∧ mass (W.alt e) i / mass (W.law e) i = a * b * Real.exp r := by
  by_cases he : i ∈ Set.range e
  · obtain ⟨s, rfl⟩ := he
    rw [Pair.law, mass_table] at hp
    rw [Pair.alt, Pair.law, mass_table, mass_table]
    rcases s with _ | ((_ | (j | _)) | ((_ | (j | _)) | _))
    · exact (hi rfl).elim
    · exact (lt_irrefl (0 : ℝ) hp).elim
    · refine ⟨signed j (V.arg j), lower_sign _ _, ?_⟩
      change W.q (primary j) / V.raw n β (primary j) = rate a b j (V.arg j)
      rw [W.pr]
      exact mul_div_cancel_left₀ _ hp.ne'
    · exact (lt_irrefl (0 : ℝ) hp).elim
    · exact (lt_irrefl (0 : ℝ) hp).elim
    · refine ⟨signed j.1 (V.loc j), lower_sign _ _, ?_⟩
      change W.q (reserve j) / V.raw n β (reserve j) = rate a b j.1 (V.loc j)
      rw [W.rs]
      exact mul_div_cancel_left₀ _ hp.ne'
    · exact (lt_irrefl (0 : ℝ) hp).elim
    · exact (lt_irrefl (0 : ℝ) hp).elim
  · rw [Pair.law, mass_table_outside _ _ _ _ _ he] at hp
    exact (lt_irrefl _ hp).elim

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem nonbulk (i : Bool) : e (primary i) ≠ e bulk :=
  fun h => Sum.inr_ne_inl (e.injective h)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem separate : e (primary true) ≠ e (primary false) := by
  intro h
  have he := e.injective h
  simp [primary] at he

variable [Countable X]

/-- Equal principal parameters force the mixed pairs to be counted. -/
theorem high (hn : 100 ≤ n) (ha : 0 < a)
    (he : a ^ n = Real.exp (-(n * γ - Real.log n)))
    (hβ : β = 1 - 1 / (5 * n : ℝ)) (hb : 0 < b) (hb2 : b ^ 2 = β ^ (n - 2))
    (hd : (D : ℝ) * (2 * d) ≤ 1/1000) (_hd₀ : 0 < d) (ht : V.t = V.u) :
    0.992 ≤ original n γ (W.law e) (W.alt e) := by
  refine Tails.high hn ha he hβ hb hb2 _ _ (nonbulk e true) (nonbulk e false)
    (separate e) (base_r W e) (base_q W e) (main_lower W e hd true) (main_lower W e hd false)
    V.t.property.1 (main_ratio W e hn hd true) ?_ (other_ratio W e)
  rw [ht]
  exact main_ratio W e hn hd false

/-- Ordered principal parameters put the mixed pairs outside the event. -/
theorem low (hn : 100 ≤ n) (ha : 0 < a)
    (he : a ^ n = Real.exp (-(n * γ - Real.log n)))
    (hβ : β = 1 - 1 / (5 * n : ℝ)) (hb : 0 < b) (hb2 : b ^ 2 = β ^ (n - 2))
    (hd : (D : ℝ) * (2 * d) ≤ 1/1000) (_hd₀ : 0 < d) (ht : V.t < V.u) :
    original n γ (W.law e) (W.alt e) ≤ 0.989 := by
  exact Tails.low hn ha he hβ hb hb2 _ _ (nonbulk e true) (nonbulk e false)
    (separate e) (base_r W e) (base_q W e) (main_lower W e hd true) (main_lower W e hd false)
    V.t.property.1 (show V.t.val < V.u.val from ht)
    (main_ratio W e hn hd true) (main_ratio W e hn hd false)

end MinimaxTesting.Theorem4.Realize
