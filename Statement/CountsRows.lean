import Statement
import Statement.CountsBits

/-! All four kinds of categorical choice in the actual rounded proposal.
Every total has bounded binary rejection width. The identities also hold
for rows of total zero, which are never used for a successful draw. -/
set_option autoImplicit false
namespace MinimaxTesting.Counts
open MinimaxTesting.Convolution
open Prefix (Pairs Proposal)
noncomputable section
universe u

/-- Integer masses, total, width and normalized probabilities on the given index set. -/
def IntegerRow {α : Type} (S : Finset α) (D b : ℕ) (f : α → ℝ) (x : ℝ) (p : α → ℝ) : Prop :=
  ∃ w : α → ℕ, let T := ∑ i ∈ S, w i
    (∀ i, (w i : ℝ) = D * f i) ∧ (T : ℝ) = D * x ∧ T ≤ 2^b ∧ Nat.clog 2 T ≤ b ∧
      (0 < T ↔ 0 < x) ∧ ∀ i, (w i : ℝ) / T = p i

theorem integerRow {α : Type} (S : Finset α) {D b H : ℕ} {f p : α → ℝ} {x : ℝ}
    (hD : 0 < D) (hf : ∀ i, Scaled D (f i)) (ht : ∑ i ∈ S, f i = x)
    (hp : ∀ i, f i / x = p i) (hx : x ≤ (H : ℝ)) (hb : D * H ≤ 2^b) :
    IntegerRow S D b f x p := by
  obtain ⟨w,hw,hB,h0,he⟩ := row S hD hf (ht.le.trans hx)
  rw [ht] at h0 he
  refine ⟨w,hw,?_,hB.trans hb,Nat.clog_le_of_le_pow (hB.trans hb),h0,fun i => (he i).trans (hp i)⟩
  simp only [Nat.cast_sum,hw,← Finset.mul_sum,ht]

variable {n M d J s : ℕ}

def Rows (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d) (s J : ℕ) : Prop :=
  let D := denom s ((d+2)^M)
  let W := terminalDenom D J n d
  let b := bitBound s J M n d
  let β := Power.ratio J
  IntegerRow Finset.univ (2*W) b (pairWeight P e β) P.mass
    (fun p => pairWeight P e β p / P.mass) ∧
  ∀ p : Pairs M, p.1 ≠ p.2 →
    let w := P.bin p
    let c := pair (e p) p.1 p.2
    let g := grouped w c
    IntegerRow (box d n) W b (terminal g β M n) (total g β M n) (choose g β M n) ∧
    (∀ m < n, ∀ t, IntegerRow Finset.univ (D^(m+1)) b
      (fun k => g k * source (table g m) k t) (table g (m+1) t) (transition g m t)) ∧
    (∀ k, IntegerRow Finset.univ D b (part w c k) (g k) (within w c k))

theorem proposal_rows (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d)
    (hm : 0 < M) (hn : 0 < n) (hJ : 0 < J)
    (hP : ∀ p : Pairs M, p.1 ≠ p.2 → ∀ i, Scaled (denom s ((d+2)^M)) ((P.bin p).val i))
    (hz : Decodes P e (Power.ratio J)) : Rows P e s J := by
  obtain ⟨hD,hT,hW,hB⟩ := bits s J d hm hn
  have hd := denom_pos s ((d+2)^M)
  have hw := terminalDenom_pos hd J n d
  have hβ := (Power.grid_budget hJ n 0).1
  refine ⟨integerRow _ (Nat.mul_pos (by decide) hw) (pair_scaled P e hP hJ)
    (pooled_mass P e hβ hz) (fun _ => rfl) ?_ hB, fun p hp => ?_⟩
  · rw [Nat.cast_pow]
    exact mass_le P e hβ hz
  let c := pair (e p) p.1 p.2
  have hg := grouped_scaled (hP p hp) c
  refine ⟨integerRow _ hw (terminal_scaled hg hJ M n) rfl (fun _ => rfl) ?_ hW,
    fun m hmn t => ?_, fun k => ?_⟩
  · rw [Nat.cast_pow]
    exact total_le _ _ hβ M n
  · refine integerRow _ (pow_pos hd _) (step_scaled hg m t) (table.eq_2 _ _ _).symm
      (fun _ => rfl) (H := 1) ?_ ?_
    · rw [Nat.cast_one]
      exact table_le_one _ _ _ _
    · rw [mul_one]
      exact hT _ hmn
  · refine integerRow _ hd (part_scaled (hP p hp) c k) rfl (fun _ => rfl) (H := 1) ?_ ?_
    · rw [Nat.cast_one]
      exact grouped_le_one _ _ _
    · rw [mul_one]
      exact hD

theorem rows {X : Type u} [MeasurableSpace X] (E : Experiment X n M) (hJ : 0 < J)
    (e : Pairs M → Prefix.Code M d) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, Prefix.close (Prefix.bins E (Power.ratio J) (e p)) ((1/2:ℝ)^s) (a p))
    (hA : ∀ p : Pairs M, p.1 ≠ p.2 → Dyadic s ((d+2)^M) (a p)) :
    Rows (Prefix.approx E (Power.grid_budget hJ n 0).1 e (delta_nonneg s) ha) e s J :=
  proposal_rows _ _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two) E.n_pos hJ
    (fun p hp => law_scaled _ (ha p) (hA p hp)) (fun _ _ _ => rfl)

end
end MinimaxTesting.Counts
