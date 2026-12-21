import Statement
import Statement.IntervalBack
import Statement.CountsBits
import Statement.ConvolutionPair

/-! Logarithmic letter lookup for ordered pairs, including a complete
backward walk from any positive state and any correct integer table. -/
set_option autoImplicit false
namespace MinimaxTesting.Interval
open MinimaxTesting.Convolution Counts Tapes
noncomputable section

variable {C d n s M : ℕ} {z : ℕ → ℝ} {A : ℕ → ℕ}

/-- The real probabilities depend only on answers at valid indices. -/
theorem encoded (w : Weights C) (hz : Prefix.close w ((1/2:ℝ)^s) z)
    (ha : ∀ j ≤ C, A j ≤ 2^s ∧ z j = (A j:ℝ) / 2^s) :
    ∃ y : ℕ → ℝ, ∃ hy : Prefix.close w ((1/2:ℝ)^s) y,
      Dyadic s C y ∧ digits s y = A ∧
      Prefix.law w (delta_nonneg s) hy = Prefix.law w (delta_nonneg s) hz := by
  let y := fun j => (A j:ℝ) / 2^s
  have he (j : ℕ) (hj : j ≤ C) : y j = z j := (ha j hj).2.symm
  have hy : Prefix.close w ((1/2:ℝ)^s) y :=
    ⟨(he 0 (Nat.zero_le _)).trans hz.1, (he C le_rfl).trans hz.2.1, fun j hj => by
      rw [he j hj]
      exact hz.2.2 j hj⟩
  refine ⟨y,hy,fun j hj => ⟨A j,(ha j hj).1,rfl⟩,funext fun j => digits_eq rfl,?_⟩
  have ext {v v' : Weights C} (h : v.val = v'.val) : v = v' := by
    cases v
    cases v'
    congr
  apply ext
  funext i
  change Prefix.mass C _ y i = Prefix.mass C _ z i
  rw [Prefix.mass, Prefix.mass, Prefix.endpoint, Prefix.endpoint,
    he (i.val + 1) i.isLt, he i.val i.isLt.le]
  rfl

theorem logarithmic (d M : ℕ) :
    Nat.clog 2 (width M d) ≤ Prefix.width (d+2)*(M-2) := by
  have h : d+2 ≤ 2^Prefix.width (d+2) := by exact_mod_cast (Prefix.width_bounds (d+2)).1
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact Nat.pow_le_pow_left h _

/-- The implementation and finite law are stated on absolute code indices.
A correct table exists. The sampler accepts any supplied realization of it. -/
def PairLaw (A : ℕ → ℕ) (s J n : ℕ) (e : Prefix.Code M d) (i j : Fin M)
    (v : Weights ((d+2)^M)) : Prop :=
  let C := (d+2)^M
  let L := width M d
  let l := left (d := d) M
  let c := pair e i j
  let g := grouped v c
  let D := denom s C
  let B := bitBound s J M n d
  let a := caches A l L
  Nat.clog 2 L ≤ Prefix.width (d+2)*(M-2) ∧
    (∑ k : Bin d, ((prepare (l k) (l k+L)).run A).2.length) = 2*(d+1)^2 ∧
    (∀ k, Implements A (l k) (l k+L) D B v c k) ∧
    (∃ T, Correct T D n g) ∧
    ∀ T, Correct T D n g → ∀ t, 0 < table g n t → ∀ R,
      (∀ x : Paths n B R,
        ((walk C a l L T n t x).run A).2.length ≤ n * Nat.clog 2 L) ∧
      ∀ f : (Fin n → Fin C) → ℝ,
        mean (fun x : Paths n B R => reward f ((walk C a l L T n t x).run A).1) =
          Cap.back R D v c n t f

theorem pair_law (w : Weights ((d+2)^M)) (hz : Prefix.close w ((1/2:ℝ)^s) z)
    (ha : ∀ j ≤ (d+2)^M, A j ≤ 2^s ∧ z j = (A j:ℝ) / 2^s)
    {e : Prefix.Code M d} {i j : Fin M} (ho : Ordered e i j) (J : ℕ) (hn : 0 < n) :
    PairLaw A s J n e i j (Prefix.law w (delta_nonneg s) hz) := by
  obtain ⟨y,hy,hd,rfl,hv⟩ := encoded w hz ha
  rw [← hv]
  let v := Prefix.law w (delta_nonneg s) hy
  let c := pair e i j
  let g := grouped v c
  let D := denom s ((d+2)^M)
  let B := bitBound s J M n d
  let L := width M d
  let l := left (d := d) M
  have hm : 0 < M := (Nat.zero_le i.val).trans_lt i.isLt
  obtain ⟨hD,hb,_⟩ := bits s J d hm hn
  have hr (k : Bin d) : Implements (digits s y) (l k) (l k+L) D B v c k :=
    implements w hy hd c k (Nat.le_add_right _ _) (ho k).1 (ho k).2 hD
  refine ⟨logarithmic d M,?_,hr,?_,fun T hT t ht R => ?_⟩
  · simp only [prepare_spec,List.length_cons,List.length_nil,Finset.sum_const,
      Finset.card_univ,(sizes d n).1,smul_eq_mul]
    exact Nat.mul_comm _ _
  · have hg : ∀ k, Scaled D (g k) := grouped_scaled (law_scaled w hy hd) c
    refine ⟨fun m t => ⌊((D^m:ℕ):ℝ) * table g m t⌋₊,fun m _ t => ?_⟩
    rw [(table_scaled hg m t).floor_eq,Nat.cast_pow]
  · have setup : Setup (digits s y) l L D B v c T n :=
      ⟨hr,hT,denom_pos _ _,hb⟩
    exact ⟨walk_trace setup ht,walk_mean setup ht R⟩

end
end MinimaxTesting.Interval
