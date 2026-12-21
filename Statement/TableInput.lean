import Statement
import Statement.TableSchedule
import Statement.TableCorrect
import Statement.CountsPrefix

/-! T20 corrected endpoint differences supply the integer inputs to T14. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution Counts

variable {d M n s C : ℕ} {A : ℕ → ℕ} {a : ℕ → ℝ}

/-- The external function returns the actual integer encoding of the dyadic replies. -/
def Replies (s C : ℕ) (A : ℕ → ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ j ≤ C, A j ≤ 2^s ∧ a j = (A j : ℝ) / 2^s

theorem Replies.dyadic (h : Replies s C A a) : Dyadic s C a :=
  fun j hj => ⟨A j,h j hj⟩

theorem Replies.value (h : Replies s C A a) {j : ℕ} (hj : j ≤ C) :
    A j + 2*j = numerator s a j := by
  rw [numerator,(h j hj).2,mul_div_cancel₀ _ (by positivity),Nat.floor_natCast]

/-- Both cached endpoints are valid queries with the corrected values and
the bin difference is exactly the scaled retained probability. -/
def Inputs (G : Cache d n) (M s : ℕ) (a : ℕ → ℝ) (p : Bin d → ℝ) : Prop :=
  let C := (d+2)^M
  let D := denom s C
  RepresentsBins D G.bins p ∧
    ∀ k : Bin d, let l := left M k
                 let r := l + width M d
                 r ≤ C ∧ read G.lo k = numerator s a l ∧ read G.hi k = numerator s a r ∧
                   read G.lo k ≤ read G.hi k ∧ read G.hi k ≤ D ∧
                   read G.bins k = read G.hi k - read G.lo k ∧ read G.bins k ≤ D

theorem prepare (w : Weights ((d+2)^M)) (ha : Prefix.close w ((1/2:ℝ)^s) a)
    (hA : Replies s ((d+2)^M) A a) {e : Prefix.Code M d} {i j : Fin M}
    (ho : Ordered e i j) (n : ℕ) :
    Inputs (schedule M d n A).out M s a (grouped (Prefix.law w (delta_nonneg s) ha)
      (pair e i j)) := by
  let C := (d+2)^M
  let D := denom s C
  let G := (schedule M d n A).out
  have hlo (k : Bin d) : read G.lo k = numerator s a (left M k) :=
    (ends_read M A false k).trans (hA.value ((Nat.le_add_right _ _).trans (ho k).1))
  have hhi (k : Bin d) : read G.hi k = numerator s a (left M k + width M d) :=
    (ends_read M A true k).trans (hA.value (ho k).1)
  have hb (k : Bin d) : read G.bins k = read G.hi k - read G.lo k :=
    differences_read _ _ _
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨hr,hk⟩ := ho k
    have ht := (interval w ha hA.dyadic (pair e i j) k (Nat.le_add_right _ _) hr hk).2.1
    change (read G.bins k : ℝ) = _
    rw [hb, hlo, hhi, ← ht, binPrefix,
      min_eq_left (hr.trans (le_max_right _ _))]
  · have hr := (ho k).1
    have hmon := (numerator_prefix w ha hA.dyadic).mono (Nat.le_add_right _ _) hr
    have hle := (numerator_eq hA.dyadic hr).2
    refine ⟨hr,hlo k,hhi k,?_,(hhi k).trans_le hle,hb k,?_⟩
    · exact (hlo k).trans_le (hmon.trans_eq (hhi k).symm)
    · exact (hb k).trans_le ((Nat.sub_le _ _).trans ((hhi k).trans_le hle))

end MinimaxTesting.Table
