import Statement
import Statement.TableResult
import Statement.IntervalStep

/-! Indexed access to saved rows. The backward sampler can safely extend
each array by zero outside the allocated state square. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution

variable {d n D M s : ℕ} {G : Cache d n} {p : Bin d → ℝ} {a : ℕ → ℝ}

def extended (G : Cache d n) (m : ℕ) (t : State) : ℕ :=
  if h : m ≤ n ∧ t.1 ≤ n*d ∧ t.2 ≤ n*d then
    read (G.rows.get ⟨m,Nat.lt_succ_of_le h.1⟩)
      (⟨t.1,Nat.lt_succ_of_le h.2.1⟩,⟨t.2,Nat.lt_succ_of_le h.2.2⟩)
  else 0

theorem Forward.extended_eq (h : Forward G D p) (m : ℕ) (hm : m ≤ n) (t : State) :
    (extended G m t : ℝ) = (D:ℝ)^m * table p m t := by
  unfold extended
  split
  · next ht =>
    exact (h.1 m hm).1 (⟨t.1,Nat.lt_succ_of_le ht.2.1⟩,⟨t.2,Nat.lt_succ_of_le ht.2.2⟩)
  · next ht =>
    have ho : t ∉ box d m := by
      intro hk
      obtain ⟨h1,h2⟩ := (mem_box _ _).mp hk
      have hl := Nat.mul_le_mul_right d hm
      exact ht ⟨hm,h1.trans hl,h2.trans hl⟩
    rw [outside _ _ _ ho,mul_zero,Nat.cast_zero]

theorem Forward.correct (h : Forward G D p) : Interval.Correct (extended G) D n p :=
  fun m hm => h.extended_eq m hm.le

def cached (G : Cache d n) (k : Bin d) : Interval.Cache :=
  ⟨read G.lo k, read G.hi k⟩

theorem cached_eq (M d n : ℕ) (A : ℕ → ℕ) :
    cached (schedule M d n A).out = Interval.caches A (left M) (width M d) := by
  funext k
  change Interval.Cache.mk (read (ends M d A false).out k) (read (ends M d A true).out k) = _
  rw [ends_read,ends_read]
  rfl

theorem replies_digits {C : ℕ} (h : Counts.Dyadic s C a) :
    Replies s C (Interval.digits s a) a := by
  intro j hj
  obtain ⟨m,hm,he⟩ := h j hj
  rw [Interval.digits_eq he]
  exact ⟨hm,he⟩

end MinimaxTesting.Table
