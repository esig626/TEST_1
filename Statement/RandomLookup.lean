import Statement

/-! Exact inverse cumulative lookup for T18. The weights describe the specification.
The procedure uses only cumulative queries at the recorded positions. -/
set_option autoImplicit false
namespace MinimaxTesting.Random
open Finset

variable {C : ℕ} {w : Fin C → ℕ} {p : ℕ → ℕ}

/-- Values outside `[0,C]` do not matter. -/
structure IsPrefix {C : ℕ} (w : Fin C → ℕ) (p : ℕ → ℕ) : Prop where
  start : p 0 = 0
  step : ∀ i : Fin C, p (i.val + 1) = p i.val + w i

theorem IsPrefix.mono (h : IsPrefix w p) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ C) :
    p a ≤ p b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans_eq (h.step ⟨k,hb⟩).symm)

/-- Summing a finite recurrence, allowing zero increments. -/
private theorem telescope {A : ℕ → ℕ} {v : Fin C → ℕ} (hz : A 0 = 0)
    (hs : ∀ i : Fin C, A (i.val+1) = A i.val + v i) :
    A C = ∑ i, v i := by
  let g := fun j => A (j+1) - A j
  have e (k : ℕ) (hk : k ≤ C) : A k = ∑ j ∈ range k, g j := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      rw [sum_range_succ, ← ih (by omega)]
      have h : A (k+1) = A k + v ⟨k,hk⟩ := hs ⟨k,hk⟩
      simp [g, h]
  rw [e C le_rfl, ← Fin.sum_univ_eq_sum_range g]
  exact sum_congr rfl fun i _ => by simp [g, hs i]

theorem IsPrefix.total (h : IsPrefix w p) : p C = ∑ i, w i :=
  telescope h.start h.step

/-- The second component lists the prefix indices compared against the threshold.
Stop early at a singleton. The budget `k` counts remaining bisections. -/
def bisect (p : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → ℕ → ℕ × List ℕ
  | 0, l, _ => (l, [])
  | k+1, l, r =>
    if r ≤ l+1 then (l, []) else
      let m := (l+r)/2
      let s := if t < p m then bisect p t k l m else bisect p t k m r
      (s.1, m :: s.2)

theorem bisect_spec {t k l r : ℕ} (hw : r ≤ l + 2^k) (hl : p l ≤ t) (hr : t < p r)
    (hlr : l < r) :
    let s := bisect p t k l r
    l ≤ s.1 ∧ s.1 < r ∧ p s.1 ≤ t ∧ t < p (s.1 + 1) ∧ s.2.length ≤ k ∧
      ∀ j ∈ s.2, l < j ∧ j < r := by
  induction k generalizing l r with
  | zero =>
    have e : r = l + 1 := by simp only [pow_zero] at hw; omega
    subst r
    simp [bisect, hl, hr]
  | succ k ih =>
    rw [pow_succ] at hw
    by_cases he : r ≤ l+1
    · have e : r = l+1 := by omega
      subst r
      simp [bisect, hl, hr]
    let m := (l+r)/2
    have hm : l < m ∧ m < r := by unfold m; omega
    by_cases ht : t < p m
    · obtain ⟨ha,hb,hc,hd,he',hf⟩ := ih (l := l) (r := m) (by unfold m; omega) hl ht hm.1
      simp only [bisect, ite_eq_right he, show (l+r)/2 = m from rfl, ite_eq_left ht, List.length_cons]
      refine ⟨ha, hb.trans hm.2, hc, hd, by omega, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hm
      · exact ⟨(hf j hj).1, (hf j hj).2.trans hm.2⟩
    · obtain ⟨ha,hb,hc,hd,he',hf⟩ := ih (l := m) (r := r) (by unfold m; omega)
        (le_of_not_gt ht) hr hm.2
      simp only [bisect, ite_eq_right he, show (l+r)/2 = m from rfl, ite_eq_right ht, List.length_cons]
      refine ⟨hm.1.le.trans ha, hb, hc, hd, by omega, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hm
      · exact ⟨hm.1.trans (hf j hj).1, (hf j hj).2⟩

def lookup (p : ℕ → ℕ) (C t : ℕ) := bisect p t (Nat.clog 2 C) 0 C

theorem lookup_spec (h : IsPrefix w p) {t : ℕ} (ht : t < p C) :
    let s := lookup p C t
    s.2.length ≤ Nat.clog 2 C ∧ (∀ j ∈ s.2, 0 < j ∧ j < C) ∧
      ∃ i : Fin C, s.1 = i.val ∧ 0 < w i ∧ p i.val ≤ t ∧ t < p (i.val+1) := by
  have hC : 0 < C := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc, h.start] at ht
    omega
  have hz : p 0 ≤ t := by simp [h.start]
  obtain ⟨_,hi,hl,hr,hq,hj⟩ := bisect_spec (k := Nat.clog 2 C)
    (by simpa using Nat.le_pow_clog (show 1 < 2 by decide) C) hz ht hC
  refine ⟨hq, hj, ⟨_,hi⟩, rfl, ?_, hl, hr⟩
  have e := h.step ⟨_,hi⟩
  dsimp at e
  omega

theorem lookup_eq (h : IsPrefix w p) (i : Fin C) {t : ℕ}
    (hl : p i.val ≤ t) (hr : t < p (i.val+1)) : (lookup p C t).1 = i.val := by
  obtain ⟨_,_,j,e,_,ha,hb⟩ := lookup_spec h (hr.trans_le (h.mono i.isLt le_rfl))
  rw [e]
  rcases lt_trichotomy j.val i.val with hj | hj | hj
  · exact False.elim (hb.not_ge ((h.mono hj i.isLt.le).trans hl))
  · exact hj
  · exact False.elim (hr.not_ge ((h.mono hj j.isLt.le).trans ha))

/-- Count the preimages of all successful labels at once. -/
theorem lookup_sum (h : IsPrefix w p) (f : ℕ → ℕ) :
    (∑ t ∈ range (p C), f (lookup p C t).1) = ∑ i, w i * f i.val := by
  refine telescope (A := fun k => ∑ t ∈ range (p k), f (lookup p C t).1)
    (v := fun i => w i * f i.val) (by simp [h.start]) ?_
  intro i
  rw [h.step i, sum_range_add]
  congr 1
  calc
    _ = ∑ _ ∈ range (w i), f i.val := by
      refine sum_congr rfl fun j hj => ?_
      rw [lookup_eq h i (Nat.le_add_right _ _) (by
        rw [h.step i]
        exact Nat.add_lt_add_left (mem_range.mp hj) _)]
    _ = _ := by simp

end MinimaxTesting.Random
