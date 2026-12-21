import Statement
import Statement.TablePowers

/-! The off-diagonal preparation produces exactly the integer weights of
the finite proposal. Each orientation uses its own ordered prefix law. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution Counts
open Prefix (Pairs Proposal)
universe u

variable {n d M s J : ℕ}

def Data (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d)
    (a : Pairs M → ℕ → ℝ) (s : ℕ) : Prop :=
  ∀ p : Pairs M, p.1 ≠ p.2 →
    Ordered (e p) p.1 p.2 ∧ Dyadic s ((d+2)^M) (a p) ∧
    ∃ (w : Weights ((d+2)^M)) (ha : Prefix.close w ((1/2:ℝ)^s) (a p)),
      P.bin p = Prefix.law w (delta_nonneg s) ha

variable (P : Proposal n M ((d+2)^M)) (e : Pairs M → Prefix.Code M d)
  {a : Pairs M → ℕ → ℝ}

theorem prepared (hm : 0 < M) (hn : 0 < n) (hj : 0 < J) (h : Data P e a s)
    (p : Pairs M) (hp : p.1 ≠ p.2) :
    let A := fun q => Interval.digits s (a q)
    let Q := (assemble M d n J A).out
    let D := denom s ((d+2)^M)
    let c := pair (e p) p.1 p.2
    ∃ g, Q.get p = some g ∧
      cached g.cache = Interval.caches (A p) (left M) (width M d) ∧
      Interval.Setup (A p) (left M) (width M d) D (bitBound s J M n d) (P.bin p) c
        (extended g.cache) n ∧
      EndSpec g D J M (grouped (P.bin p) c) := by
  intro A Q D c
  obtain ⟨ho,hd,w,ha,hw⟩ := h p hp
  let G := (schedule M d n (A p)).out
  let v := Prefix.law w (delta_nonneg s) ha
  have hg : RepresentsBins D G.bins (grouped v c) :=
    (prepare w ha (replies_digits hd) ho n).1
  have hf := forward G (denom_pos _ _) v c hg rfl
  obtain ⟨hD,hb,_⟩ := bits s J d hm hn
  rw [hw]
  refine ⟨(finish (scales M J n (n*d)).out G).out,?_,cached_eq _ _ _ _,
    ⟨?_,hf.correct,denom_pos _ _,hb⟩,endSpec hj M v c hf⟩
  · unfold Q
    rw [get_eq,entry,ite_eq_right hp]
  · intro k
    exact Interval.implements w ha hd c k (Nat.le_add_right _ _) (ho k).1 (ho k).2 hD

theorem poolSpec (hm : 0 < M) (hn : 0 < n) (hj : 0 < J) (hz : Decodes P e (Power.ratio J))
    (h : Data P e a s) :
    let A := fun p => Interval.digits s (a p)
    PoolSpec (assemble M d n J A).out P e A s J := by
  intro A
  let Q := (assemble M d n J A).out
  let W := terminalDenom (denom s ((d+2)^M)) J n d
  let β := Power.ratio J
  have hβ := (Power.grid_budget hj n 0).1
  have hd (p : Pairs M) (hp : p.1 = p.2) : Q.get p = none := by
    unfold Q
    rw [get_eq,entry,ite_eq_left hp]
  have he (p) : (Q.weight p : ℝ) = ↑(2*W : ℕ) * pairWeight P e β p := by
    by_cases hp : p.1 = p.2
    · simp only [Pool.weight,hd p hp,pairWeight,ite_eq_left hp,Option.map_none,
        Option.getD_none,Nat.cast_zero,mul_zero]
    obtain ⟨g,hg,_,_,ht⟩ := prepared P e hm hn hj h p hp
    have heq : Q.weight p = g.total := by rw [Pool.weight,hg]; rfl
    rw [heq,ht.total,pairWeight,ite_eq_right hp,Nat.cast_mul,Nat.cast_ofNat]
    unfold W β
    ring
  have hs : (∑ p, Q.weight p) = Q.mass := pool_sum _ _ _ _ _
  have ht : (Q.mass : ℝ) = ↑(2*W : ℕ) * P.mass := by
    rw [← hs,Nat.cast_sum,← pooled_mass P e hβ hz,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => he p
  refine ⟨he,hs,ht,?_,hd,prepared P e hm hn hj h⟩
  have hb := ht.trans_le (mul_le_mul_of_nonneg_left (mass_le P e hβ hz) (by positivity))
  have hq : Q.mass ≤ 2*W*M^(n+2) := by exact_mod_cast hb
  exact hq.trans (bits s J d hm hn).2.2.2

theorem approx_spec {X : Type u} [MeasurableSpace X] (E : Experiment X n M) (hj : 0 < J)
    (e : Pairs M → Prefix.Code M d) {a : Pairs M → ℕ → ℝ}
    (ha : ∀ p, Prefix.close (Prefix.bins E (Power.ratio J) (e p)) ((1/2:ℝ)^s) (a p))
    (ho : ∀ p : Pairs M, p.1 ≠ p.2 → Ordered (e p) p.1 p.2)
    (hd : ∀ p : Pairs M, p.1 ≠ p.2 → Dyadic s ((d+2)^M) (a p)) :
    let A := fun p => Interval.digits s (a p)
    let P := Prefix.approx E (Power.grid_budget hj n 0).1 e (delta_nonneg s) ha
    PoolSpec (assemble M d n J A).out P e A s J := by
  intro A P
  exact poolSpec P e (Nat.lt_of_lt_of_le (by decide : 0 < 2) E.M_ge_two) E.n_pos hj
    (fun _ _ _ => rfl) (fun p hp => ⟨ho p hp,hd p hp,_,ha p,rfl⟩)

end MinimaxTesting.Table
