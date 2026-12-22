import Statement.Theorem4.Target
import Statement.Theorem4.Rows
import Statement.Theorem4.Witness
import Statement.Theorem4.Bridge
import Statement.Theorem4.Realize
import Statement.Theorem4.Force
import Mathlib.Analysis.Real.Cardinality

/-! The exact adaptive query counterexample at rate log 5. -/
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Classical
namespace MinimaxTesting.Theorem4
open Matching _root_.MinimaxTesting.Theorem4.Frame
noncomputable section
universe u

private theorem two_params {T : Set Param} (h : ¬ T.Countable) :
    ∃ t ∈ T, ∃ u ∈ T, t < u := by
  by_contra! hn
  apply h
  have hs : T.Subsingleton := fun _ hx _ hy => le_antisymm (hn _ hy _ hx) (hn _ hx _ hy)
  exact hs.countable

private def embed (D m : ℕ) : Site D m ↪ ULift.{u} ℕ where
  toFun i := ⟨((Fintype.equivFin (Site D m)) i).val⟩
  inj' _ _ h := (Fintype.equivFin _).injective (Fin.ext (congrArg ULift.down h))

private theorem gap {X : Type u} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] {n r : ℕ} (A : Procedure) (hA : Pointwise.{u} A)
    (hp : (A n (Real.log 5)).within r)
    (s : Schedule.Data n (90000*(1+r)))
    (e : Site (1+r) s.m ↪ X) :
    ∃ E : Experiment X n (count n (Real.log 5)),
      0.992 ≤ optimise E (original n (Real.log 5)) ∧ report A (Real.log 5) E ≤ 0.989 := by
  have hn : 100 ≤ n := by have := s.hn; omega
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  let D := 1+r
  let d : ℝ := 1 / (10000*D:ℝ)
  have hD : 1 ≤ D := by unfold D; omega
  have hD₀ : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hd₀ : 0 < d := by unfold d; positivity
  have hd : (D:ℝ)*(2*d) ≤ 1/1000 := by
    have hpos : 0 < (D:ℝ) := by linarith
    unfold d
    field_simp
    norm_num
  have hu : 2*d < 1 := by linarith [mul_le_mul_of_nonneg_right hD₀ (by positivity : 0 ≤ 2*d)]
  let β := 1 - 1 / (5*(n:ℝ))
  have hβ : 0 < β := by
    unfold β
    rw [sub_pos,div_lt_iff₀ (by positivity : (0:ℝ) < 5*n)]
    linarith
  let b := Real.sqrt (β^(n-2))
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b^2 = β^(n-2) := Real.sq_sqrt (by positivity)
  have hS : ¬ (univ : Set Param).Countable := by
    rw [countable_univ_iff]
    unfold Param
    rw [countable_coe_iff,Cardinal.Real.Ioo_countable_iff]
    norm_num
  obtain ⟨T,_,hT,j,hj,L,R,l,v,hl,hv,y,hy⟩ :=
    paired hS (fun t => ENNReal.ofReal (rate s.a b true t))
      (fun t => ENNReal.ofReal (rate s.a b false t))
      (Bridge.model n s.a b β) _ hp hd₀ hu hd
  subst j
  obtain ⟨t,ht,u,hu',htu⟩ := two_params hT
  let V : Draw D d := ⟨L,R,t,t⟩
  let V' : Draw D d := ⟨L,R,t,u⟩
  obtain ⟨B⟩ := Frame.build V s hD rfl hd₀ hd (β := β) rfl hb hb2
  obtain ⟨B'⟩ := Frame.build V' s hD rfl hd₀ hd (β := β) rfl hb hb2
  have hi := Realize.high B.W e hn s.ha s.threshold rfl hb hb2 hd hd₀ (by rfl)
  have lo := Realize.low B'.W e hn s.ha s.threshold rfl hb hb2 hd hd₀ htu
  have hγ : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hsmall : (A n (Real.log 5)).eval (B.W.law e) (B.W.alt e) ≤ 0.989 := by
    have h := (hA (B'.W.law e) (B'.W.alt e) n _ (by omega) hγ).2.trans lo
    rw [Bridge.eval_eq B'.W e _ (hl t ht) (hv u hu')] at h
    rw [Bridge.eval_eq B.W e _ (hl t ht) (hv t ht)]
    exact (hy t ht t ht).le.trans ((hy t ht u hu').symm.le.trans h)
  have hM : 2 ≤ count n (Real.log 5) := by
    rw [count_log_five]
    have := s.count
    omega
  have hcard : 2 + Fintype.card First + Fintype.card (Second D) + Fintype.card (Fin s.m)
      ≤ count n (Real.log 5) := by
    simp only [count_log_five, First, Second, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, D]
    have := s.count
    omega
  refine Force.row (ι := First) (κ := Second D) (τ := Fin s.m) e (by omega) hγ hM hcard
    s.ha (s.ha.trans_le s.first.1) (s.ha.trans_le s.second.1) s.third s.total s.threshold
    B.good₁ B.good₂ B.good₃ (B.W.alt e) ?_ (B.W.law e) hi hsmall hA
  intro i
  exact (Atoms.mass_table e B.W.q B.W.qpos B.W.qsum i).trans (congrFun B.eq i)

/-- No polynomial-depth exact adaptive plan satisfies the frozen target. -/
theorem impossible : ¬ Target.{u} := by
  rintro ⟨A,hq,ha,_,hp⟩
  let : MeasurableSpace (ULift.{u} ℕ) := ⊤
  let : MeasurableSingletonClass (ULift.{u} ℕ) := ⟨fun _ => trivial⟩
  apply not_preserves_of_rows (X := ULift.{u} ℕ) A _ hp
  obtain ⟨b,k,h⟩ := hq (Real.log 5) (Real.log_pos (by norm_num))
  filter_upwards [Schedule.eventually_data b k] with n hs
  obtain ⟨s⟩ := hs
  exact gap A ha (h n (by have := s.hn; omega)) s (embed _ _)

end
end MinimaxTesting.Theorem4
