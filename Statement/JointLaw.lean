import Statement
import Statement.PathDelivery

/-! Output before replacing rejection by a numerical value. A valid index
certifies actual completion. The fallback is available only on designated
quiet cells. -/
set_option autoImplicit false
set_option synthInstance.maxSize 512
open MeasureTheory
open scoped Classical
namespace MinimaxTesting.Joint
open Work.Path AllCells Pilot
noncomputable section
universe u

abbrev Answer := Option (ℕ × ℕ)

structure Law where
  count : ℕ
  pos : 0 < count
  issue : Fin count → Answer

def read (p : Answer) := p.elim (0:ℝ) Work.fraction

def Direct (M Q : ℕ) (r T y : ℝ) :=
  y ≤ T ∧ T-y ≤ 110 * (1/(Q:ℝ)) * (M:ℝ)^2 * r ∧
  T-y ≤ 220 * (1/(Q:ℝ)) * (M:ℝ)^2 * T ∧ T-y ≤ r/(4*M)

def Sound (n M Q : ℕ) (r b T : ℝ) (soft : Prop) (o : Answer) : Prop :=
  (∃ p, o = some p ∧ 0 < p.2) ∧
  Screened.{u} n M r b (read o) ∧
  ((Bounds M r b (read o) ∧ Direct M Q r T (read o)) ∨
    (soft ∧ read o = 0 ∧ r ≤ tiny n))

def Certified (L n M Q : ℕ) (r b T : ℝ) (soft : Prop) (w : Law) : Prop :=
  ∃ D : Finset (Fin w.count),
    (∑ i ∈ D, (MW.start w.pos).val i) ≤ 2 / (budget L n M:ℝ) ∧
    ∀ i ∉ D, Sound.{u} n M Q r b T soft (w.issue i)

def report {σ : Type} [Fintype σ] [Nonempty σ] (y : σ → Answer) : Law :=
  ⟨Fintype.card σ,Fintype.card_pos,fun i => y ((Fintype.equivFin σ).symm i)⟩

theorem report_ok {L n M Q : ℕ} {r b T : ℝ} {soft : Prop}
    {σ : Type} [Fintype σ] [Nonempty σ] (y : σ → Answer) (v : σ → Prop)
    (h : 1 - ((Finset.univ.filter v).card:ℝ) / (Fintype.card σ:ℝ) ≤ 2 / (budget L n M:ℝ))
    (hv : ∀ x, v x → Sound.{u} n M Q r b T soft (y x)) :
    Certified.{u} L n M Q r b T soft (report y) := by
  let e := (Fintype.equivFin σ).symm
  let t := (Fintype.card σ:ℝ)⁻¹
  let f := fun x => if v x then t else 0
  let D := Finset.univ.filter (fun i => ¬v (e i))
  refine ⟨D, ?_, fun i hi => hv (e i)
    (by_contra fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩
  have hu : (∑ i : Fin (Fintype.card σ), t) = 1 :=
    (MW.start (Fintype.card_pos (α := σ))).sum_one
  have hf : (∑ i, f (e i)) = ((Finset.univ.filter v).card:ℝ) / Fintype.card σ := by
    rw [e.sum_comp f]
    simp only [f, ← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,t,div_eq_mul_inv]
  change ∑ _i ∈ D, t ≤ _
  rw [← hf, ← hu, ← Finset.sum_sub_distrib] at h
  refine le_trans (le_of_eq ?_) h
  rw [show D = Finset.univ.filter (fun i => ¬v (e i)) from rfl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : v (e i) <;> simp [f,hi]

def positive (a : Resource.Input) (z : Prefix.Pairs a.M → ℕ → ℝ) : Law :=
  let A := fun p => Interval.digits a.s (z p)
  report (fun x => (execute a A x).answer)

def stop : Law := ⟨1,by decide,fun _ => some (0,1)⟩

variable {X : Type u} [MeasurableSpace X] {M n : ℕ} (E : Experiment X n M)

def Good (L Q : ℕ) (soft : Prop) (w : Law) :=
  Certified.{u} L n M Q E.minimaxRisk E.mixtureConverse (E.fourierConverse E.meanLaw) soft w

theorem positive_good {s L Q : ℕ} {z : Prefix.Pairs M → ℕ → ℝ} (soft : Prop)
    (hd : Delivered E s (budget L n M) Q z) :
    Good E L Q soft (positive ⟨n,M,s,budget L n M,Q⟩ z) := by
  let a : Resource.Input := ⟨n,M,s,budget L n M,Q⟩
  let A := fun p => Interval.digits a.s (z p)
  obtain ⟨he,_,v,hv,hs⟩ := hd
  refine report_ok (fun x => (execute a A x).answer) v hv ?_
  intro x hx
  obtain ⟨p,hp,ha,hb⟩ := hs x hx
  have hh : (execute a A x).answer = some p := hp
  refine ⟨⟨p,hh,((he x).2 _ hp).2.1⟩,?_⟩
  rw [hh]
  exact ⟨⟨_,ha,Or.inl rfl⟩,Or.inl ⟨bounds ha,hb⟩⟩

end
end MinimaxTesting.Joint
