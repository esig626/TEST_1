import Statement
import Statement.PilotLimits
import Statement.AllCellsCouplingTests

/-! A screen is allowed to return zero without making a random draw.
Both the quiet branch and the integer program give a finite output law.
Reindexing a tape by a natural number is used only in the probability proof. -/
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Classical
namespace MinimaxTesting.Pilot
open AllCells
noncomputable section
universe u

structure Output where
  count : ℕ
  pos : 0 < count
  value : Fin count → ℝ

def silence : Output := ⟨1,by decide,fun _ => 0⟩

def pack {σ : Type} [Fintype σ] [Nonempty σ] (y : σ → ℝ) : Output :=
  ⟨Fintype.card σ, Fintype.card_pos, fun i => y ((Fintype.equivFin σ).symm i)⟩

def Accept (L n M : ℕ) (r b : ℝ) (out : Output) : Prop :=
  ∃ D : Finset (Fin out.count),
    (∑ i ∈ D, (MW.start out.pos).val i) ≤ 2 / (budget L n M:ℝ) ∧
    ∀ i ∉ D, Screened.{u} n M r b (out.value i)

theorem accept_quiet {L n M : ℕ} {r b : ℝ} (h : Screened.{u} n M r b 0) :
    Accept.{u} L n M r b silence :=
  ⟨∅,by rw [Finset.sum_empty]; positivity,fun _ _ => h⟩

theorem accept_pack {L n M : ℕ} {r b : ℝ} {σ : Type} [Fintype σ] [Nonempty σ]
    (y : σ → ℝ) (v : σ → Prop)
    (h : 1 - ((Finset.univ.filter v).card:ℝ) / (Fintype.card σ:ℝ) ≤ 2 / (budget L n M:ℝ))
    (hv : ∀ x, v x → Screened.{u} n M r b (y x)) :
    Accept.{u} L n M r b (pack y) := by
  let e := (Fintype.equivFin σ).symm
  let t := (Fintype.card σ:ℝ)⁻¹
  let f := fun x => if v x then t else 0
  let D := Finset.univ.filter (fun i => ¬v (e i))
  refine ⟨D, ?_, fun i hi => hv (e i) (by_contra fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩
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

def ArrayClaim : Prop :=
  ∀ out : ℕ → ℕ → Output, ∃ g : ∀ n M, ℝ → Fin (out n M).count,
    (∀ n M, Measurable (g n M) ∧ ∀ D : Finset (Fin (out n M).count),
      uniform.real {x | g n M x ∈ D} = ∑ i ∈ D, (MW.start (out n M).pos).val i) ∧
    ∀ (L : ℕ) (r b : ℕ → ℕ → ℝ), 0 < L →
      (∀ n M, 0 < n → 2 ≤ M → Accept.{u} L n M (r n M) (b n M) (out n M)) →
      let y := fun (x : ℝ) n M => (out n M).value (g n M x)
      (∀ n M, Measurable fun x => y x n M) ∧
      (∃ G : Set ℝ, MeasurableSet G ∧ 1 - 1 / (2 * (L:ℝ)) ≤ uniform.real G ∧
        ∀ x ∈ G, (∀ n M, 0 < n → 2 ≤ M → Screened.{u} n M (r n M) (b n M) (y x n M)) ∧
          BothGrids r b (y x)) ∧
      (∀ᵐ x ∂uniform, BothGrids r b (y x))

theorem array_claim : ArrayClaim.{u} := by
  intro out
  choose g hg using fun n M => realize (MW.start (out n M).pos)
  refine ⟨g,hg,?_⟩
  intro L r b hl hv y
  let F := fun n M => {x | ¬Screened.{u} n M (r n M) (b n M) (y x n M)}
  have hp (n M : ℕ) (hn : 0 < n) (hm : 2 ≤ M) :
      uniform.real (F n M) ≤ 2 / (budget L n M:ℝ) := by
    obtain ⟨D,hD,hs⟩ := hv n M hn hm
    refine le_trans (measureReal_mono ?_) (((hg n M).2 D).trans_le hD)
    exact fun x hx => by_contra fun h => hx (hs _ h)
  obtain ⟨_,_,⟨G,hG,hpG,hgG⟩,ha⟩ := confidence hl hp
  have hc (x : ℝ) (hx : ∀ᶠ n in atTop, ∀ M ≥ 2, x ∉ F n M) : BothGrids r b (y x) := by
    apply screened_grids.{u}
    filter_upwards [hx] with n hn M hm
    exact not_not.mp (hn M hm)
  refine ⟨fun n M => (measurable_of_finite (out n M).value).comp (hg n M).1,
    ⟨G,hG,hpG,?_⟩,ha.mono hc⟩
  intro x hx
  refine ⟨fun n M hn hm => not_not.mp (hgG x hx n M hn hm),hc x ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn M hm
  exact hgG x hx n M hn hm

end
end MinimaxTesting.Pilot
