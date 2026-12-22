import Statement.Theorem4.Target
import Statement.Theorem4.Matching

/-! A family of finite probability tables indexed by the principal atom. -/
set_option autoImplicit false
open scoped Classical ENNReal
open Set
namespace MinimaxTesting.Theorem4.Matching
noncomputable section

variable {α : Type} {k : ℕ} {d : ℝ}

/-- Repetitions among parameters are allowed. Each of the k auxiliary sites
is a separate atom of the eventual experiment. -/
structure Batch (α : Type) (k : ℕ) (d : ℝ) where
  site : Fin k → α
  core : α → ℝ
  wt : α → Fin k → ℝ
  main : ∀ t, core t ∈ Icc (1 - k * (2*d)) 1
  mass : ∀ t i, wt t i ∈ Icc (999/1000*d) (2*d)
  total : ∀ t, core t + ∑ i, wt t i = 1

namespace Batch

def start (α : Type) (d : ℝ) : Batch α 0 d where
  site := Fin.elim0
  core _ := 1
  wt _ := Fin.elim0
  main _ := by simp
  mass _ i := Fin.elim0 i
  total _ := by simp

def avg (B : Batch α k d) (h : α → ℝ≥0∞) (t : α) : ℝ≥0∞ :=
  ENNReal.ofReal (B.core t) * h t +
    ∑ i, ENNReal.ofReal (B.wt t i) * h (B.site i)

private theorem convex {a b x y p : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hp : p ∈ Icc 0 1) : (1-p)*x + p*y ∈ Icc a b := by
  have h₁ := sub_nonneg.mpr hp.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 h₁, mul_le_mul_of_nonneg_left hy.1 hp.1]
  · linarith [mul_le_mul_of_nonneg_left hx.2 h₁, mul_le_mul_of_nonneg_left hy.2 hp.1]

def step (B : Batch α k d) (hd : 0 < d) (hb : (k:ℝ)*(2*d) ≤ 1/1000)
    (hu : 2*d < 1) (s : α) (p : α → ℝ) (hp : ∀ t, p t ∈ Icc d (2*d)) :
    Batch α (k+1) d where
  site := Fin.cons s B.site
  core t := (1-p t) * B.core t
  wt t := Fin.cons (p t * B.core s) (fun i => (1-p t)*B.wt t i + p t*B.wt s i)
  main t := by
    have hp0 := hd.le.trans (hp t).1
    have hc := (B.main t).1
    have hc' := (B.main t).2
    have hc0 : 0 ≤ B.core t := by linarith
    have hl := mul_le_mul_of_nonneg_left hc' hp0
    constructor
    · push_cast
      linarith [(hp t).2]
    · nlinarith
  mass t i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      have h : 999 / 1000 ≤ B.core s := by linarith [(B.main s).1]
      have hp0 := hd.le.trans (hp t).1
      constructor
      · rw [mul_comm (999/1000)]
        exact mul_le_mul (hp t).1 h (by norm_num) hp0
      · exact (mul_le_of_le_one_right hp0 (B.main s).2).trans (hp t).2
    · simp only [Fin.cons_succ]
      exact convex (B.mass t j) (B.mass s j) ⟨hd.le.trans (hp t).1, (hp t).2.trans hu.le⟩
  total t := by
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    linear_combination (1 - p t) * B.total t + p t * B.total s

theorem avg_step (B : Batch α k d) (hd : 0 < d) (hb : (k:ℝ)*(2*d) ≤ 1/1000)
    (hu : 2*d < 1) (s : α) (p : α → ℝ) (hp : ∀ t, p t ∈ Icc d (2*d))
    (h : α → ℝ≥0∞) (t : α) :
    (B.step hd hb hu s p hp).avg h t = mix (p t) (B.avg h t) (B.avg h s) := by
  have hp0 := hd.le.trans (hp t).1
  have hp1 := sub_nonneg.mpr ((hp t).2.trans hu.le)
  have hw (u : α) (i : Fin k) : 0 ≤ B.wt u i :=
    le_trans (by positivity) (B.mass u i).1
  have hadd (i : Fin k) := ENNReal.ofReal_add (mul_nonneg hp1 (hw t i)) (mul_nonneg hp0 (hw s i))
  simp only [avg, step, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mix, hadd,
    ENNReal.ofReal_mul hp1, ENNReal.ofReal_mul hp0, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ac_rfl

variable {j : ℕ}

def Extends (B : Batch α k d) (S : Set α) (C : Batch α j d) (T : Set α) : Prop :=
  ∀ h b, (∀ t ∈ S, B.avg h t = b) → ∀ t ∈ T, C.avg h t = b

theorem refine_one (B : Batch α k d) {S : Set α} (hS : ¬ S.Countable)
    (hd : 0 < d) (hb : (k:ℝ)*(2*d) ≤ 1/1000) (hu : 2*d < 1)
    (h : α → ℝ≥0∞) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∃ C : Batch α (k+1) d,
      B.Extends S C T ∧ ∃ b, ∀ t ∈ T, C.avg h t = b := by
  obtain ⟨s,hs,T,hT,hU,b,hb'⟩ := freeze hS (B.avg h) hd hu
  have hex (t : α) : ∃ w ∈ Icc d (2*d), t ∈ T → mix w (B.avg h t) (B.avg h s) = b := by
    by_cases ht : t ∈ T
    · obtain ⟨w,hw,e⟩ := hb' t ht
      exact ⟨w,hw,fun _ => e⟩
    · exact ⟨d,⟨le_rfl,by linarith⟩,fun ht' => (ht ht').elim⟩
  choose p hp he using hex
  refine ⟨T,hT,hU,B.step hd hb hu s p hp,?_,b,?_⟩
  · intro f a ha u hTu
    rw [avg_step, ha u (hT hTu), ha s hs]
    have hp0 := hd.le.trans (hp u).1
    have hp1 := sub_nonneg.mpr ((hp u).2.trans hu.le)
    rw [mix, ← add_mul, ← ENNReal.ofReal_add hp1 hp0, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  · intro t ht
    rw [avg_step, he t ht]

theorem refine_two (B F : Batch α k d) {S : Set α} (hS : ¬ S.Countable)
    (hd : 0 < d) (hb : (k:ℝ)*(2*d) ≤ 1/1000) (hu : 2*d < 1)
    (h g : α → ℝ≥0∞) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∃ C G : Batch α (k+1) d,
      B.Extends S C T ∧ F.Extends S G T ∧
      ∃ b c, (∀ t ∈ T, C.avg h t = b) ∧ (∀ t ∈ T, G.avg g t = c) := by
  obtain ⟨U,hU,hu',C,hC,b,hb'⟩ := B.refine_one hS hd hb hu h
  obtain ⟨T,hT,ht',G,hG,c,hc⟩ := F.refine_one hu' hd hb hu g
  exact ⟨T,hT.trans hU,ht',C,G,
    fun f a hf t ht => hC f a hf t (hT ht),
    fun f a hf => hG f a (fun u h => hf u (hU h)),
    b,c,fun t ht => hb' t (hT ht),hc⟩

end Batch

/-- Each actual query combines two weighted sums by an arbitrary function.
The two prior means can be used to fix the contribution outside the groups. -/
abbrev Test := ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞

structure Model (α : Type) where
  left : Test → α → ℝ≥0∞
  right : Test → α → ℝ≥0∞
  join : Test → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞

def run (M : Model α) (B F : Batch α k d) (t u : α) : Plan → ℝ
  | .output y => y
  | .ask g _ next =>
      run M B F t u (next (M.join g (B.avg (M.left g) t) (F.avg (M.right g) u)))

private def peel (P : Plan) : Test × (ℝ≥0∞ → Plan) :=
  match P with
  | .output y => (fun _ => 0, fun _ => .output y)
  | .ask g _ next => (g,next)

private theorem run_peel (M : Model α) (B F : Batch α k d) (t u : α) (P : Plan) :
    run M B F t u P =
      run M B F t u ((peel P).2 (M.join (peel P).1
        (B.avg (M.left (peel P).1) t) (F.avg (M.right (peel P).1) u))) := by
  cases P <;> simp only [peel, run]

private theorem within_peel (P : Plan) {r : ℕ} (h : P.within (r+1)) (a : ℝ≥0∞) :
    ((peel P).2 a).within r := by
  cases P with
  | output y => simp [peel, Plan.within]
  | ask g hg next =>
    rw [Plan.within] at h
    exact h a

/-- Preserve both previous sets of expectations while freezing the whole
remaining execution. Even paths ending early get padded to the same size. -/
theorem iterate (M : Model α) {d : ℝ} (hd : 0 < d) (hu : 2*d < 1)
    (r : ℕ) {k : ℕ} (hb : ((k+r:ℕ):ℝ)*(2*d) ≤ 1/1000)
    (B F : Batch α k d) {S : Set α} (hS : ¬ S.Countable)
    (P : Plan) (hP : P.within r) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∃ j : ℕ, j = k + r ∧ ∃ C G : Batch α j d,
      B.Extends S C T ∧ F.Extends S G T ∧
      ∃ y : ℝ, ∀ t ∈ T, ∀ u ∈ T, run M C G t u P = y := by
  induction r generalizing k S P with
  | zero =>
    refine ⟨S,Subset.rfl,hS,k,rfl,B,F,fun _ _ h => h,fun _ _ h => h,?_⟩
    cases P with
    | output y => exact ⟨y, fun _ _ _ _ => by rw [run]⟩
    | ask f hf next => simp [Plan.within] at hP
  | succ r ih =>
    have hk : (k:ℝ)*(2*d) ≤ 1/1000 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k (r+1)))
        (by positivity)).trans hb
    obtain ⟨U,hU,hu',C,G,hC,hG,b,c,hb',hc⟩ :=
      B.refine_two F hS hd hk hu (M.left (peel P).1) (M.right (peel P).1)
    have hr : ((k+1+r:ℕ):ℝ)*(2*d) ≤ 1/1000 := by
      rw [show k+1+r = k+(r+1) by omega]
      exact hb
    obtain ⟨T,hT,ht,j,hj,D,H,hD,hH,y,hy⟩ := ih hr C G hu' _
      (within_peel P hP (M.join (peel P).1 b c))
    refine ⟨T,hT.trans hU,ht,j,by omega,D,H,
      fun f a ha => hD f a (hC f a ha),fun f a ha => hH f a (hG f a ha),
      y,?_⟩
    intro t h₁ u h₂
    rw [run_peel M D H t u P, hD _ _ hb' t h₁, hH _ _ hc u h₂]
    exact hy t h₁ u h₂

/-- A separate initial pair of tests may determine the rule for combining
the two averages. This accounts for the mass outside the principal groups. -/
theorem paired {S : Set α} (hS : ¬ S.Countable)
    (f g : α → ℝ≥0∞) (M : ℝ≥0∞ → ℝ≥0∞ → Model α)
    {r : ℕ} (P : Plan) (hP : P.within r)
    (hd : 0 < d) (hu : 2*d < 1) (hb : ((1+r:ℕ):ℝ)*(2*d) ≤ 1/1000) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∃ j : ℕ, j = 1+r ∧ ∃ C G : Batch α j d,
      ∃ b c, (∀ t ∈ T, C.avg f t = b) ∧ (∀ t ∈ T, G.avg g t = c) ∧
      ∃ y : ℝ, ∀ t ∈ T, ∀ u ∈ T, run (M b c) C G t u P = y := by
  let B := Batch.start α d
  obtain ⟨U,hU,hu',C,G,_,_,b,c,hb',hc⟩ :=
    B.refine_two B hS hd (by norm_num) hu f g
  obtain ⟨T,hT,ht,j,hj,D,H,hD,hH,hy⟩ := iterate (M b c) hd hu r hb C G hu' P hP
  exact ⟨T,hT.trans hU,ht,j,hj,D,H,b,c,hD f b hb',hH g c hc,hy⟩

end
end MinimaxTesting.Theorem4.Matching
