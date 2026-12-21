import Statement
import Statement.IntervalPick

/-! Execute one bounded integer choice followed by a conditional computation.
The reported count is the number of prefix queries on this tape, including
any calls in a run that ends in failure. -/
set_option autoImplicit false
namespace MinimaxTesting.Work
open Tapes MinimaxTesting.Interval
variable {α ι σ : Type} {C D B R q : ℕ}

abbrev Result (α : Type) := Option α × ℕ

def pickThen (e : Fin C ≃ ι) (w : ι → ℕ) (child : ι → σ → Result α)
    (x : Random.Tape B R × σ) : Result α :=
  match select e w x.1 with
  | none => (none,0)
  | some i => child i x.2

section
variable [Fintype σ] [Nonempty σ]

def Runs (a : σ → Result α) (q : ℕ) (L : (α → ℝ) → ℝ) : Prop :=
  (∀ x, (a x).2 ≤ q) ∧ ∀ f, mean (fun x => reward f (a x).1) = L f

theorem pick_then [Fintype ι] (e : Fin C ≃ ι) (w : ι → ℕ)
    (m : ι → ℝ) (z : ℝ) (hd : 0 < D) (hw : ∀ i, (w i:ℝ) = D * m i)
    (hz : ∑ i, m i = z) (hp : 0 < z) (hb : (D:ℝ) * z ≤ ↑(2^B:ℕ))
    (child : ι → σ → Result α) (L : ι → (α → ℝ) → ℝ)
    (hc : ∀ i, 0 < m i → Runs (child i) q (L i)) :
    Runs (pickThen (B := B) (R := R) e w child) q
      (fun f => Cap.retain R D z * ∑ i, m i / z * L i f) := by
  obtain ⟨h₁,h₂⟩ := select_spec e w m z hd hw hz hp hb R
  constructor
  · rintro ⟨x,y⟩
    cases hh : select e w x with
    | none => simp [pickThen,hh]
    | some i =>
      simp only [pickThen,hh]
      exact (hc i (h₁ x i hh)).1 y
  · intro f
    dsimp only
    rw [split_mean (Equiv.refl (Random.Tape B R × σ)), ← h₂ (fun i => L i f)]
    apply congrArg mean
    funext x
    change mean (fun y => reward f (pickThen e w child (x,y)).1) =
      reward (fun i => L i f) (select e w x)
    cases hh : select e w x with
    | none => simp only [pickThen,hh,reward,mean_const]
    | some i =>
      simp only [pickThen,hh,reward]
      exact (hc i (h₁ x i hh)).2 f

def observe {β : Type} (g : α → β) (a : σ → Result α) (x : σ) : Result β :=
  let r := a x
  (r.1.map g,r.2)

omit [Nonempty σ] in
theorem Runs.map {β : Type} (g : α → β) {a : σ → Result α} {L : (α → ℝ) → ℝ}
    (h : Runs a q L) : Runs (observe g a) q (fun f => L (fun i => f (g i))) := by
  refine ⟨h.1,fun f => ?_⟩
  dsimp only
  rw [← h.2]
  apply congrArg mean
  funext x
  simp only [observe]
  cases (a x).1 <;> rfl

end
end MinimaxTesting.Work
