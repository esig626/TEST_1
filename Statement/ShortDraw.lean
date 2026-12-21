import Statement
import Statement.ShortWalk
import Statement.IntervalPair
import Statement.WorkPool

/-! Compare the accumulated work on an actual draw with the polynomial
schedule. The number of interior queries remains a separate output. -/
set_option autoImplicit false
namespace MinimaxTesting.Work.Short
open MinimaxTesting.Interval MinimaxTesting.Convolution
open Prefix (Pairs)
open Resource.Input (scans)

variable {M d n B R : ℕ}

def measuredRaw (Q : Table.Pool M d n) (A : Pairs M → ℕ → ℕ)
    (x : DrawBits n B R) : Run (Data M d n) :=
  following (choose finProdFinEquiv.symm Q.weight x.1) fun p =>
    match Q.get p with
    | none => ((none,0),0)
    | some g =>
      let y := measuredWord M g (A p) x.2
      ((y.1.1.map (Prod.mk p),y.1.2),y.2)

def drawCost (M d n R : ℕ) :=
  scans (M^2) + (R+1) + wordCost M d n R

theorem raw_spec (Q : Table.Pool M d n) (A : Pairs M → ℕ → ℕ) (x : DrawBits n B R) :
    Fits (measuredRaw Q A x) (raw Q A x) (drawCost M d n R) := by
  let f (p : Pairs M) : WordBits n B R → Result (Data M d n) :=
    match Q.get p with
    | none => fun _ => (none,0)
    | some g => observe (Prod.mk p) (word M g (A p))
  have hv : raw Q A x = branch (select finProdFinEquiv.symm Q.weight x.1) (fun p => f p x.2) := by
    unfold raw pickThen branch
    cases select finProdFinEquiv.symm Q.weight x.1 with
    | none => rfl
    | some p =>
      dsimp only [f]
      cases Q.get p <;> rfl
  rw [drawCost,sq,hv]
  unfold measuredRaw
  apply following_spec (choose_spec finProdFinEquiv.symm Q.weight x.1)
  intro p
  unfold f
  cases Q.get p with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some g =>
    obtain ⟨he,hb⟩ := word_spec M g (A p) x.2
    refine ⟨?_,hb⟩
    simp only [he,observe]

theorem drawCost_le (a : Resource.Input) :
    drawCost a.M a.d a.n a.R ≤ a.draw := by
  have hi : Nat.clog 2 (width a.M a.d) ≤ a.jBits :=
    (logarithmic a.d a.M).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  unfold drawCost wordCost stepCost
  calc
    _ ≤ scans (a.M^2) + (a.R+1) +
        (scans a.V + (a.R+1) + a.n * (scans a.U + (a.R+1) + (a.jBits + (a.R+1)))) := by
          unfold Resource.Input.U Resource.Input.V
          gcongr
    _ = a.draw := by unfold Resource.Input.draw; ring

theorem draw_spec (a : Resource.Input) (Q : Table.Pool a.M a.d a.n)
    (A : Pairs a.M → ℕ → ℕ) (x : DrawBits a.n B a.R) :
    Fits (measuredRaw Q A x) (raw Q A x) a.draw :=
  ⟨(raw_spec Q A x).1,(raw_spec Q A x).2.trans (drawCost_le a)⟩

end MinimaxTesting.Work.Short
