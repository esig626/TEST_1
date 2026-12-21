import Statement
import Statement.Table
import Statement.ConvolutionPair

/-! One ordered pair uses two cached cumulative endpoints per increment.
The external input is the uncorrected dyadic numerator at each requested index. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution

variable {d a n M : ℕ}

def index (M : ℕ) (k : Bin d) (upper : Bool) : ℕ :=
  if upper then left M k + width M d else left M k

def fetch (A : ℕ → ℕ) (j : ℕ) : Work ℕ := ⟨A j + 2*j,1,0,0⟩

def ends (M d : ℕ) (A : ℕ → ℕ) (upper : Bool) : Work (Square d) :=
  fill (fun i => fetch A (index M (finProdFinEquiv.symm i) upper)) (slots d) le_rfl

def differences (lo hi : Square d) : Work (Square d) :=
  fill (fun i => ⟨hi[i.val] - lo[i.val],0,0,0⟩) (slots d) le_rfl

structure Cache (d n : ℕ) where
  lo : Square d
  hi : Square d
  bins : Square d
  rows : Vector (Square (n*d)) (n+1)

/-- Fetch each of the two endpoints once per bin, tabulate the bin weights,
then write the padded rows in chronological order. -/
def schedule (M d n : ℕ) (A : ℕ → ℕ) : Work (Cache d n) :=
  let l := ends M d A false
  let h := ends M d A true
  let g := differences l.out h.out
  let p := build g.out (n*d) n
  ⟨⟨l.out,h.out,g.out,p.out⟩,l.calls+h.calls+g.calls+p.calls,
    l.writes+h.writes+g.writes+p.writes,l.steps+h.steps+g.steps+p.steps⟩

theorem ends_read (M : ℕ) (A : ℕ → ℕ) (upper : Bool) (k : Bin d) :
    read (ends M d A upper).out k = A (index M k upper) + 2*index M k upper := by
  rw [read,ends,fill_read]
  change (A (index M (finProdFinEquiv.symm (finProdFinEquiv k)) upper) + 2*index M (finProdFinEquiv.symm (finProdFinEquiv k)) upper) = _
  rw [Equiv.symm_apply_apply]

theorem differences_read (lo hi : Square d) (k : Bin d) :
    read (differences lo hi).out k = read hi k - read lo k := by
  rw [read,differences,fill_read]
  rfl

theorem schedule_cost (M d n : ℕ) (A : ℕ → ℕ) :
    let p := schedule M d n A
    p.calls = 2*(d+1)^2 ∧ p.writes = 3*(d+1)^2+(n+1)*(n*d+1)^2 ∧
      p.steps = n*(n*d+1)^2*(d+1)^2 := by
  have he (u) : (ends M d A u).calls = slots d*1 ∧ (ends M d A u).writes = slots d ∧
      (ends M d A u).steps = slots d*0 := by
    apply fill_cost
    exact fun _ => ⟨rfl,rfl,rfl⟩
  have hg (lo hi : Square d) : (differences lo hi).calls = slots d*0 ∧
      (differences lo hi).writes = slots d ∧ (differences lo hi).steps = slots d*0 := by
    apply fill_cost
    exact fun _ => ⟨rfl,rfl,rfl⟩
  let g := (differences (ends M d A false).out (ends M d A true).out).out
  obtain ⟨hc,hw,hs⟩ := build_cost g (n*d) n
  simp only [schedule,g,hc,hw,hs,(he _).1,(he _).2.1,(he _).2.2,
    (hg _ _).1,(hg _ _).2.1,(hg _ _).2.2,mul_one,mul_zero,add_zero,zero_add]
  unfold slots
  rw [sq,sq]
  omega

end MinimaxTesting.Table
