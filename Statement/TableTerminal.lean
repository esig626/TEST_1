import Statement
import Statement.TableAccess

/-! Share a vector of terminal factors across all ordered pairs. The counters
below charge mass multiplications and additions after T29, whose preparation
operations and queries are accounted for separately by Table.guarantees. -/
set_option autoImplicit false
namespace MinimaxTesting.Table
open MinimaxTesting.Convolution
open Prefix (Pairs)

structure Eval (α : Type) where
  out : α
  muls : ℕ
  adds : ℕ

variable {b d n M : ℕ} {α : Type}

/-- Count one multiplication by the common base per new power. -/
def powers (b : ℕ) : (m : ℕ) → Eval (Vector ℕ (m+1))
  | 0 => ⟨#v[1],0,0⟩
  | m+1 =>
    let p := powers b m
    ⟨p.out.push (p.out[m] * b),p.muls+1,0⟩

def collect (f : Fin b → Eval α) : (r : ℕ) → r ≤ b → Eval (Vector α r)
  | 0, _ => ⟨#v[],0,0⟩
  | r+1, h =>
    let p := collect f r (Nat.le_of_succ_le h)
    let x := f ⟨r,h⟩
    ⟨p.out.push x.out,p.muls+x.muls,p.adds+x.adds⟩

def sumUp (f : Fin b → ℕ) : (r : ℕ) → r ≤ b → Eval ℕ
  | 0, _ => ⟨0,0,0⟩
  | r+1, h =>
    let p := sumUp f r (Nat.le_of_succ_le h)
    ⟨p.out + f ⟨r,h⟩,0,p.adds+1⟩

def scales (M J n b : ℕ) : Eval (Vector ℕ (b+1)) :=
  let u := powers J b
  let v := powers (J+1) b
  let w := powers M n
  let m := w.out[n]
  let t := collect (fun i : Fin (b+1) =>
    ⟨m * (u.out[i.val] * v.out[b-i.val]),2,0⟩) (b+1) le_rfl
  ⟨t.out,u.muls+v.muls+w.muls+t.muls,u.adds+v.adds+w.adds+t.adds⟩

def factor (z : Vector ℕ (b+1)) (x : Bin b) : ℕ :=
  min z[x.1.val] z[x.2.val]

def tiles (z : Vector ℕ (b+1)) (v : Square b) : Eval (Square b) :=
  collect (fun i : Fin (slots b) =>
    ⟨v[i.val] * factor z (finProdFinEquiv.symm i),1,0⟩) (slots b) le_rfl

structure Prepared (d n : ℕ) where
  cache : Cache d n
  terminal : Square (n*d)
  total : ℕ

def Prepared.weight (g : Prepared d n) (x : Bin (n*d)) : ℕ :=
  read g.terminal x

def finish (z : Vector ℕ (n*d+1)) (G : Cache d n) : Eval (Prepared d n) :=
  let v := tiles z G.rows[n]
  let t := sumUp v.out.get (slots (n*d)) le_rfl
  ⟨⟨G,v.out,t.out⟩,v.muls+t.muls,v.adds+t.adds⟩

structure Pool (M d n : ℕ) where
  pairs : Vector (Option (Prepared d n)) (M*M)
  mass : ℕ

def Pool.get (Q : Pool M d n) (p : Pairs M) : Option (Prepared d n) :=
  Q.pairs.get (finProdFinEquiv p)

def Pool.weight (Q : Pool M d n) (p : Pairs M) : ℕ :=
  ((Q.get p).map Prepared.total).getD 0

def entry (z : Vector ℕ (n*d+1)) (A : Pairs M → ℕ → ℕ) (p : Pairs M) :
    Eval (Option (Prepared d n)) :=
  if p.1 = p.2 then ⟨none,0,0⟩ else
    let g := finish z (schedule M d n (A p)).out
    ⟨some g.out,g.muls,g.adds⟩

def assemble (M d n J : ℕ) (A : Pairs M → ℕ → ℕ) : Eval (Pool M d n) :=
  let z := scales M J n (n*d)
  let v := collect (fun i => entry (d := d) (n := n) z.out A (finProdFinEquiv.symm i))
    (M*M) le_rfl
  let t := sumUp (fun i => ((v.out.get i).map Prepared.total).getD 0) (M*M) le_rfl
  ⟨⟨v.out,t.out⟩,z.muls+v.muls+t.muls,z.adds+v.adds+t.adds⟩

end MinimaxTesting.Table
