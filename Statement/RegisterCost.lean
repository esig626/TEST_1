import Statement
import Statement.WorkState
import Statement.GainSize

/-! Integer operation counts for an evaluation of Work.advance. In particular
the numerator sum recomputes every tick, and mass is computed twice per trial.
The evaluation is eager even on zero mass and on a failing sign test. -/
set_option autoImplicit false

namespace MinimaxTesting.Work.Register
open MW.GainInt
variable {M : ℕ}

namespace Count

/-- The second component adds charges for a straight-line integer schedule.
Reads, storage and loop indexing are separate from the arithmetic. -/
abbrev E (α : Type) := α × ℕ

def input {α : Type} (x : α) : E α := (x,0)

def binary {α β : Type} (f : α → α → β) (x y : E α) : E β :=
  (f x.1 y.1,x.2 + y.2 + 1)

def add := binary (fun x y : ℕ => x + y)
def sub := binary (fun x y : ℕ => x - y)
def mul := binary (fun x y : ℕ => x * y)
def low := binary (min : ℕ → ℕ → ℕ)
def le := binary (fun x y : ℕ => decide (x ≤ y))

/-- Multiply the accumulator, initially one, by the stored base n times. -/
def power (x : E ℕ) (n : ℕ) : E ℕ := (x.1^n,x.2 + n)

/-- One accumulator addition per term, including the first. -/
def sum (s : Finset (Fin M)) (f : Fin M → E ℕ) : E ℕ :=
  (∑ i ∈ s, (f i).1, ∑ i ∈ s, ((f i).2 + 1))

def pair (b : Fin M → ℕ) : E ℕ :=
  sum Finset.univ fun i =>
    sum (Finset.univ.erase i) fun j => low (input (b i)) (input (b j))

def co (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) : E ℕ :=
  mul (add (mul (mul (input M) (sub (input Q) (input 1))) (input (a i)))
    (input d)) (input (b i))

/-- p, p−1 and p(p−1) take three arithmetic operations. The remaining
three are tests for zero mass and zero threshold, and Boolean selection. -/
def trial (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) (k : ℕ) : E Bool :=
  let p := M + 2
  let X := co Q d a b
  let A := mul (mul (input 2) (input Q)) (input (b i))
  let B := mul (input k) (pair b)
  let H := pair b
  let S := sum Finset.univ fun j => power (X j) p
  let L := mul (power (input A.1) p) (power (X i) (p * (p-1)))
  let R := mul (power (sub (input A.1) (input B.1)) p) (power S (p-1))
  let C := binary Bool.and (le (input B.1) (input A.1)) (le L R)
  (if H.1 = 0 then decide (k = 0) else C.1, A.2 + B.2 + H.2 + C.2 + 6)

theorem pair_spec (b : Fin M → ℕ) :
    pair b = (mass b, M * ((M - 1) * 2 + 1)) := by
  simp only [pair, sum, low, binary, input, mass, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]

def trialOps (M : ℕ) : ℕ :=
  let p := M + 2
  2 * (M * ((M - 1) * 2 + 1)) + M * (p + 6) + p * (p-1) + 2*p + (p-1) + 20

theorem trial_spec (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) (k : ℕ) :
    trial Q d a b i k = (accepts Q d a b i k,trialOps M) := by
  apply Prod.ext
  · simp only [trial, pair_spec, accepts, check, co, sum, power, binary, input, mul,
      le, add, sub]
    split
    · rfl
    · apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      rfl
  · simp only [trial, pair_spec, trialOps, co, sum, power, binary, input, mul, le, add, sub,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-- A digit shift (1 shifted left by h) and addition per trial. -/
def seek (f : ℕ → E Bool) : ℕ → ℕ → E ℕ
  | 0, lo => input lo
  | h+1, lo =>
    let mid := lo + 2^h
    let c := f mid
    let r := seek f h (if c.1 then mid else lo)
    (r.1,c.2 + 2 + r.2)

theorem seek_spec (f : ℕ → E Bool) (g : ℕ → Bool) (c : ℕ)
    (hf : ∀ k, f k = (g k,c)) (h lo : ℕ) :
    seek f h lo = (search g h lo,h * (c+2)) := by
  induction h generalizing lo with
  | zero => simp [seek, search, input]
  | succ h ih =>
    simp only [seek, search, hf, ih, Nat.succ_mul, Nat.add_comm (h * (c+2))]

def digits (M Q : ℕ) := (M * Q^2).log2 + 1

/-- Include construction of M Q² by three multiplications, integer log₂
as a primitive and the final addition to obtain the search depth. -/
def digit (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) : E ℕ :=
  let r := seek (trial Q d a b i) (digits M Q) 0
  (r.1,r.2 + 5)

def digitOps (M Q : ℕ) := digits M Q * (trialOps M + 2) + 5

theorem digit_spec (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) :
    digit Q d a b i = (ticks Q d a b i,digitOps M Q) := by
  unfold digit
  rw [seek_spec _ _ _ (trial_spec Q d a b i)]
  rfl

def rawNum (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) : E ℕ :=
  add (mul (mul (input M) (sub (input Q) (input 1))) (digit Q d a b i))
    (sum Finset.univ (digit Q d a b))

def numOps (M Q : ℕ) := digitOps M Q + M * (digitOps M Q + 1) + 4

theorem rawNum_spec (Q d : ℕ) (a b : Fin M → ℕ) (i : Fin M) :
    rawNum Q d a b i = (numerator Q d a b i,numOps M Q) := by
  simp only [rawNum, digit_spec, add, mul, sub, input, binary, sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, numOps, numerator]
  congr 1
  ring

/-- Materialize the results of M scalar computations once. -/
def pack (f : Fin M → E ℕ) : E (Vector ℕ M) :=
  (Vector.ofFn (fun i => (f i).1), ∑ i, (f i).2)

def step (Q : ℕ) (u : Register M) (b : Vector ℕ M) : E (Register M) :=
  let a := u.weights.get
  let d := sum Finset.univ fun i => input (a i)
  let D := mul (mul (input d.1) (input M)) (power (input Q) 2)
  let C := rawNum Q d.1 a b.get
  let v := pack fun i => mul (input (a i))
    (add (mul (power (input M) 2) (power (input Q) 4)) (C i))
  let s := sum Finset.univ fun i => mul (input (a i)) (C i)
  let z := add (mul (input u.num) (input D.1)) (mul (input u.den) s)
  let y := mul (input u.den) (input D.1)
  (⟨v.1,z.1,y.1⟩, d.2 + D.2 + v.2 + z.2 + y.2)

def stepOps (M Q : ℕ) := M + 4 + M * (numOps M Q + 9) + M * (numOps M Q + 2) + 4

theorem step_spec (Q : ℕ) (u : Register M) (b : Vector ℕ M) :
    step Q u b = (advance Q u b,stepOps M Q) := by
  apply Prod.ext
  · simp only [step, pack, rawNum_spec, add, mul, input, binary, sum, power, advance,
      score]
    rfl
  · simp only [step, pack, rawNum_spec, add, mul, input, binary, sum, power, stepOps,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

theorem stepOps_le (M Q : ℕ) :
    stepOps M Q ≤ 100 * (M+1)^4 * (digits M Q + 1) := by
  have h : trialOps M ≤ 6*M^2 + 17*M + 30 := by
    unfold trialOps
    dsimp only
    apply le_trans (b := 2 * (M * (M * 2 + 1)) + M * (M + 2 + 6) +
      (M + 2) * (M + 2) + 2 * (M + 2) + (M + 2) + 20)
    · gcongr <;> omega
    · exact le_of_eq (by ring)
  unfold stepOps numOps digitOps
  let f (x : ℕ) := digits M Q * (x + 2) + 5
  let g (x : ℕ) := f x + M * (f x + 1) + 4
  let k (x : ℕ) := M + 4 + M * (g x + 9) + M * (g x + 2) + 4
  apply le_trans (b := k (6*M^2 + 17*M + 30))
  · unfold k g f
    gcongr
  · unfold k g f
    ring_nf
    omega

end Count
end MinimaxTesting.Work.Register
