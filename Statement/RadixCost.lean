import Statement
import Statement.Radix
import Statement.RegisterCost

/-! Arithmetic charged for the vector passed to `Work.advance`. The evaluator
recomputes the position and base for each coordinate of every letter.
It eagerly evaluates both alternatives of each selection and includes the
multiplication of the running product by its first factor. -/
set_option autoImplicit false

namespace MinimaxTesting.Work.Radix
open Prefix (Pairs)
open Register.Count

variable {M n d : ℕ}

/-- A comparison and a subtraction, reading both arguments once. -/
def eraseIndex (i k : E ℕ) : E ℕ :=
  let r := sub (input k.1) (input 1)
  (if k.1 < i.1 then k.1 else r.1,i.2 + k.2 + r.2 + 1)

/-- A single comparison with both alternatives already evaluated. -/
def select (i j : Fin M) (a b : E ℕ) : E ℕ :=
  (if i = j then a.1 else b.1,a.2 + b.2 + 1)

def locate (p : Pairs M) (k : Fin M) : E ℕ :=
  let i := input p.1.val
  let j := input p.2.val
  let t := input k.val
  let r := eraseIndex (eraseIndex i j) (eraseIndex i t)
  select p.1 p.2 t (select k p.1 (sub (input M) (input 1))
    (select k p.2 (sub (input M) (input 2)) r))

theorem locate_spec (p : Pairs M) (k : Fin M) :
    locate p k = (position p k,11) := rfl

def readDigit (p : Pairs M) (x : Fin ((d+2)^M)) (k : Fin M) : E ℕ :=
  let b := add (input d) (input 2)
  let t := locate p k
  let q := binary (fun u v : ℕ => u / v) (input x.val) (power (input b.1) t.1)
  let r := binary (fun u v : ℕ => u % v) q (input b.1)
  (r.1,r.2 + b.2 + t.2)

theorem readDigit_spec (p : Pairs M) (x : Fin ((d+2)^M)) (k : Fin M) :
    readDigit p x k = ((codes M d p x k).val,position p k + 14) := by
  rw [digit_formula]
  apply Prod.ext
  · rfl
  · simp only [readDigit, locate_spec, add, input, binary, power]
    omega

/-- Evaluate the nonzero branch even if the digit is zero. -/
def scale (M d J t : ℕ) : E ℕ :=
  let a := sub (input t) (input 1)
  let b := sub (input d) (input a.1)
  let y := mul (input M) (mul (power (input J) a.1)
    (power (add (input J) (input 1)) b.1))
  (if t = 0 then 0 else y.1, a.2 + b.2 + y.2 + 1)

theorem scale_spec (M J : ℕ) (t : Fin (d+2)) :
    scale M d J t.val = (component J M t,d+6) := by
  apply Prod.ext
  · rfl
  · simp only [scale,sub,mul,power,add,input,binary]
    omega

def factor (J : ℕ) (p : Pairs M) (x : Fin ((d+2)^M)) (k : Fin M) : E ℕ :=
  let z := readDigit p x k
  let y := scale M d J z.1
  (y.1,z.2 + y.2)

theorem factor_spec (J : ℕ) (p : Pairs M) (x : Fin ((d+2)^M)) (k : Fin M) :
    factor J p x k = (component J M (codes M d p x k), position p k + 14 + (d+6)) := by
  simp only [factor, readDigit_spec, scale_spec]

def multiply (f : Fin n → E ℕ) : E ℕ :=
  (∏ i, (f i).1, ∑ i, ((f i).2 + 1))

def evaluate (J : ℕ) (x : Data M d n) : E (Vector ℕ M) :=
  pack fun k => multiply fun i => factor J x.1 (x.2 i) k

theorem evaluate_spec (_hM : 2 ≤ M) (J : ℕ) (x : Data M d n) :
    (evaluate J x).1 = vector J (codes M d) x ∧
    (evaluate J x).2 ≤ M * (n * (d + M + 20)) := by
  constructor
  · simp only [evaluate,pack,multiply,factor_spec,vector]
  · simp only [evaluate,pack,multiply,factor_spec]
    calc
      _ ≤ ∑ _ : Fin M, ∑ _ : Fin n, (d + M + 20) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
        have h := position_lt x.1 k
        omega
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Bounds on powers used to decode the index, on the quotient before taking
its remainder, on both branches of the component computation (including the
zero digit), and on partial products in any order. -/
def Space (J : ℕ) (x : Data M d n) : Prop :=
  (∀ k, let r := position x.1 k
    r < M ∧ (∀ u ≤ r, (d+2)^u ≤ (d+2)^M) ∧
    ∀ i, let a := (readDigit x.1 (x.2 i) k).1 - 1
      (x.2 i).val / (d+2)^r < (d+2)^M ∧
      a ≤ d ∧
      (∀ u ≤ a, J^u ≤ (J+1)^d) ∧
      (∀ u ≤ d-a, (J+1)^u ≤ (J+1)^d) ∧
      J^a * (J+1)^(d-a) ≤ (J+1)^d ∧
      M * (J^a * (J+1)^(d-a)) ≤ M * (J+1)^d ∧
      (factor J x.1 (x.2 i) k).1 ≤ M * (J+1)^d) ∧
  ∀ k (S : Finset (Fin n)),
    (∏ i ∈ S, (factor J x.1 (x.2 i) k).1) ≤ (J+1)^(n*d)*M^n

theorem space (hM : 2 ≤ M) (J : ℕ) (x : Data M d n) : Space J x := by
  have hs (t : Fin (d+2)) :
      J^(t.val - 1) * (J+1)^(d-(t.val-1)) ≤ (J+1)^d := by
    have ht : t.val-1 ≤ d := by omega
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ J) _)).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le ht])
  have hf (k : Fin M) (i : Fin n) : (factor J x.1 (x.2 i) k).1 ≤ M * (J+1)^d := by
    simp only [factor_spec, component]
    split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ (hs _)
  constructor
  · intro k r
    have hr : r < M := position_lt _ _
    refine ⟨hr, fun u hu => Nat.pow_le_pow_right (by omega) (hu.trans hr.le), ?_⟩
    intro i
    rw [readDigit_spec]
    let t := codes M d x.1 (x.2 i) k
    have ht : t.val-1 ≤ d := by omega
    refine ⟨(Nat.div_le_self _ _).trans_lt (x.2 i).isLt,ht,?_,?_,hs t,
      Nat.mul_le_mul_left _ (hs t),hf k i⟩
    · intro u hu
      exact (Nat.pow_le_pow_left (Nat.le_succ J) _).trans
        (Nat.pow_le_pow_right (by omega) (hu.trans ht))
    · intro u hu
      exact Nat.pow_le_pow_right (by omega) (hu.trans (Nat.sub_le _ _))
  · intro k S
    have hm : 0 < M := by omega
    have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
    calc
      _ ≤ ∏ _i ∈ S, M * (J+1)^d :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hf k i)
      _ = (M * (J+1)^d)^S.card := Finset.prod_const _
      _ ≤ (M * (J+1)^d)^n := Nat.pow_le_pow_right (by positivity) hc
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm d n, Nat.mul_comm]

/-- Joint replay target. The same code family works for every length and
grid parameter. The evaluation and all bounds include the diagonal. -/
def Guarantees : Prop :=
  ∀ {M : ℕ}, 2 ≤ M → ∀ d,
    (∀ p : Pairs M, p.1 ≠ p.2 → Convolution.Ordered (codes M d p) p.1 p.2) ∧
    (∀ (p : Pairs M) x k,
      (codes M d p x k).val = x.val / (d+2)^position p k % (d+2) ∧
      readDigit p x k = ((codes M d p x k).val,position p k + 14) ∧
      position p k < M) ∧
    ∀ {n : ℕ} (J : ℕ) (x : Data M d n),
      ((evaluate J x).1 = vector J (codes M d) x ∧
       (evaluate J x).2 ≤ M * (n * (d + M + 20))) ∧ Space J x

theorem guarantees : Guarantees := by
  intro M hM d
  exact ⟨ordered hM d,fun p x k => ⟨digit_formula p x k,readDigit_spec p x k,position_lt p k⟩,
    fun J x => ⟨evaluate_spec hM J x,space hM J x⟩⟩

end MinimaxTesting.Work.Radix
