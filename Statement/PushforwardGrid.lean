import Statement
import Statement.DensityGrid

/-! A finite index for each scalar grid value, with a separate symbol for zero. -/
set_option autoImplicit false
namespace MinimaxTesting.Prefix
noncomputable section

variable {M d : ℕ}

/-- Code zero decodes to zero. Positive code `k+1` decodes to the level of exponent `k`. -/
def level (β t : ℝ) {d : ℕ} (k : Fin (d+2)) : ℝ :=
  if k.val = 0 then 0 else t * β^(k.val - 1)

/-- If the top threshold is missed, shift the remaining positive codes up one place. -/
private def shift (k : Fin (d+2)) : Fin (d+3) :=
  if k.val = 0 then 0 else k.succ

private theorem level_shift (β t : ℝ) (k : Fin (d+2)) :
    level β t (shift k) = level β (t*β) k := by
  by_cases h : k.val = 0
  · simp [level, shift, h]
  · simp [level, shift, h]
    rw [mul_assoc t, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

/-- Test thresholds in the same order as `Power.grid`, including ties. -/
def digit (β : ℝ) : (d : ℕ) → ℝ → ℝ → Fin (d+2)
  | 0, t, x => if t ≤ x then 1 else 0
  | d+1, t, x => if t ≤ x then 1 else shift (digit β d (t*β) x)

theorem digit_measurable (β : ℝ) (d : ℕ) (t : ℝ) : Measurable (digit β d t) := by
  induction d generalizing t with
  | zero =>
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  | succ d ih =>
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const ((measurable_of_finite (shift (d := d))).comp (ih (t*β)))

theorem level_digit (β : ℝ) (d : ℕ) (t x : ℝ) :
    level β t (digit β d t x) = Power.grid β d t x := by
  induction d generalizing t with
  | zero => by_cases h : t ≤ x <;> simp [digit, level, Power.grid, h]
  | succ d ih =>
    by_cases h : t ≤ x
    · simp [digit, level, Power.grid, h]
    · simp only [digit, Power.grid, ite_eq_right h, level_shift, ih]

/-- Any enumeration of all vectors of scalar codes is allowed. -/
abbrev Code (M d : ℕ) := Fin ((d+2)^M) ≃ (Fin M → Fin (d+2))

/-- A concrete enumeration in base `d+2`. -/
def radix (M d : ℕ) : Code M d := finFunctionFinEquiv.symm

def decode (β : ℝ) (e : Code M d) (x : Fin ((d+2)^M)) (i : Fin M) : ℝ :=
  level β M (e x i)

theorem decode_bounds {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (e : Code M d)
    (x : Fin ((d+2)^M)) (i : Fin M) : decode β e x i ∈ Set.Icc (0:ℝ) M := by
  unfold decode level
  split
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · exact ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ.1 _),
      mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hβ.1 hβ.2)⟩

end
end MinimaxTesting.Prefix
