import Statement.Theorem4.Target

/-! Product probabilities for samples with at most two exceptional coordinates. -/
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal

namespace MinimaxTesting.Theorem4.Patterns
noncomputable section

variable {X : Type*} {n : ℕ}

private theorem prod_outside {M : Type*} [CommMonoid M] (g : Fin n → M)
    (I : Finset (Fin n)) (b : M) (h : ∀ i ∉ I, g i = b) :
    ∏ i, g i = b ^ (n - I.card) * ∏ i ∈ I, g i := by
  rw [← Finset.prod_mul_prod_compl I, mul_comm]
  have hc : ∏ i ∈ Iᶜ, g i = ∏ _i ∈ Iᶜ, b :=
    Finset.prod_congr rfl fun i hi => h i (Finset.mem_compl.mp hi)
  rw [hc, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

theorem prod_one {M : Type*} [CommMonoid M] (f : X → M)
    {z : Sample X n} {b : X} {i : Fin n} (h : ∀ j, j ≠ i → z j = b) :
    ∏ j, f (z j) = f b ^ (n - 1) * f (z i) := by
  have he := prod_outside (fun j => f (z j)) {i} (f b)
    (fun j hj => congrArg f (h j (by simpa using hj)))
  simpa using he

theorem prod_two {M : Type*} [CommMonoid M] (f : X → M)
    {z : Sample X n} {b : X} {i j : Fin n} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → z k = b) :
    ∏ k, f (z k) = f b ^ (n - 2) * f (z i) * f (z j) := by
  have he := prod_outside (fun k => f (z k)) {i,j} (f b)
    (fun k hk => congrArg f (h k (by simp at hk; exact hk.1) (by simp at hk; exact hk.2)))
  simpa [hij, mul_assoc] using he

private def box (b : X) (S : Set X) (I : Finset (Fin n)) : Set (Sample X n) :=
  Set.univ.pi (fun i => if i ∈ I then S else {b})

private def hits (b : X) (S : Set X) (k : ℕ) : Set (Sample X n) :=
  ⋃ I ∈ Finset.univ.powersetCard k, box b S I

private theorem mem_box {b : X} {S : Set X} {I : Finset (Fin n)} {z : Sample X n} :
    z ∈ box b S I ↔ (∀ i ∈ I, z i ∈ S) ∧ ∀ i ∉ I, z i = b := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [ite_eq_left hi] using h i (Set.mem_univ i)
    · intro i hi
      simpa only [ite_eq_right hi, Set.mem_singleton_iff] using h i (Set.mem_univ i)
  · rintro ⟨h₁,h₂⟩ i _
    by_cases hi : i ∈ I
    · simpa only [ite_eq_left hi] using h₁ i hi
    · simpa only [ite_eq_right hi, Set.mem_singleton_iff] using h₂ i hi

private theorem mem_hits {b : X} {S : Set X} {k : ℕ} {z : Sample X n} :
    z ∈ hits b S k ↔ ∃ I : Finset (Fin n), I.card = k ∧ z ∈ box b S I := by
  simp only [hits, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    exists_prop]

private theorem box_uniq {b : X} {S T : Set X} {I J : Finset (Fin n)}
    {z : Sample X n} (hS : b ∉ S) (hT : b ∉ T)
    (hI : z ∈ box b S I) (hJ : z ∈ box b T J) : I = J := by
  obtain ⟨h₁,h₂⟩ := mem_box.mp hI
  obtain ⟨h₃,h₄⟩ := mem_box.mp hJ
  ext i
  constructor
  · intro hi
    by_contra hj
    exact hS ((h₄ i hj) ▸ h₁ i hi)
  · intro hj
    by_contra hi
    exact hT ((h₂ i hi) ▸ h₃ i hj)

private theorem disjoint_hits {b : X} {S T : Set X} {k l : ℕ}
    (hS : b ∉ S) (hT : b ∉ T) (hkl : k ≠ l) :
    Disjoint (hits (n := n) b S k) (hits b T l) := by
  refine Set.disjoint_left.mpr ?_
  intro z hi hj
  obtain ⟨I, rfl, hI⟩ := mem_hits.mp hi
  obtain ⟨J, rfl, hJ⟩ := mem_hits.mp hj
  exact hkl (congrArg Finset.card (box_uniq hS hT hI hJ))

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
variable (R : Measure X) [IsProbabilityMeasure R]

private theorem meas (S : Set (Sample X n)) : MeasurableSet S :=
  (Set.to_countable S).measurableSet

omit [MeasurableSingletonClass X] [Countable X] in
private theorem mass_box (b : X) (S : Set X) (I : Finset (Fin n)) :
    (Measure.pi (fun _ : Fin n => R)).real (box b S I) =
      R.real S ^ I.card * R.real {b} ^ (n - I.card) := by
  rw [measureReal_def, box, Measure.pi_pi, ENNReal.toReal_prod]
  let g (i : Fin n) := R.real (if i ∈ I then S else {b})
  change ∏ i, g i = _
  have he : ∀ i ∉ I, g i = R.real {b} := fun i hi => by simp [g, hi]
  have hi : ∏ i ∈ I, g i = ∏ _i ∈ I, R.real S :=
    Finset.prod_congr rfl fun i hi => by simp [g, hi]
  rw [prod_outside g I _ he, hi, Finset.prod_const, mul_comm]

private theorem mass_hits {b : X} {S : Set X} (hS : b ∉ S) (k : ℕ) :
    (Measure.pi (fun _ : Fin n => R)).real (hits b S k) =
      n.choose k * R.real S ^ k * R.real {b} ^ (n - k) := by
  have hd : Set.PairwiseDisjoint (↑((Finset.univ : Finset (Fin n)).powersetCard k) : Set (Finset (Fin n)))
      (box b S) := by
    intro I _ J _ hne
    exact Set.disjoint_left.mpr fun z hi hj => hne (box_uniq hS hS hi hj)
  rw [hits, measureReal_biUnion_finset hd (fun _ _ => meas _)]
  have h := Finset.sum_congr (s₁ := Finset.univ.powersetCard k)
    (f := fun I : Finset (Fin n) => (Measure.pi (fun _ : Fin n => R)).real (box b S I))
    (g := fun _ => R.real S ^ k * R.real {b} ^ (n - k)) rfl
    (fun I hi => by rw [mass_box, (Finset.mem_powersetCard.mp hi).2])
  rw [h, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, mul_assoc]

variable {b x y : X} {S : Set X} {A : Set (Sample X n)}

private def pairs (b x y : X) : Set (Sample X n) :=
  hits b ({x,y} : Set X) 2 \ hits b ({y} : Set X) 2

private theorem mass_pairs (hx : x ≠ b) (hy : y ≠ b) (hxy : x ≠ y) :
    (Measure.pi (fun _ : Fin n => R)).real (pairs b x y) =
      n.choose 2 * (R.real {x} ^ 2 + 2 * R.real {x} * R.real {y}) * R.real {b} ^ (n - 2) := by
  have hsub : hits (n := n) b {y} 2 ⊆ hits b {x,y} 2 := by
    intro z hz
    obtain ⟨I,hI,hz⟩ := mem_hits.mp hz
    obtain ⟨h₁,h₂⟩ := mem_box.mp hz
    exact mem_hits.mpr ⟨I,hI,mem_box.mpr
      ⟨fun i hi => Set.mem_insert_of_mem _ (h₁ i hi),h₂⟩⟩
  have hpair : R.real {x,y} = R.real {x} + R.real {y} := by
    rw [← Set.singleton_union, measureReal_union (by simp [hxy]) (measurableSet_singleton y)]
  rw [pairs, measureReal_sdiff hsub (meas _), mass_hits R (by simp [Ne.symm hx, Ne.symm hy]),
      mass_hits R (by simp [Ne.symm hy]), hpair]
  ring

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
private theorem zero_sub (h : (fun _ => b) ∈ A) : hits b (∅ : Set X) 0 ⊆ A := by
  intro z hz
  obtain ⟨I, hi, hb⟩ := mem_hits.mp hz
  have hi' := Finset.card_eq_zero.mp hi
  have he : z = fun _ => b := funext fun i => (mem_box.mp hb).2 i (by simp [hi'])
  exact he.symm ▸ h

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
private theorem one_sub (h : ∀ z : Sample X n, ∀ i, z i ∈ S →
    (∀ j, j ≠ i → z j = b) → z ∈ A) : hits b S 1 ⊆ A := by
  intro z hz
  obtain ⟨I, hi, hb⟩ := mem_hits.mp hz
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hi
  obtain ⟨h₁,h₂⟩ := mem_box.mp hb
  exact h z i (h₁ i (by simp)) (fun j hj => h₂ j (by simpa using hj))

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
private theorem two_sub (h : ∀ z : Sample X n, ∀ i j, i ≠ j → z i = x →
    z j ∈ ({x,y} : Set X) → (∀ k, k ≠ i → k ≠ j → z k = b) → z ∈ A) :
    pairs b x y ⊆ A := by
  intro z hz
  obtain ⟨I, hi, hb⟩ := mem_hits.mp hz.1
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hi
  obtain ⟨h₁,h₂⟩ := mem_box.mp hb
  have hi' := h₁ i (by simp)
  have hj' := h₁ j (by simp)
  have he : ∀ k, k ≠ i → k ≠ j → z k = b :=
    fun k hki hkj => h₂ k (by simp [hki, hkj])
  by_cases hx : z i = x
  · exact h z i j hij hx hj' he
  by_cases hx' : z j = x
  · exact h z j i hij.symm hx' hi' (fun k hkj hki => he k hki hkj)
  exfalso
  apply hz.2
  refine mem_hits.mpr ⟨{i,j},hi,mem_box.mpr ⟨?_,h₂⟩⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact (Set.mem_insert_iff.mp hi').resolve_left hx
  · exact (Set.mem_insert_iff.mp hj').resolve_left hx'

private theorem mass_zero_one (hS : b ∉ S) :
    (Measure.pi (fun _ : Fin n => R)).real
        (hits b (∅ : Set X) 0 ∪ hits b S 1) =
      R.real {b} ^ n + n * R.real S * R.real {b} ^ (n - 1) := by
  rw [measureReal_union (disjoint_hits (by simp) hS (by decide)) (meas _),
    mass_hits R (by simp), mass_hits R hS]
  simp

/-- Any one exceptional observation from S, with all other entries fixed. -/
theorem one (hS : b ∉ S)
    (h : ∀ z : Sample X n, ∀ i, z i ∈ S → (∀ j, j ≠ i → z j = b) → z ∈ A) :
    n * R.real S * R.real {b} ^ (n - 1) ≤
      (Measure.pi (fun _ : Fin n => R)).real A := by
  have hc := measureReal_mono (μ := Measure.pi (fun _ : Fin n => R)) (one_sub h)
  rw [mass_hits R hS] at hc
  simpa using hc

/-- The all-bulk observation and all samples with one exception. -/
theorem zero_one (hS : b ∉ S) (h₀ : (fun _ => b) ∈ A)
    (h : ∀ z : Sample X n, ∀ i, z i ∈ S → (∀ j, j ≠ i → z j = b) → z ∈ A) :
    R.real {b} ^ n + n * R.real S * R.real {b} ^ (n - 1) ≤
      (Measure.pi (fun _ : Fin n => R)).real A := by
  rw [← mass_zero_one R hS]
  exact measureReal_mono (Set.union_subset (zero_sub h₀) (one_sub h))

/-- The ordered two-exception patterns xx, xy and yx, with every other entry b. -/
theorem two (hx : x ≠ b) (hy : y ≠ b) (hxy : x ≠ y)
    (h : ∀ z : Sample X n, ∀ i j, i ≠ j → z i = x → z j ∈ ({x,y} : Set X) →
      (∀ k, k ≠ i → k ≠ j → z k = b) → z ∈ A) :
    n.choose 2 * (R.real {x} ^ 2 + 2 * R.real {x} * R.real {y}) * R.real {b} ^ (n - 2) ≤
      (Measure.pi (fun _ : Fin n => R)).real A := by
  rw [← mass_pairs R hx hy hxy]
  exact measureReal_mono (two_sub h)

/-- The three disjoint counts can be added, even when x and y belong to S. -/
theorem all (hS : b ∉ S) (hx : x ≠ b) (hy : y ≠ b) (hxy : x ≠ y)
    (h₀ : (fun _ => b) ∈ A)
    (h₁ : ∀ z : Sample X n, ∀ i, z i ∈ S → (∀ j, j ≠ i → z j = b) → z ∈ A)
    (h₂ : ∀ z : Sample X n, ∀ i j, i ≠ j → z i = x → z j ∈ ({x,y} : Set X) →
      (∀ k, k ≠ i → k ≠ j → z k = b) → z ∈ A) :
    R.real {b} ^ n + n * R.real S * R.real {b} ^ (n - 1) +
        n.choose 2 * (R.real {x} ^ 2 + 2 * R.real {x} * R.real {y}) * R.real {b} ^ (n - 2) ≤
      (Measure.pi (fun _ : Fin n => R)).real A := by
  have hbx : b ∉ ({x,y} : Set X) := by simp [Ne.symm hx, Ne.symm hy]
  have hd : Disjoint (hits (n := n) b (∅ : Set X) 0 ∪ hits b S 1) (pairs b x y) := by
    apply Disjoint.mono_right (show pairs (n := n) b x y ⊆ hits b {x,y} 2 from
      fun _ h => h.1)
    exact Set.disjoint_union_left.mpr
      ⟨disjoint_hits (by simp) hbx (by decide), disjoint_hits hS hbx (by decide)⟩
  rw [← mass_zero_one R hS, ← mass_pairs R hx hy hxy, ← measureReal_union hd (meas _)]
  exact measureReal_mono (Set.union_subset (Set.union_subset (zero_sub h₀) (one_sub h₁))
    (two_sub h₂))

end
end MinimaxTesting.Theorem4.Patterns
