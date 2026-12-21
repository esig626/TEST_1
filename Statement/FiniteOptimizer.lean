import Statement
import Statement.NormalizedOptimization

/-! A finite optimizer for a distribution of likelihood vectors. -/
set_option autoImplicit false
namespace MinimaxTesting.MW
noncomputable section
variable {M D : ℕ}

theorem avg_bound (w : Weights M) {f g : Fin M → ℝ} {c : ℝ}
    (h : ∀ i, f i ≤ g i + c) : avg w f ≤ avg w g + c := by
  have he : avg w f ≤ avg w (fun i => g i + c) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonnegative i)
  simpa only [avg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w.sum_one, one_mul] using he

theorem avg_le (w : Weights M) {f : Fin M → ℝ} {c : ℝ}
    (h : ∀ i, f i ≤ c) : avg w f ≤ c := by
  have he : avg w f ≤ avg w (fun _ => c) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonnegative i)
  simpa only [avg, ← Finset.sum_mul, w.sum_one, one_mul] using he

theorem swap (w : Weights M) (π : Weights D) (r : Fin D → Fin M → ℝ) :
    avg w (fun i => avg π (fun j => r j i)) = avg π (fun j => avg w (r j)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

def objective (π : Weights D) (z : Fin D → Fin M → ℝ) (w : Weights M) :=
  avg π (fun j => Power.normalized w (z j))

def direction (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (π : Weights D) (z : Fin D → Fin M → ℝ) (w : Weights M) (i : Fin M) :=
  avg π (fun j => pull η (Power.gain (smooth hM hη w) (z j)) i)

theorem direction_props (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (π : Weights D) (z : Fin D → Fin M → ℝ) (hz : ∀ j i, 0 ≤ z j i)
    (w : Weights M) :
    let F := objective π z
    let g := direction hM hη π z w
    (∀ i, g i ∈ Set.Icc (0 : ℝ) (M/η)) ∧
      avg w g = F (smooth hM hη w) ∧ (∀ v, F (smooth hM hη v) ≤ avg v g) ∧
      F w ≤ F (smooth hM hη w) + η ∧ F w ≤ 1 := by
  have h (j : Fin D) := mix_support hM hη w (hz j)
  have hn : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0,hM⟩, Finset.mem_univ _⟩
  let r (j : Fin D) := pull η (Power.gain (smooth hM hη w) (z j))
  refine ⟨fun i => ⟨avg_nonneg π fun j => ((h j).1 i).1,
    avg_le π fun j => ((h j).1 i).2⟩, (swap w π r).trans ?_,
    fun v => le_trans ?_ (swap v π r).symm.le,
    avg_bound π fun j => sub_le_iff_le_add.mp (h j).2.2.2.1,
    avg_le π fun j => (Power.normalize w (hz j) hn).1.2⟩
  · exact congrArg (avg π) (funext fun j => (h j).2.1)
  · exact Finset.sum_le_sum (s := Finset.univ) fun j _ => mul_le_mul_of_nonneg_left
      ((h j).2.2.1 v) (π.nonnegative j)

def start (hM : 0 < M) : Weights M where
  val _ := (M : ℝ)⁻¹
  nonnegative _ := by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hM.ne')

def run (hM : 0 < M) (α : ℝ) (hα : 0 < α) (G : Weights M → Fin M → ℝ)
    (hg : ∀ w i, 0 ≤ G w i) : ℕ → Weights M
  | 0 => start hM
  | t+1 => let w := run hM α hα G hg t
           step w (G w) (hg w) α hα

theorem optimize (hM : 0 < M) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (π : Weights D) (z : Fin D → Fin M → ℝ) (hz : ∀ j i, 0 ≤ z j i)
    (G : Weights M → Fin M → ℝ) (hg : ∀ w i, 0 ≤ G w i)
    (hb : ∀ w i, G w i ≤ M/η)
    (ha : ∀ w i, |G w i - direction hM hη π z w i| ≤ η)
    (N : ℕ) (hN : 0 < N) (hsteps : Real.log M ≤ (η^2 / M) * η * N) :
    let w := run hM (η^2/M) (by have := hη.1; positivity) G hg
    let y := estimate w (fun t => G (w t)) N
    let F := objective π z
    sSup (Set.range F) - 4 * η ≤ y ∧ y ≤ sSup (Set.range F) + η := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hp := hη.1
  let α : ℝ := η^2/M
  have hα : 0 < α := by unfold α; positivity
  let w := run hM α hα G hg
  let F := objective π z
  let U := fun v => F (smooth hM hη v)
  have h (v) := direction_props hM hη π z hz v
  have hF (v) : F v ≤ 1 := (h v).2.2.2.2
  have hU (v) : U v ≤ 1 := hF _
  have hsup (v : Weights M) : supports U v (G v) η := by
    constructor
    · intro b
      exact ((h v).2.2.1 b).trans (avg_bound b fun i => by
        linarith [(abs_le.mp (ha v i)).1])
    · rw [show U v = avg v (direction hM hη π z v) from (h v).2.1.symm]
      exact avg_bound v fun i => by linarith [(abs_le.mp (ha v i)).2]
  have hgain (t i) : α * G (w t) i ≤ η := by
    refine (mul_le_mul_of_nonneg_left (hb _ _) hα.le).trans_eq ?_
    unfold α
    field_simp
  have hh := estimate_bound U hU w (fun t => G (w t)) (fun t => hg (w t))
    α hα (fun _ => rfl) (fun _ => rfl) η ⟨hp.le,hη.2⟩ hgain N hN hsteps
    (fun t _ => hsup (w t))
  have h1 : sSup (Set.range U) ≤ sSup (Set.range F) := by
    apply csSup_le ⟨_, Set.mem_range_self (start hM)⟩
    rintro _ ⟨v,rfl⟩
    exact le_csSup ⟨1, by rintro _ ⟨x,rfl⟩; exact hF x⟩ (Set.mem_range_self (smooth hM hη v))
  have h2 : sSup (Set.range F) ≤ sSup (Set.range U) + η := by
    apply csSup_le ⟨_, Set.mem_range_self (start hM)⟩
    rintro _ ⟨v,rfl⟩
    exact (h v).2.2.2.1.trans (add_le_add_left
      (le_csSup ⟨1, by rintro _ ⟨x,rfl⟩; exact hU x⟩ (Set.mem_range_self v)) η)
  change sSup (Set.range F) - 4 * η ≤ estimate w (fun t => G (w t)) N ∧
    estimate w (fun t => G (w t)) N ≤ sSup (Set.range F) + η
  constructor <;> linarith [hh.1,hh.2]

end
end MinimaxTesting.MW
