import Statement
import Statement.FiniteBits

/-! Finite representations for the semantics of an estimator. This representation
is only used to couple outputs. The algorithm does not enumerate its support. -/
set_option autoImplicit false
open scoped Classical
namespace MinimaxTesting.Cap
noncomputable section

def Discrete {α : Type} (L : (α → ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → α),
    (∀ i, 0 ≤ w i) ∧ ∀ f, L f = ∑ i, w i * f (z i)

namespace Discrete
variable {α β : Type}

theorem point (a : α) : Discrete (fun f => f a) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => a,fun _ => zero_le_one,by simp⟩

theorem scale {x : ℝ} {L : (α → ℝ) → ℝ} (hx : 0 ≤ x) (h : Discrete L) :
    Discrete (fun f => x * L f) := by
  obtain ⟨ι,fi,w,z,hw,hz⟩ := h
  refine ⟨ι,fi,fun i => x * w i,z,fun i => mul_nonneg hx (hw i),?_⟩
  intro f
  simp only [hz, Finset.mul_sum,mul_assoc]

theorem map {L : (α → ℝ) → ℝ} (h : Discrete L) (v : α → β) :
    Discrete (fun f => L (fun i => f (v i))) := by
  obtain ⟨ι,fi,w,z,hw,hz⟩ := h
  exact ⟨ι,fi,w,fun i => v (z i),hw,fun _ => hz _⟩

theorem mix {ι : Type} [Fintype ι] {w : ι → ℝ} {L : ι → (α → ℝ) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, Discrete (L i)) :
    Discrete (fun f => ∑ i, w i * L i f) := by
  choose U fi v z hv hz using h
  let : ∀ i, Fintype (U i) := fi
  refine ⟨Sigma U, inferInstance,fun i => w i.1 * v i.1 i.2,fun i => z i.1 i.2,
    fun i => mul_nonneg (hw i.1) (hv _ _),?_⟩
  intro f
  rw [Fintype.sum_sigma]
  simp only [hz, Finset.mul_sum,mul_assoc]

theorem sum {ι : Type} (s : Finset ι) {w : ι → ℝ} {L : ι → (α → ℝ) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, Discrete (L i)) :
    Discrete (fun f => ∑ i ∈ s, w i * L i f) := by
  have he (f) : (∑ i ∈ s, w i * L i f) =
      ∑ i : ↥s, w i * L i f := (Finset.sum_attach s (fun i => w i * L i f)).symm
  simp_rw [he]
  exact mix (w := fun i : ↥s => w i) (L := fun i => L i) (fun i => hw i) (fun i => h i)

theorem bind {L : (α → ℝ) → ℝ} (h : Discrete L)
    (T : α → (β → ℝ) → ℝ) (ht : ∀ a, Discrete (T a)) :
    Discrete (fun f => L (fun a => T a f)) := by
  obtain ⟨ι,fi,w,z,hw,hz⟩ := h
  simp_rw [hz]
  exact mix (L := fun i => T (z i)) hw fun i => ht _

end Discrete
end
end MinimaxTesting.Cap
