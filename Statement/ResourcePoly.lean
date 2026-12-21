import Statement
import Statement.SamplingBits

/-! Polynomial bounds on integer resource counts. The size parameter
is an explicit function of the numerical inputs, including precision. -/
set_option autoImplicit false
namespace MinimaxTesting.Resource

def Poly {α : Type} (size f : α → ℕ) : Prop :=
  ∃ k : ℕ, ∀ x, f x ≤ (size x+2)^k

namespace Poly
variable {α β : Type} {s f g : α → ℕ}

theorem const (s : α → ℕ) (a : ℕ) : Poly s (fun _ => a) := by
  refine ⟨a,fun x => (Nat.lt_two_pow_self (n := a)).le.trans ?_⟩
  exact Nat.pow_le_pow_left (by omega) _

theorem input (h : ∀ x, f x ≤ s x) : Poly s f :=
  ⟨1,fun x => by simpa using (h x).trans (Nat.le_add_right _ 2)⟩

theorem mono (hf : Poly s f) (h : ∀ x, g x ≤ f x) : Poly s g := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,fun x => (h x).trans (hk x)⟩

theorem add (hf : Poly s f) (hg : Poly s g) : Poly s (fun x => f x + g x) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l + 1,fun x => ?_⟩
  have hp : 0 < s x + 2 := by omega
  have h₁ := (hk x).trans (Nat.pow_le_pow_right hp (le_max_left k l))
  have h₂ := (hl x).trans (Nat.pow_le_pow_right hp (le_max_right k l))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans (by rw [← Nat.mul_two]; gcongr; omega)

theorem mul (hf : Poly s f) (hg : Poly s g) : Poly s (fun x => f x * g x) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,fun x => by rw [pow_add]; exact Nat.mul_le_mul (hk x) (hl x)⟩

theorem pow (hf : Poly s f) (j : ℕ) : Poly s (fun x => f x ^ j) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k*j,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (hk x) j⟩

theorem bits (hf : Poly s f) : Poly s (fun x => Prefix.width (f x)) :=
  (hf.add (const _ 1)).mono fun _ => (Prefix.width_bounds _).2

theorem comp {t : β → ℕ} {a : β → α}
    (hf : Poly s f) (ha : Poly t (fun x => s (a x))) : Poly t (fun x => f (a x)) := by
  obtain ⟨k,hk⟩ := hf
  exact ((ha.add (const _ 2)).pow k).mono fun x => hk _

end Poly
end MinimaxTesting.Resource
