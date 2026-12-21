import Statement

namespace MinimaxTesting.Reliability

noncomputable def cost {d : ℕ} (r : Fin d → ℝ) (w : Weights d) : ℝ :=
  ∑ i, ∑ j, w.val i * w.val j * min (r i) (r j)

end MinimaxTesting.Reliability
