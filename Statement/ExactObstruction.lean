import Statement
import Statement.ExactTrace
import Statement.ReliabilityBinary

/-! A query lower bound and a finite recovery method for the hard family. -/
set_option autoImplicit false
namespace MinimaxTesting.Reliability
noncomputable section
variable {d k : ℕ}

def Plan.acquire {l : ℕ} : {m : ℕ} → (Fin m → Query d) →
    ((Fin m → ℝ) → Plan d l) → Plan d (l+m)
  | 0, _, cont => cont Fin.elim0
  | _+1, q, cont => Plan.ask (q 0) (fun y =>
      Plan.acquire (fun i => q i.succ) (fun z => cont (Fin.cons y z)))

theorem Plan.run_acquire (o : Query d → ℝ) {l m : ℕ}
    (q : Fin m → Query d) (cont : (Fin m → ℝ) → Plan d l) :
    (Plan.acquire q cont).run o = (cont (fun i => o (q i))).run o := by
  induction m with
  | zero =>
    have h : (Fin.elim0 : Fin 0 → ℝ) = (fun i => o (q i)) := by funext i; exact i.elim0
    rw [Plan.acquire,h]
  | succ m ih =>
    rw [Plan.acquire, Plan.run, ih]
    have h : (Fin.cons (o (q 0)) (fun i => o (q i.succ)) : Fin (m+1) → ℝ) =
        fun i => o (q i) := by
      funext i
      cases i using Fin.cases <;> simp
    exact congrArg (fun z => (cont z).run o) h

/-- A fixed nonadaptive 2d-query plan. Its queries do not need to know r. -/
def recoverPlan (d : ℕ) : Plan d (0+d+d) :=
  Plan.acquire massQuery (fun m =>
    Plan.acquire (l := 0) errorQuery (fun e =>
      Plan.stop (∑ i, ∑ j, min (e i * m j) (m i * e j))))

theorem recoverPlan_correct (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2))
    (w : Weights d) :
    (recoverPlan d).run (value (binary r hr w)) = (binary r hr w).minimaxRisk := by
  rw [binary_risk, ← recovery_cost r hr w]
  unfold recoverPlan
  rw [Plan.run_acquire]
  unfold recover
  simp [Plan.run_acquire, Plan.run]

theorem indistinguishable {c : ℝ} (hc : 0 < c)
    (hk : 2 * ((k : ℝ) + 2) < c * (d : ℝ)) :
    ∃ (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d),
      ∀ P : Plan d k, ∃ v : Weights d,
        P.run (value (binary r hr v)) = P.run (value (binary r hr w)) ∧
        (binary r hr w).minimaxRisk < c * (binary r hr v).minimaxRisk := by
  obtain ⟨r,hr,w,h⟩ := blind_trace hc hk
  refine ⟨r,hr,w,fun P => ?_⟩
  obtain ⟨v,he,hlt⟩ := h P
  refine ⟨v,he,?_⟩
  rw [binary_risk,binary_risk]
  exact hlt

def passes (E : Experiment (Fin d × Fin 2) 2 2) (y : ℝ) : Prop :=
  1 - Real.sqrt (1 - E.minimaxRisk) ≤ y ∧ y ≤ E.minimaxRisk

theorem lower (hk : 4 * (k + 2) < d) :
    ∃ (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)),
      ∀ P : Plan d k, ∃ w, ¬ passes (binary r hr w) (P.run (value (binary r hr w))) := by
  have hd : 4 * ((k : ℝ) + 2) < d := by exact_mod_cast hk
  obtain ⟨r,hr,w,h⟩ := indistinguishable (by norm_num : (0 : ℝ) < 1/2)
    (by linarith : 2 * ((k : ℝ) + 2) < 1/2 * d)
  refine ⟨r,hr,fun P => ?_⟩
  obtain ⟨v,hv,hlt⟩ := h P
  by_contra! ha
  have hl := (ha v).1
  rw [hv] at hl
  linarith [(ha w).2,(binary r hr v).sqrt_accuracy]

theorem obstruction :
    (∀ {d k : ℕ} {c : ℝ}, 0 < c → 2 * ((k : ℝ) + 2) < c * (d : ℝ) →
      ∃ (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d),
        ∀ P : Plan d k, ∃ v : Weights d,
          P.run (value (binary r hr v)) = P.run (value (binary r hr w)) ∧
          (binary r hr w).minimaxRisk < c * (binary r hr v).minimaxRisk) ∧
    (∀ {d k : ℕ}, 4 * (k + 2) < d →
      ∃ (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)),
        ∀ P : Plan d k, ∃ w, ¬ passes (binary r hr w) (P.run (value (binary r hr w)))) ∧
    (∀ {d : ℕ} (r : Fin d → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1/2)) (w : Weights d),
      (recoverPlan d).run (value (binary r hr w)) = (binary r hr w).minimaxRisk) :=
  ⟨fun hc hk => indistinguishable hc hk, fun hk => lower hk, fun r hr w => recoverPlan_correct r hr w⟩

end
end MinimaxTesting.Reliability
