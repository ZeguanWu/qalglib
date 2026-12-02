import QCertBench.APPROXMONO.Chernoff

/-!
# APPROXMONO: a family of signs exists for every `s`

`s` independent fair coins. Theorem 3.3 is about polynomials, so its proof needs one probability space
on which to apply Theorem 3.2. This also shows that the hypotheses of the probabilistic claims can
hold.
-/

namespace QCertBench.APPROXMONO

open MeasureTheory ProbabilityTheory ENNReal

noncomputable section

/-- A fair coin on `Bool`. -/
def coin : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- `s` independent fair coins. -/
def coins (s : ℕ) : Measure (Fin s → Bool) := Measure.pi fun _ => coin

instance (s : ℕ) : IsProbabilityMeasure (coins s) := by
  unfold coins; infer_instance

/-- The hypotheses of every claim can hold, for every `s`. -/
theorem isSignFamily_coins (s : ℕ) :
    IsSignFamily (coins s) (fun (i : Fin s) (ω : Fin s → Bool) => signVal (ω i)) := by
  have heval : ∀ (i : Fin s) (A : Set Bool),
      coins s {ω | ω i ∈ A} = coin A := by
    intro i A
    have h := (measurePreserving_eval (fun _ : Fin s => coin) i).measure_preimage
      (MeasurableSet.of_discrete (s := A)).nullMeasurableSet
    exact h
  refine ⟨fun i => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · exact (measurable_of_countable signVal).comp (measurable_pi_apply i)
  · exact iIndepFun_pi (X := fun _ b => signVal b) fun _ => (measurable_of_countable _).aemeasurable
  · have : {ω : Fin s → Bool | signVal (ω i) = 1} = {ω | ω i ∈ ({true} : Set Bool)} := by
      ext ω; cases h : ω i <;> simp [signVal, h]
    rw [Measure.real, this, heval]
    simp [coin, ENNReal.toReal_inv]
  · have : {ω : Fin s → Bool | signVal (ω i) = -1} = {ω | ω i ∈ ({false} : Set Bool)} := by
      ext ω; cases h : ω i <;> simp [signVal, h]
    rw [Measure.real, this, heval]
    simp [coin, ENNReal.toReal_inv]

/-- `P[|D| > d] ≤ 2e^{−d²/2s}` as a fraction of the patterns. -/
theorem fraction_abs_gt_le (s d : ℕ) :
    ((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, (if (d : ℤ) < |patternSum σ| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(d : ℝ) ^ 2 / (2 * s)) := by
  have h := isSignFamily_coins s
  rw [← h.prob_eq (fun z => (d : ℤ) < |z|)]
  exact h.prob_abs_gt_le d

end

end QCertBench.APPROXMONO
