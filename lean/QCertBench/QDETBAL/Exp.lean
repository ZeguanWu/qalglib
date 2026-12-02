import QCertBench.QDETBAL.Power

/-!
# QDETBAL: the semigroup `e^{t𝓛}` and trace preservation

`t ↦ Tr e^{t𝓛}[M]` has derivative `Tr 𝓛[e^{t𝓛}[M]]` (the matrix exponential of the matrix of `𝓛`,
with Mathlib's `hasDerivAt_exp_smul_const'` under the `ℓ^∞` operator norm, whose topology is the
product topology of the definition). Hence the claim `TraceGenerator`: `e^{t𝓛}` is
trace-preserving for all `t ≥ 0` exactly when `𝓛†[I] = 0` (CKBG23 p. 15: "the infinitesimal
exponential map `e^{ε𝓛}[·] = [·] + ε𝓛[·] + O(ε²)[·]` is trace-preserving, thus the leading order term
must satisfy `𝓛†[I] = 0`").
-/

namespace QCertBench.QDETBAL

open Matrix QCertBench.CPTP

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The algebra isomorphism of the standard basis, `Module.End ℂ (Matrix X X ℂ) ≃ Matrix (X × X) (X × X) ℂ`. -/
abbrev endEquiv : (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) ≃ₐ[ℂ] Matrix (X × X) (X × X) ℂ :=
  LinearMap.toMatrixAlgEquiv (Matrix.stdBasis ℂ X X)

theorem superExp_eq (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    superExp L = endEquiv.symm (NormedSpace.exp (endEquiv L)) :=
  rfl

/-- `e^{0} = id`. -/
theorem superExp_zero : superExp (0 : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) = LinearMap.id := by
  rw [superExp_eq, map_zero, NormedSpace.exp_zero, map_one]
  rfl

/-- The linear functional `N ↦ Tr((endEquiv⁻¹ N)[M])`. -/
def trAt (M : Matrix X X ℂ) : Matrix (X × X) (X × X) ℂ →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap X ℂ ℂ ∘ₗ LinearMap.applyₗ M ∘ₗ
    (endEquiv (X := X)).symm.toLinearMap

theorem trAt_apply (M : Matrix X X ℂ) (N : Matrix (X × X) (X × X) ℂ) :
    trAt M N = trace ((endEquiv (X := X)).symm N M) :=
  rfl

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `d/dt Tr e^{t𝓛}[M] = Tr 𝓛[e^{t𝓛}[M]]`. -/
theorem hasDerivAt_trace_superExp (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (M : Matrix X X ℂ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => trace (superExp ((s : ℂ) • L) M))
      (trace (L (superExp ((t : ℂ) • L) M))) t := by
  have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • endEquiv L))
      (endEquiv L * NormedSpace.exp (t • endEquiv L)) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (endEquiv L) t
  have h := ((LinearMap.toContinuousLinearMap (trAt (X := X) M)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t hexp
  convert h using 1
  · funext s
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      LinearMap.coe_toContinuousLinearMap', trAt_apply, superExp_eq, map_smul, Complex.coe_smul]
  · rw [superExp_eq, map_smul, Complex.coe_smul]
    show _ = trace ((endEquiv (X := X)).symm (endEquiv L * NormedSpace.exp (t • endEquiv L)) M)
    rw [map_mul, AlgEquiv.symm_apply_apply, Module.End.mul_apply]

/-- **The claim `TraceGenerator`.** -/
theorem generatesTracePreserving_iff (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    GeneratesTracePreserving L ↔ hsAdjoint L 1 = 0 := by
  rw [hsAdjoint_one_eq_zero_iff]
  constructor
  · intro h M
    have hd := hasDerivAt_trace_superExp L M 0
    simp only [Complex.ofReal_zero, zero_smul, superExp_zero, LinearMap.id_apply] at hd
    have hw : HasDerivWithinAt (fun s : ℝ => trace (superExp ((s : ℂ) • L) M)) 0
        (Set.Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (trace M)).congr ?_ ?_
      · intro s hs
        exact h s hs M
      · exact h 0 le_rfl M
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hw
  · intro h t _ M
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => trace (superExp ((s : ℂ) • L) M)) 0 s := by
      intro s
      have := hasDerivAt_trace_superExp L M s
      rwa [h] at this
    have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa [superExp_zero] using hconst

end

end QCertBench.QDETBAL
