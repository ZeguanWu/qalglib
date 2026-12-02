import QCertBench.QDETBAL.Statement
import QCertBench.CPTP.Basic
import QCertBench.FIDELITY.Basic

/-!
# QDETBAL: sanity checks (not part of the proof)

* `mpow` is the matrix power: `ρ^{1/2}` is the project's square root `cfc Real.sqrt`, squares to
  `ρ ⪰ 0`, and `ρ^1 = ρ`.
* The hypotheses of `GibbsFixedPoint` hold together: the maximally mixed state is a normalized
  full-rank state, `0` generates a trace-preserving map, and both `0` and the nonzero generator
  `𝓛[M] = Tr(M)ρ − M` satisfy `ρ`-detailed balance for it.
* The hypotheses of `TemmeCriterion` hold together: the identity channel obeys (25) for every
  orthonormal basis and every weights.
* `norm22` is not trivial: `‖id‖_{2−2} = 1`.
* QDETBAL-1: TOVPV09's Lemma (fixed point) as printed, without trace preservation, is false.
-/

namespace QCertBench.QDETBAL.Sanity

open Matrix QCertBench.CPTP QCertBench.DENSITY QCertBench.QDETBAL
open scoped ComplexOrder

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Matrix powers -/

/-- `ρ^{1/2}` is the project's square root `cfc Real.sqrt` (items TRACEDIST, FIDELITY). -/
theorem mpow_half (ρ : Matrix X X ℂ) : mpow ρ (1 / 2) = cfc Real.sqrt ρ := by
  unfold mpow
  congr 1
  funext x
  exact (Real.sqrt_eq_rpow x).symm

/-- `ρ^{1/2} ρ^{1/2} = ρ` for `ρ ⪰ 0`. -/
theorem mpow_half_mul_self {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) :
    mpow ρ (1 / 2) * mpow ρ (1 / 2) = ρ := by
  rw [mpow_half]
  exact FIDELITY.sqrt_mul_sqrt hρ

/-- `ρ^1 = ρ` for Hermitian `ρ`. -/
theorem mpow_one {ρ : Matrix X X ℂ} (hρ : ρ.IsHermitian) : mpow ρ 1 = ρ := by
  unfold mpow
  simp only [Real.rpow_one]
  exact cfc_id' ℝ ρ hρ.isSelfAdjoint

/-! ### The maximally mixed state -/

/-- The maximally mixed state `I/|X|`. -/
def maxMixed (X : Type*) [Fintype X] [DecidableEq X] : Matrix X X ℂ :=
  algebraMap ℝ (Matrix X X ℂ) (Fintype.card X : ℝ)⁻¹

theorem algebraMap_eq_smul (r : ℝ) :
    algebraMap ℝ (Matrix X X ℂ) r = ((r : ℂ)) • (1 : Matrix X X ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext a b
  simp [Matrix.one_apply]

theorem maxMixed_isDensity [Nonempty X] : IsDensity (maxMixed X) ∧ (maxMixed X).PosDef := by
  have hc : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ := by positivity
  have hpd : (maxMixed X).PosDef := by
    rw [maxMixed, algebraMap_eq_smul]
    have h1 : ((((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ)) • (1 : Matrix X X ℂ) =
        (Fintype.card X : ℝ)⁻¹ • (1 : Matrix X X ℂ) := by
      ext a b
      simp
    rw [h1]
    exact Matrix.PosDef.one.smul hc
  refine ⟨⟨hpd.posSemidef, ?_⟩, hpd⟩
  rw [maxMixed, algebraMap_eq_smul, trace_smul, trace_one, smul_eq_mul]
  have : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

/-- `(I/|X|)^s = |X|^{−s} I`. -/
theorem mpow_maxMixed (s : ℝ) :
    mpow (maxMixed X) s = ((((Fintype.card X : ℝ)⁻¹ ^ s : ℝ) : ℂ)) • (1 : Matrix X X ℂ) := by
  unfold mpow maxMixed
  rw [cfc_algebraMap, algebraMap_eq_smul]

/-! ### Detailed balance holds for some generators -/

/-- `𝓛[M] = Tr(M) ρ − M`, the generator of the depolarizing semigroup towards `ρ`. -/
def depol (ρ : Matrix X X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun M := trace M • ρ - M
  map_add' M N := by
    rw [trace_add, add_smul]
    abel
  map_smul' c M := by
    rw [trace_smul, smul_eq_mul, mul_smul, smul_sub]
    rfl

/-- A map `Ψ` with `⟨Ψ N, M⟩ = ⟨N, Φ M⟩` for all `N`, `M` is `Φ†` (item CPTP's `AdjointMap`). -/
theorem hsAdjoint_eq_of {Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ}
    (h : ∀ N M : Matrix X X ℂ, HELSTROM.hsInner (Ψ N) M = HELSTROM.hsInner N (Φ M)) :
    hsAdjoint Φ = Ψ :=
  ((adjointMap X X Φ).2 Ψ h).symm

/-- The discriminant of `𝓛[M] = Tr(M)ρ − M` at the maximally mixed state is `𝓛` itself. -/
theorem discriminant_depol [Nonempty X] :
    discriminant (maxMixed X) (depol (maxMixed X)) = depol (maxMixed X) := by
  have hc : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ := by positivity
  have hk : ((((Fintype.card X : ℝ)⁻¹ ^ (-(1 / 4) : ℝ) : ℝ)) : ℂ) *
      ((((Fintype.card X : ℝ)⁻¹ ^ (1 / 4 : ℝ) : ℝ)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hc]
    norm_num
  ext1 Y
  simp only [discriminant, LinearMap.comp_apply, sandwich, LinearMap.coe_mk, AddHom.coe_mk,
    mpow_maxMixed, depol]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_smul,
    smul_sub, smul_smul, smul_eq_mul]
  generalize ((((Fintype.card X : ℝ)⁻¹ ^ (-(1 / 4) : ℝ) : ℝ)) : ℂ) = k1 at hk ⊢
  generalize ((((Fintype.card X : ℝ)⁻¹ ^ (1 / 4 : ℝ) : ℝ)) : ℂ) = k2 at hk ⊢
  have e : ∀ t : ℂ, k1 * (k1 * (k2 * k2 * t)) = t := fun t => by
    linear_combination ((k1 * k2 + 1) * t) * hk
  have e1 : k1 * (k1 * (k2 * k2)) = 1 := by linear_combination (k1 * k2 + 1) * hk
  rw [e, e1, one_smul]

/-- `𝓛[M] = Tr(M)ρ − M` satisfies `ρ`-detailed balance at the maximally mixed state; it is
trace-annihilating and annihilates the state. -/
theorem detailedBalance_depol [Nonempty X] :
    IsDetailedBalance (maxMixed X) (depol (maxMixed X)) ∧
      (∀ M, trace (depol (maxMixed X) M) = 0) ∧ depol (maxMixed X) (maxMixed X) = 0 := by
  obtain ⟨hd, hpd⟩ := maxMixed_isDensity (X := X)
  refine ⟨⟨hd, hpd, ?_⟩, ?_, ?_⟩
  · rw [discriminant_depol]
    refine hsAdjoint_eq_of fun N M => ?_
    have hH : (maxMixed X)ᴴ = maxMixed X := hpd.isHermitian.eq
    simp only [depol, LinearMap.coe_mk, AddHom.coe_mk, HELSTROM.hsInner, conjTranspose_sub,
      conjTranspose_smul, hH, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      trace_sub, trace_smul, smul_eq_mul, ← trace_conjTranspose]
    rw [maxMixed, algebraMap_eq_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_smul,
      smul_eq_mul, trace_conjTranspose]
    ring
  · intro M
    simp only [depol, LinearMap.coe_mk, AddHom.coe_mk, trace_sub, trace_smul, hd.2, smul_eq_mul,
      mul_one, sub_self]
  · simp only [depol, LinearMap.coe_mk, AddHom.coe_mk, hd.2, one_smul, sub_self]

/-- `𝓛[M] = Tr(M)ρ − M` is not the zero map when `X` has two elements. -/
theorem depol_ne_zero [Nontrivial X] : depol (maxMixed X) ≠ 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  intro h
  have h1 := LinearMap.congr_fun h (Matrix.single a b 1)
  have h2 := congr_fun (congr_fun h1 a) b
  simp only [depol, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.zero_apply] at h2
  rw [maxMixed, algebraMap_eq_smul] at h2
  simp [hab] at h2

/-- `e^{0} = id`. -/
theorem superExp_zero : superExp (0 : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) = LinearMap.id := by
  unfold superExp
  rw [map_zero, NormedSpace.exp_zero, map_one]
  rfl

/-- `0` generates a trace-preserving map. -/
theorem generatesTP_zero : GeneratesTracePreserving (0 : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) := by
  intro t _ M
  rw [smul_zero, superExp_zero]
  rfl

/-- **The hypotheses of `GibbsFixedPoint` hold together**, for every nonempty `X`. -/
theorem gibbsFixedPoint_hypotheses [Nonempty X] :
    GeneratesTracePreserving (0 : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) ∧
      IsDetailedBalance (maxMixed X) 0 := by
  obtain ⟨hd, hpd⟩ := maxMixed_isDensity (X := X)
  refine ⟨generatesTP_zero, hd, hpd, ?_⟩
  have h0 : discriminant (maxMixed X) (0 : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) = 0 := by
    ext1 Y
    simp [discriminant]
  rw [h0]
  exact hsAdjoint_eq_of fun N M => by simp [HELSTROM.hsInner]

/-! ### TOVPV09: the identity channel obeys (25) -/

omit [DecidableEq X] in
/-- `⟨u| |v⟩⟨w| |z⟩ = ⟨u, v⟩⟨w, z⟩`. -/
theorem braket_outer (u v w z : EuclideanSpace ℂ X) :
    braket u (outer v w) z = inner ℂ u v * inner ℂ w z := by
  simp only [braket, outer, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply,
    PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [RCLike.star_def]
  ring

omit [DecidableEq X] in
/-- **The identity channel obeys (25)** for every orthonormal basis and every weights. -/
theorem basisCondition_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (p : ι → ℝ) :
    BasisCondition (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) b p := by
  intro i j n m
  have ho := orthonormal_iff_ite.1 b.orthonormal
  simp only [LinearMap.id_apply, braket_outer, ho]
  by_cases hin : i = n <;> by_cases hmj : m = j
  · subst hin hmj
    simp
  · simp [hmj]
  · simp [hin]
  · simp [hin, hmj]

/-- The identity channel has the Kraus operator `I`. -/
theorem isKrausRep_id :
    IsKrausRep (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (fun _ : Fin 1 => 1)
      (fun _ : Fin 1 => 1) := by
  intro M
  simp

/-- **The hypotheses of `TemmeCriterion` hold together**: the standard basis of `ℂ^X`, the uniform
distribution and the identity channel. -/
theorem temmeCriterion_hypotheses [Nonempty X] :
    (∀ _x : X, 0 ≤ (1 / Fintype.card X : ℝ)) ∧ ∑ _x : X, (1 / Fintype.card X : ℝ) = 1 ∧
      IsKrausRep (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (fun _ : Fin 1 => 1)
        (fun _ : Fin 1 => 1) ∧
      BasisCondition (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
        (EuclideanSpace.basisFun X ℂ) (fun _ => 1 / Fintype.card X) := by
  refine ⟨fun _ => by positivity, ?_, isKrausRep_id, basisCondition_id _ _⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-! ### `‖·‖_{2−2}` -/

omit [DecidableEq X] in
/-- `‖id‖_{2−2} = 1`. -/
theorem norm22_id [Nonempty X] : norm22 (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) = 1 := by
  unfold norm22
  have h : LinearMap.toContinuousLinearMap
      ((hsVec : Matrix X X ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (X × X)).toLinearMap ∘ₗ LinearMap.id ∘ₗ
        hsVec.symm.toLinearMap) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (X × X)) := by
    ext v
    simp
  rw [h, ContinuousLinearMap.norm_id]

/-! ### QDETBAL-1: TOVPV09's fixed-point lemma needs trace preservation -/

/-- On one level, `1^{1/2} = 1`. -/
theorem mpow_one_one (s : ℝ) : mpow (1 : Matrix (Fin 1) (Fin 1) ℂ) s = 1 := by
  unfold mpow
  rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ) = algebraMap ℝ _ 1 from (map_one _).symm,
    cfc_algebraMap, Real.one_rpow]

/-- **TOVPV09 §6, Lemma (fixed point), as printed, is false** (QDETBAL-1): the state `σ = 1` on one
level and the completely positive map `ℰ[ρ] = AρA†` with `A = √2 I` obey quantum detailed balance,
but `ℰ[σ] = 2σ ≠ σ`. The lemma's proof uses `∑_μ A_μ†A_μ = I`, which is trace preservation. -/
theorem temmeFixedPoint_printed_false :
    ¬ ∀ (σ : Matrix (Fin 1) (Fin 1) ℂ) (E : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
      (r : ℕ) (A : Fin r → Matrix (Fin 1) (Fin 1) ℂ),
      IsKrausRep E A A → IsQuantumDetailedBalance σ E → E σ = σ := by
  intro h
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * star ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hK : IsKrausRep ((2 : ℂ) • LinearMap.id : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] _)
      (fun _ : Fin 1 => ((Real.sqrt 2 : ℝ) : ℂ) • 1) (fun _ : Fin 1 => ((Real.sqrt 2 : ℝ) : ℂ) • 1) := by
    intro M
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Finset.univ_unique, Finset.sum_singleton,
      conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    rw [mul_comm, hs]
  have hD : IsDensity (1 : Matrix (Fin 1) (Fin 1) ℂ) := ⟨PosSemidef.one, by simp⟩
  have hQ : IsQuantumDetailedBalance (1 : Matrix (Fin 1) (Fin 1) ℂ)
      ((2 : ℂ) • LinearMap.id) := by
    refine ⟨hD, hsAdjoint_eq_of fun N M => ?_⟩
    simp only [inducedMap, mpow_one_one, LinearMap.comp_apply, sandwich, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.one_mul, Matrix.mul_one, LinearMap.smul_apply, LinearMap.id_apply,
      HELSTROM.hsInner, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      smul_eq_mul]
    rw [show star (2 : ℂ) = 2 by simp]
  have h1 := h 1 _ 1 _ hK hQ
  have h2 := congr_fun (congr_fun h1 0) 0
  simp at h2

end

end QCertBench.QDETBAL.Sanity
