import QCertBench.QDRIFT.Basic
import QCertBench.DIAMOND.Main

/-!
# QDRIFT: the norm of the Liouvillian (claim `Generators`, (B3)–(B5))

`(ℒ_K ⊗ 1)(M) = i((K ⊗ 1)M − M(K ⊗ 1))`, and `‖K ⊗ 1‖ ≤ ‖K‖` in the spectral norm, so Hölder (DIAMOND's
`traceNorm_mul_mul_le`) gives `‖(ℒ_K ⊗ 1)(M)‖₁ ≤ 2‖K‖ ‖M‖₁`, that is `‖ℒ_K‖_⋄ ≤ 2‖K‖`.
-/

namespace QCertBench.QDRIFT

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.DIAMOND
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `‖1‖ ≤ 1` in the spectral norm (also for the empty index type). -/
lemma norm_one_le' {n : Type*} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
  rw [conjTranspose_one, Matrix.one_mul] at h
  have h0 := norm_nonneg (1 : Matrix n n ℂ)
  nlinarith

/-- `‖K ⊗ 1‖ ≤ ‖K‖` in the spectral norm: `K ⊗ 1` acts as `K` on each slice of a vector. -/
lemma norm_kronecker_one_le (K : Matrix X X ℂ) (Z : Type*) [Fintype Z] [DecidableEq Z] :
    ‖K ⊗ₖ (1 : Matrix Z Z ℂ)‖ ≤ ‖K‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (K ⊗ₖ (1 : Matrix Z Z ℂ))]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun v => ?_
  have hv : ∀ x z, (Matrix.toEuclideanCLM (𝕜 := ℂ) (K ⊗ₖ (1 : Matrix Z Z ℂ)) v).ofLp (x, z) =
      (K *ᵥ fun x' => v.ofLp (x', z)) x := by
    intro x z
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, one_apply]
  have hz : ∀ z, ∑ x, ‖(K *ᵥ fun x' => v.ofLp (x', z)) x‖ ^ 2 ≤
      ‖K‖ ^ 2 * ∑ x, ‖v.ofLp (x, z)‖ ^ 2 := by
    intro z
    have h := Matrix.l2_opNorm_mulVec K (WithLp.toLp 2 fun x' => v.ofLp (x', z))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
    simpa using h2
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ⊗ₖ (1 : Matrix Z Z ℂ)) v‖ ^ 2 ≤
      (‖K‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    simp_rw [hv]
    exact hz z
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- `(ℒ_K ⊗ 1)(M) = i((K ⊗ 1)M − M(K ⊗ 1))`. -/
lemma tensorId_liou (K : Matrix X X ℂ) (Z : Type*) [Fintype Z] [DecidableEq Z]
    (M : Matrix (X × Z) (X × Z) ℂ) :
    tensorId (liou K) Z M =
      Complex.I • ((K ⊗ₖ (1 : Matrix Z Z ℂ)) * M - M * (K ⊗ₖ (1 : Matrix Z Z ℂ))) := by
  ext p q
  simp [tensorId_apply, liou_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    one_apply]

/-- `‖(ℒ_K ⊗ 1)(M)‖₁ ≤ 2‖K‖ ‖M‖₁`. -/
lemma traceNorm_tensorId_liou_le (K : Matrix X X ℂ) (Z : Type*) [Fintype Z] [DecidableEq Z]
    (M : Matrix (X × Z) (X × Z) ℂ) :
    traceNorm (tensorId (liou K) Z M) ≤ 2 * ‖K‖ * traceNorm M := by
  rw [tensorId_liou, traceNorm_smul, Complex.norm_I, one_mul]
  set A := K ⊗ₖ (1 : Matrix Z Z ℂ)
  have hA : ‖A‖ ≤ ‖K‖ := norm_kronecker_one_le K Z
  have h1n := norm_one_le' (n := X × Z)
  have hM := traceNorm_nonneg M
  have h1 : traceNorm (A * M) ≤ ‖K‖ * traceNorm M := by
    have h := traceNorm_mul_mul_le A 1 M
    rw [conjTranspose_one, Matrix.mul_one] at h
    calc traceNorm (A * M) ≤ ‖A‖ * ‖(1 : Matrix (X × Z) (X × Z) ℂ)‖ * traceNorm M := h
      _ ≤ ‖K‖ * 1 * traceNorm M := by gcongr
      _ = ‖K‖ * traceNorm M := by ring
  have h2 : traceNorm (M * A) ≤ ‖K‖ * traceNorm M := by
    have h := traceNorm_mul_mul_le (1 : Matrix (X × Z) (X × Z) ℂ) Aᴴ M
    rw [conjTranspose_conjTranspose, Matrix.one_mul, l2_opNorm_conjTranspose] at h
    calc traceNorm (M * A) ≤ ‖(1 : Matrix (X × Z) (X × Z) ℂ)‖ * ‖A‖ * traceNorm M := h
      _ ≤ 1 * ‖K‖ * traceNorm M := by gcongr
      _ = ‖K‖ * traceNorm M := by ring
  calc traceNorm (A * M - M * A) ≤ traceNorm (A * M) + traceNorm (M * A) := by
        rw [sub_eq_add_neg]
        exact (traceNorm_add_le _ _).trans_eq (by rw [traceNorm_neg])
    _ ≤ ‖K‖ * traceNorm M + ‖K‖ * traceNorm M := add_le_add h1 h2
    _ = 2 * ‖K‖ * traceNorm M := by ring

/-- **(B3), (B5), first inequality**: `‖ℒ_K‖_⋄ ≤ 2‖K‖`. -/
lemma diamondNorm_liou_le (K : Matrix X X ℂ) : diamondNorm (liou K) ≤ 2 * ‖K‖ :=
  inducedTraceNorm_le (by positivity) fun M => traceNorm_tensorId_liou_le K X M

/-- **The claim `Generators`.** -/
theorem generators : Generators :=
  ⟨fun _ _ _ K => diamondNorm_liou_le K, fun _ _ _ _ _ h Hs hd => ⟨liou_ham h Hs, norm_ham_le hd⟩⟩

end

end QCertBench.QDRIFT
