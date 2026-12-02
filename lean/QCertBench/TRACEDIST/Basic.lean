import QCertBench.TRACEDIST.Statement
import QCertBench.DENSITY.Basic

/-!
# TRACEDIST: the trace norm through the spectrum

Lemmas about `traceNorm` that later items can reuse, and the proofs of the claims `TraceNorm`
and `Hermitian` of `QCertBench.TRACEDIST.Statement`:
* `trace_cfc`: `Tr f(H) = ∑_j f(λ_j)` for a Hermitian `H` and any `f : ℝ → ℝ`;
* `traceNorm_eq_sum_sqrt`: `‖A‖₁ = ∑_j √μ_j`, with `μ_j` the eigenvalues of `A*A`;
* `traceNorm_eq_sum_singularValues`: `‖A‖₁` is the sum of Mathlib's singular values of `A`;
* `traceNorm_of_isHermitian`: `‖X‖₁ = ∑_j |λ_j|` for Hermitian `X`;
* `trace_mul_self_of_isHermitian`: `Tr X² = ∑_j λ_j²` for Hermitian `X`.
-/

namespace QCertBench.TRACEDIST

open Matrix QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Tr f(H) = ∑_j f(λ_j)` for a Hermitian `H` with eigenvalues `λ_j` (spectral theorem). -/
lemma trace_cfc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    trace (cfc f H) = ∑ j, ((f (hH.eigenvalues j) : ℝ) : ℂ) := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, one_mul, trace_diagonal]
  rfl

/-- `Tr X² = ∑_j λ_j²` for a Hermitian `X`. -/
lemma trace_mul_self_of_isHermitian {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    trace (X * X) = ∑ j, ((hX.eigenvalues j ^ 2 : ℝ) : ℂ) := by
  have h : cfc (fun x : ℝ => x ^ 2) X = X * X := by
    rw [cfc_pow_id X 2 hX.isSelfAdjoint, sq]
  rw [← h, trace_cfc hX]

/-- `√(X*X) = |X|` for a Hermitian `X`, so `‖X‖₁ = ∑_j |λ_j|`. -/
lemma traceNorm_of_isHermitian {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    traceNorm X = ∑ j, |hX.eigenvalues j| := by
  have h1 : Xᴴ * X = cfc (fun x : ℝ => x ^ 2) X := by
    rw [cfc_pow_id X 2 hX.isSelfAdjoint, sq, hX.eq]
  have h2 : cfc Real.sqrt (Xᴴ * X) = cfc (fun x : ℝ => |x|) X := by
    rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X hX.isSelfAdjoint]
    congr 1
    funext x
    exact Real.sqrt_sq_eq_abs x
  rw [traceNorm, h2, trace_cfc hX, Complex.re_sum]
  simp

end Spectral

section Rectangular

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- `‖A‖₁ = ∑_j √μ_j`, with `μ_j` the eigenvalues of `A*A` (TQI (1.181)). -/
lemma traceNorm_eq_sum_sqrt (A : Matrix m n ℂ) :
    traceNorm A = ∑ j, √((isHermitian_conjTranspose_mul_self A).eigenvalues j) := by
  rw [traceNorm, trace_cfc (isHermitian_conjTranspose_mul_self A), Complex.re_sum]
  simp

/-- `Tr √(A*A)` is real: it is `‖A‖₁`. -/
lemma trace_sqrt_eq_traceNorm (A : Matrix m n ℂ) :
    trace (cfc Real.sqrt (Aᴴ * A)) = (traceNorm A : ℂ) := by
  rw [traceNorm_eq_sum_sqrt, trace_cfc (isHermitian_conjTranspose_mul_self A),
    Complex.ofReal_sum]

/-- The eigenvalues of a symmetric map depend only on the map, and a change of the dimension
equation only reindexes them. -/
lemma sum_eigenvalues_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S T : E →ₗ[ℂ] E} (hST : S = T) (hS : S.IsSymmetric)
    (hT : T.IsSymmetric) {k : ℕ} (hk : Module.finrank ℂ E = k) (g : ℝ → ℝ) :
    ∑ i, g (hS.eigenvalues rfl i) = ∑ i, g (hT.eigenvalues hk i) := by
  subst hST
  subst hk
  rfl

variable [DecidableEq m]

/-- `toEuclideanLin (A*A) = (toEuclideanLin A)* ∘ toEuclideanLin A`. -/
lemma toEuclideanLin_conjTranspose_mul_self (A : Matrix m n ℂ) :
    toEuclideanLin (Aᴴ * A) = LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint]
  exact toLpLin_mul_same _ _ _

/-- **TQI (1.181)**: `‖A‖₁` is the sum of the singular values of `A`. -/
lemma traceNorm_eq_sum_singularValues (A : Matrix m n ℂ) :
    traceNorm A = (toEuclideanLin A).singularValues.sum fun _ s => s := by
  set T := toEuclideanLin A
  have hsupp : T.singularValues.support ⊆
      Finset.range (Module.finrank ℂ (EuclideanSpace ℂ n)) := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    rw [Finset.mem_range]
    by_contra h
    exact hi (T.singularValues_of_finrank_le (not_lt.1 h))
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), ← Fin.sum_univ_eq_sum_range]
  simp_rw [T.singularValues_fin rfl]
  rw [traceNorm_eq_sum_sqrt,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))]
  simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply, IsHermitian.eigenvalues₀]
  exact (sum_eigenvalues_congr (toEuclideanLin_conjTranspose_mul_self A).symm _ _
    finrank_euclideanSpace Real.sqrt).symm

end Rectangular

/-- **The claim `TraceNorm`** (TQI (1.181); NC (9.11)). -/
theorem traceNorm_claim : TraceNorm := fun _ _ _ _ _ _ A =>
  ⟨trace_sqrt_eq_traceNorm A, traceNorm_eq_sum_singularValues A⟩

/-- **The claim `Hermitian`** (the block; the library's edge to `spectral`). -/
theorem hermitian_claim : Hermitian := fun _ _ _ =>
  ⟨fun _ hX => traceNorm_of_isHermitian hX, fun _ _ hρ hσ =>
    ⟨hρ.1.isHermitian.sub hσ.1.isHermitian, fun h => by rw [traceDist, traceNorm_of_isHermitian h]⟩⟩

end

end QCertBench.TRACEDIST
