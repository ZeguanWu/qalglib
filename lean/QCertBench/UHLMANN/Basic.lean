import QCertBench.UHLMANN.Statement
import QCertBench.FIDELITY.Basic
import QCertBench.HELSTROM.Basic
import QCertBench.DENSITY.Purify

/-!
# UHLMANN: the route lemmas

Lemmas on the way to TQI Theorem 3.22, reusable by later items:
* `traceNorm_congr_gram`: `‖X‖₁ = Tr √(X*X)` depends only on `X*X` (the definition);
* `traceNorm_conjTranspose'`: `‖X*‖₁ = ‖X‖₁` for matrices of any shape, from the singular value
  decomposition (SVD's `exists_outer_pos`, HELSTROM's `traceNorm_eq_sum_of_outer`);
* `norm_trace_le_traceNorm`: `|Tr X| ≤ ‖X‖₁`, one side of TQI (1.182), from the Hölder inequality
  (HELSTROM's `norm_hsInner_le`) with `‖1‖ ≤ 1`;
* `fidelity_mul_conjTranspose`: **TQI Lemma 3.21**, `F(AA*, BB*) = ‖A*B‖₁` for `A, B ∈ L(Y, X)`,
  by Gram identities instead of TQI's block-matrix polar decompositions (ITEM.md R10);
* `inner_vec`: `⟨vec A, vec B⟩ = Tr(A*B)` for DENSITY's `vec` (TQI (1.130)–(1.131) on registers).
-/

namespace QCertBench.UHLMANN

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.FIDELITY QCertBench.TRACEDIST
  QCertBench.SVD QCertBench.HELSTROM
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

section TraceNorm

variable {k m n : Type*} [Fintype k] [Fintype m] [Fintype n] [DecidableEq n]

/-- The trace norm depends only on `X*X`: `‖X‖₁ = Tr √(X*X)` (TQI (1.181)). -/
lemma traceNorm_congr_gram {X : Matrix m n ℂ} {Y : Matrix k n ℂ} (h : Xᴴ * X = Yᴴ * Y) :
    traceNorm X = traceNorm Y := by
  rw [traceNorm, traceNorm, h]

variable [DecidableEq m]

/-- `‖X*‖₁ = ‖X‖₁` for a matrix of any shape: with `X = ∑_j σ_j |v_j⟩⟨w_j|` (SVD),
`X* = ∑_j σ_j |w_j⟩⟨v_j|`, and both trace norms are `∑_j σ_j`. -/
lemma traceNorm_conjTranspose' (X : Matrix m n ℂ) : traceNorm Xᴴ = traceNorm X := by
  obtain ⟨r, σ, v, w, hσ, hv, hw, hX⟩ := exists_outer_pos X
  have hXH : Xᴴ = ∑ j, (σ j : ℂ) • outer (w j) (v j) := by
    rw [hX, conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, conjTranspose_outer, Complex.star_def, Complex.conj_ofReal]
  rw [traceNorm_eq_sum_of_outer X σ v w (fun j => (hσ j).le) hv hw hX,
    traceNorm_eq_sum_of_outer Xᴴ σ w v (fun j => (hσ j).le) hw hv hXH]

end TraceNorm

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖1‖ ≤ 1` for the spectral norm. -/
lemma l2_opNorm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

/-- `|Tr X| ≤ ‖X‖₁`, one side of **TQI (1.182)** (and of NC Lemma 9.5 with `U = 1`): the Hölder
inequality `|⟨1, X⟩| ≤ ‖1‖ ‖X‖₁`. -/
lemma norm_trace_le_traceNorm (X : Matrix ι ι ℂ) : ‖trace X‖ ≤ traceNorm X := by
  have h := norm_hsInner_le (1 : Matrix ι ι ℂ) X
  rw [hsInner, conjTranspose_one, Matrix.one_mul] at h
  calc ‖trace X‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ * traceNorm X := h
    _ ≤ 1 * traceNorm X := mul_le_mul_of_nonneg_right l2_opNorm_one_le (traceNorm_nonneg X)
    _ = traceNorm X := one_mul _

end Trace

section Lemma321

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **TQI Lemma 3.21**, (3.140): `F(AA*, BB*) = ‖A*B‖₁` for `A, B ∈ L(Y, X)`. With `P = AA*`,
`Q = BB*`, `S = √P`, `T = √Q`:
`‖ST‖₁ = ‖TS‖₁` (adjoint), `(TS)*(TS) = S Q S = (B*S)*(B*S)`, `‖B*S‖₁ = ‖SB‖₁` (adjoint, any shape),
`(SB)*(SB) = B* P B = (A*B)*(A*B)`. -/
theorem fidelity_mul_conjTranspose (A B : Matrix X Y ℂ) :
    fidelity (A * Aᴴ) (B * Bᴴ) = traceNorm (Aᴴ * B) := by
  have hP : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hQ : (B * Bᴴ).PosSemidef := posSemidef_self_mul_conjTranspose B
  set S := cfc Real.sqrt (A * Aᴴ) with hSdef
  set T := cfc Real.sqrt (B * Bᴴ) with hTdef
  have hSh : Sᴴ = S := sqrt_conjTranspose hP
  have hTh : Tᴴ = T := sqrt_conjTranspose hQ
  have hSS : S * S = A * Aᴴ := sqrt_mul_sqrt hP
  have hTT : T * T = B * Bᴴ := sqrt_mul_sqrt hQ
  have h1 : (S * T)ᴴ = T * S := by rw [conjTranspose_mul, hSh, hTh]
  have h2 : (T * S)ᴴ * (T * S) = (Bᴴ * S)ᴴ * (Bᴴ * S) := by
    rw [conjTranspose_mul, conjTranspose_mul, hSh, hTh, conjTranspose_conjTranspose]
    calc S * T * (T * S) = S * (T * T) * S := by simp only [Matrix.mul_assoc]
      _ = S * B * (Bᴴ * S) := by rw [hTT]; simp only [Matrix.mul_assoc]
  have h3 : (S * B)ᴴ * (S * B) = (Aᴴ * B)ᴴ * (Aᴴ * B) := by
    rw [conjTranspose_mul, conjTranspose_mul, hSh, conjTranspose_conjTranspose]
    calc Bᴴ * S * (S * B) = Bᴴ * (S * S) * B := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * A * (Aᴴ * B) := by rw [hSS]; simp only [Matrix.mul_assoc]
  have h4 : (Bᴴ * S)ᴴ = S * B := by rw [conjTranspose_mul, hSh, conjTranspose_conjTranspose]
  calc fidelity (A * Aᴴ) (B * Bᴴ) = traceNorm (S * T) := rfl
    _ = traceNorm (T * S) := by rw [← h1, FIDELITY.traceNorm_conjTranspose]
    _ = traceNorm (Bᴴ * S) := traceNorm_congr_gram h2
    _ = traceNorm (S * B) := by rw [← h4, traceNorm_conjTranspose']
    _ = traceNorm (Aᴴ * B) := traceNorm_congr_gram h3

end Lemma321

section Vec

variable {m n : ℕ}

/-- `⟨vec A, vec B⟩ = Tr(A*B)` (TQI (1.130)–(1.131) on registers). -/
lemma inner_vec (A B : Matrix (Qubits m) (Qubits n) ℂ) :
    ⟪DENSITY.vec A, DENSITY.vec B⟫_ℂ = trace (Aᴴ * B) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [sum_qubits_add, Finset.sum_comm, trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [DENSITY.vec_append, DENSITY.vec_append, conjTranspose_apply, Complex.star_def]
  ring

/-- The operator `A` of a purification `u = vec(A)` of `P` has `AA* = P`. -/
lemma unvec_mul_conjTranspose {P : Op m} {u : State (m + n)} (hu : IsPurification P u) :
    unvec u * (unvec u)ᴴ = P := by
  rw [← trB_ketbra_eq]
  exact hu

end Vec

end

end QCertBench.UHLMANN
