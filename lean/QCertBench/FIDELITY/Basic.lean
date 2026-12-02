import QCertBench.FIDELITY.Statement
import QCertBench.HELSTROM.Basic

/-!
# FIDELITY: the square root, the trace norm, and TQI's elementary properties

Lemmas that later items can reuse, and the proofs of the claims `Forms`, `Symmetric`, `Bounds` and
`Invariance` of `QCertBench.FIDELITY.Statement`, along TQI's route (`ITEM.md`, R7):
* `posSemidef_sqrt`, `sqrt_mul_sqrt`, `sqrt_eq_of_mul_self`: `cfc Real.sqrt` is the unique positive
  square root;
* `sqrt_isometry_conj`: TQI (3.77), `√(VPV*) = V√PV*`;
* `traceNorm_isometry_conj`: the isometric invariance of the trace norm that TQI (3.78) uses;
* `traceNorm_conjTranspose`: `‖A*‖₁ = ‖A‖₁`, which TQI (3.66) uses;
* `traceNorm_eq_zero_iff`: the positive definiteness that TQI (3.71) uses;
* `exists_polar_fidelity`: the unitary of TQI (3.72), from SVD's `exists_polar`;
* `fidelity_sq_le`: TQI (3.73), by the discriminant form of Cauchy–Schwarz.
-/

namespace QCertBench.FIDELITY

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST
open scoped ComplexOrder

noncomputable section

section Sqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
/-- On a positive semidefinite `P`, `cfc Real.sqrt P` is Mathlib's `CFC.sqrt P`. -/
lemma sqrt_eq_cfcSqrt {P : Matrix ι ι ℂ} (hP : P.PosSemidef) : cfc Real.sqrt P = CFC.sqrt P := by
  rw [CFC.sqrt_eq_real_sqrt _ (Matrix.nonneg_iff_posSemidef.2 hP), cfcₙ_eq_cfc]

open scoped MatrixOrder in
/-- `√P` is positive semidefinite. -/
lemma posSemidef_sqrt {P : Matrix ι ι ℂ} (hP : P.PosSemidef) : (cfc Real.sqrt P).PosSemidef := by
  rw [sqrt_eq_cfcSqrt hP]
  exact Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)

/-- `√P` is Hermitian. -/
lemma sqrt_conjTranspose {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (cfc Real.sqrt P)ᴴ = cfc Real.sqrt P :=
  (posSemidef_sqrt hP).isHermitian.eq

open scoped MatrixOrder in
/-- `√P √P = P`. -/
lemma sqrt_mul_sqrt {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    cfc Real.sqrt P * cfc Real.sqrt P = P := by
  rw [sqrt_eq_cfcSqrt hP]
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hP)

open scoped MatrixOrder in
/-- The positive square root is unique: a positive semidefinite `S` with `S S = P` is `√P`. -/
lemma sqrt_eq_of_mul_self {P S : Matrix ι ι ℂ} (hS : S.PosSemidef) (h : S * S = P) :
    cfc Real.sqrt P = S := by
  have hP : P.PosSemidef := by
    rw [← h]
    nth_rw 2 [← hS.isHermitian.eq]
    exact posSemidef_self_mul_conjTranspose S
  rw [sqrt_eq_cfcSqrt hP]
  exact CFC.sqrt_unique h (Matrix.nonneg_iff_posSemidef.2 hS)

/-- `√0 = 0`. -/
lemma sqrt_zero : cfc Real.sqrt (0 : Matrix ι ι ℂ) = 0 :=
  sqrt_eq_of_mul_self PosSemidef.zero (by simp)

end Sqrt

section Isometry

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **TQI (3.77)**: `√(VPV*) = V√PV*` for an isometry `V` and positive semidefinite `P`. This is
the fact NC Exercise 9.14 tells the reader to use. -/
lemma sqrt_isometry_conj {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {P : Matrix n n ℂ}
    (hP : P.PosSemidef) : cfc Real.sqrt (V * P * Vᴴ) = V * cfc Real.sqrt P * Vᴴ := by
  refine sqrt_eq_of_mul_self ((posSemidef_sqrt hP).mul_mul_conjTranspose_same V) ?_
  calc V * cfc Real.sqrt P * Vᴴ * (V * cfc Real.sqrt P * Vᴴ)
      = V * cfc Real.sqrt P * (Vᴴ * V) * cfc Real.sqrt P * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (cfc Real.sqrt P * cfc Real.sqrt P) * Vᴴ := by
        rw [hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = V * P * Vᴴ := by rw [sqrt_mul_sqrt hP]

omit [DecidableEq m] in
/-- `Tr(VXV*) = Tr X` for an isometry `V`. -/
lemma trace_isometry_conj {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (X : Matrix n n ℂ) :
    trace (V * X * Vᴴ) = trace X := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- The isometric invariance of the trace norm, which TQI (3.78) uses: `‖VAV*‖₁ = ‖A‖₁`. -/
lemma traceNorm_isometry_conj {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (A : Matrix n n ℂ) :
    traceNorm (V * A * Vᴴ) = traceNorm A := by
  have h : (V * A * Vᴴ)ᴴ * (V * A * Vᴴ) = V * (Aᴴ * A) * Vᴴ := by
    calc (V * A * Vᴴ)ᴴ * (V * A * Vᴴ) = V * Aᴴ * (Vᴴ * V) * A * Vᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V * (Aᴴ * A) * Vᴴ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [traceNorm, h, sqrt_isometry_conj hV (posSemidef_conjTranspose_mul_self A),
    trace_isometry_conj hV, traceNorm]

end Isometry

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix, in the form the isometry lemmas take. -/
lemma conjTranspose_mul_self_of_mem {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) :
    Sᴴ * S = 1 :=
  mem_unitaryGroup_iff'.1 hS

/-- A unitary matrix, the other way round. -/
lemma mul_conjTranspose_self_of_mem {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) :
    S * Sᴴ = 1 :=
  mem_unitaryGroup_iff.1 hS

/-- `‖A*‖₁ = ‖A‖₁` for a square `A`, which TQI (3.66) uses: with `A = S√(A*A)` (SVD's
`exists_polar`), `AA* = S(A*A)S*`, so `√(AA*) = S√(A*A)S*` has the same trace. -/
lemma traceNorm_conjTranspose (A : Matrix ι ι ℂ) : traceNorm Aᴴ = traceNorm A := by
  obtain ⟨S, hS, hA⟩ := SVD.exists_polar A
  have hPsd := posSemidef_conjTranspose_mul_self A
  have hJ := sqrt_mul_sqrt hPsd
  have hJh := sqrt_conjTranspose hPsd
  set J := cfc Real.sqrt (Aᴴ * A) with hJdef
  have h : Aᴴᴴ * Aᴴ = S * (Aᴴ * A) * Sᴴ := by
    calc Aᴴᴴ * Aᴴ = (S * J) * (S * J)ᴴ := by rw [← hA, conjTranspose_conjTranspose]
      _ = S * (J * J) * Sᴴ := by
          simp only [conjTranspose_mul, hJh, Matrix.mul_assoc]
      _ = S * (Aᴴ * A) * Sᴴ := by rw [hJ]
  rw [traceNorm, h, sqrt_isometry_conj (conjTranspose_mul_self_of_mem hS) hPsd,
    trace_isometry_conj (conjTranspose_mul_self_of_mem hS), traceNorm]

/-- The positive definiteness of the trace norm, which TQI (3.71) uses. -/
lemma traceNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : traceNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hPsd := posSemidef_conjTranspose_mul_self A
    have h1 : trace (cfc Real.sqrt (Aᴴ * A)) = 0 := by
      rw [trace_sqrt_eq_traceNorm, h, Complex.ofReal_zero]
    have h2 := ((posSemidef_sqrt hPsd).trace_eq_zero_iff).1 h1
    have h3 := sqrt_mul_sqrt hPsd
    rw [h2, Matrix.mul_zero] at h3
    exact conjTranspose_mul_self_eq_zero.1 h3.symm
  · rintro rfl
    rw [traceNorm, conjTranspose_zero, Matrix.mul_zero, sqrt_zero, trace_zero, Complex.zero_re]

/-- `‖P‖₁ = Tr P` for a positive semidefinite `P`. -/
lemma traceNorm_of_posSemidef {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    traceNorm P = (trace P).re := by
  rw [traceNorm, hP.isHermitian.eq, sqrt_eq_of_mul_self hP rfl]

end Norm

section Fidelity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}

/-- **TQI (3.66)**, Proposition 3.12, statement 2: `F(P, Q) = F(Q, P)`. -/
theorem fidelity_comm (hP : P.PosSemidef) (hQ : Q.PosSemidef) : fidelity P Q = fidelity Q P := by
  rw [fidelity, ← traceNorm_conjTranspose, conjTranspose_mul, sqrt_conjTranspose hP,
    sqrt_conjTranspose hQ, fidelity]

/-- **TQI (3.65)**: `Tr √(√Q P √Q) = F(P, Q)`. -/
theorem trace_sqrt_conj (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    trace (cfc Real.sqrt (cfc Real.sqrt Q * P * cfc Real.sqrt Q)) = (fidelity P Q : ℂ) := by
  have h : (cfc Real.sqrt P * cfc Real.sqrt Q)ᴴ * (cfc Real.sqrt P * cfc Real.sqrt Q) =
      cfc Real.sqrt Q * P * cfc Real.sqrt Q := by
    rw [conjTranspose_mul, sqrt_conjTranspose hP, sqrt_conjTranspose hQ]
    calc cfc Real.sqrt Q * cfc Real.sqrt P * (cfc Real.sqrt P * cfc Real.sqrt Q)
        = cfc Real.sqrt Q * (cfc Real.sqrt P * cfc Real.sqrt P) * cfc Real.sqrt Q := by
          simp only [Matrix.mul_assoc]
      _ = cfc Real.sqrt Q * P * cfc Real.sqrt Q := by rw [sqrt_mul_sqrt hP]
  rw [fidelity, ← trace_sqrt_eq_traceNorm, h]

/-- **TQI Proposition 3.12, statement 5**: `F(P, Q) ≥ 0`. -/
theorem fidelity_nonneg (P Q : Matrix ι ι ℂ) : 0 ≤ fidelity P Q :=
  HELSTROM.traceNorm_nonneg _

/-- **TQI Proposition 3.12, statement 5**: `F(P, Q) = 0` if and only if `PQ = 0`. -/
theorem fidelity_eq_zero_iff (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    fidelity P Q = 0 ↔ P * Q = 0 := by
  rw [fidelity, traceNorm_eq_zero_iff]
  constructor
  · intro h
    calc P * Q = cfc Real.sqrt P * (cfc Real.sqrt P * cfc Real.sqrt Q) * cfc Real.sqrt Q := by
          nth_rw 1 [← sqrt_mul_sqrt hP]
          nth_rw 1 [← sqrt_mul_sqrt hQ]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · intro h
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_mul, sqrt_conjTranspose hP,
      sqrt_conjTranspose hQ]
    calc trace (cfc Real.sqrt Q * cfc Real.sqrt P * (cfc Real.sqrt P * cfc Real.sqrt Q))
        = trace (cfc Real.sqrt Q * P * cfc Real.sqrt Q) := by
          congr 1
          calc cfc Real.sqrt Q * cfc Real.sqrt P * (cfc Real.sqrt P * cfc Real.sqrt Q)
              = cfc Real.sqrt Q * (cfc Real.sqrt P * cfc Real.sqrt P) * cfc Real.sqrt Q := by
                simp only [Matrix.mul_assoc]
            _ = cfc Real.sqrt Q * P * cfc Real.sqrt Q := by rw [sqrt_mul_sqrt hP]
      _ = trace (Q * P) := by
          rw [trace_mul_comm, ← Matrix.mul_assoc, sqrt_mul_sqrt hQ]
      _ = 0 := by rw [trace_mul_comm, h, trace_zero]

/-- The unitary of **TQI (3.72)**: `X = √P U` has `XX* = P`, `Tr X*X = Tr P` and `⟨X, √Q⟩ = F(P, Q)`.
TQI gets `U` from (1.182); here it comes from SVD's `exists_polar`, `√P√Q = S√(…)`, with `U = S`. -/
lemma exists_polar_fidelity (hP : P.PosSemidef) (Q : Matrix ι ι ℂ) :
    ∃ X : Matrix ι ι ℂ, X * Xᴴ = P ∧ trace (Xᴴ * X) = trace P ∧
      trace (Xᴴ * cfc Real.sqrt Q) = (fidelity P Q : ℂ) := by
  set A := cfc Real.sqrt P * cfc Real.sqrt Q with hA
  obtain ⟨S, hS, hpolar⟩ := SVD.exists_polar A
  have hSS := conjTranspose_mul_self_of_mem hS
  have hSS' := mul_conjTranspose_self_of_mem hS
  refine ⟨cfc Real.sqrt P * S, ?_, ?_, ?_⟩
  · calc cfc Real.sqrt P * S * (cfc Real.sqrt P * S)ᴴ
        = cfc Real.sqrt P * (S * Sᴴ) * cfc Real.sqrt P := by
          simp only [conjTranspose_mul, sqrt_conjTranspose hP, Matrix.mul_assoc]
      _ = P := by rw [hSS', Matrix.mul_one, sqrt_mul_sqrt hP]
  · rw [trace_mul_comm]
    calc trace (cfc Real.sqrt P * S * (cfc Real.sqrt P * S)ᴴ)
        = trace (cfc Real.sqrt P * (S * Sᴴ) * cfc Real.sqrt P) := by
          simp only [conjTranspose_mul, sqrt_conjTranspose hP, Matrix.mul_assoc]
      _ = trace P := by rw [hSS', Matrix.mul_one, sqrt_mul_sqrt hP]
  · have h1 : (cfc Real.sqrt P * S)ᴴ * cfc Real.sqrt Q = Sᴴ * A := by
      rw [conjTranspose_mul, sqrt_conjTranspose hP, hA, Matrix.mul_assoc]
    have h2 : Sᴴ * A = cfc Real.sqrt (Aᴴ * A) := by
      nth_rw 1 [hpolar]
      rw [← Matrix.mul_assoc, hSS, Matrix.one_mul]
    rw [h1, h2, trace_sqrt_eq_traceNorm, fidelity]

/-- The expansion behind **TQI (3.73)**, for `W = X − t√Q`:
`Tr W*W = Tr P − 2tF(P, Q) + t² Tr Q`. -/
lemma trace_sub_expand {X : Matrix ι ι ℂ} (hQ : Q.PosSemidef)
    (h1 : trace (Xᴴ * X) = trace P) (h2 : trace (Xᴴ * cfc Real.sqrt Q) = (fidelity P Q : ℂ))
    (t : ℝ) :
    trace ((X - (t : ℂ) • cfc Real.sqrt Q)ᴴ * (X - (t : ℂ) • cfc Real.sqrt Q)) =
      trace P - 2 * t * (fidelity P Q : ℂ) + t ^ 2 * trace Q := by
  have h3 : trace ((cfc Real.sqrt Q)ᴴ * X) = (fidelity P Q : ℂ) := by
    have h := congrArg star h2
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] at h
    rw [h]
    simp
  have h4 : trace ((cfc Real.sqrt Q)ᴴ * cfc Real.sqrt Q) = trace Q := by
    rw [sqrt_conjTranspose hQ, sqrt_mul_sqrt hQ]
  rw [conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [trace_sub, trace_smul, smul_eq_mul, h1, h2, h3, h4, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- **TQI Proposition 3.12, statement 6, the inequality**: `F(P, Q)² ≤ Tr(P) Tr(Q)`. TQI applies
Cauchy–Schwarz in (3.73); this is its discriminant form. -/
theorem fidelity_sq_le (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    fidelity P Q ^ 2 ≤ (trace P).re * (trace Q).re := by
  obtain ⟨X, -, h1, h2⟩ := exists_polar_fidelity hP Q
  have hq : ∀ t : ℝ, 0 ≤ (trace Q).re * (t * t) + (-(2 * fidelity P Q)) * t + (trace P).re := by
    intro t
    have h := (posSemidef_conjTranspose_mul_self (X - (t : ℂ) • cfc Real.sqrt Q)).trace_nonneg
    rw [trace_sub_expand hQ h1 h2 t] at h
    have h' := (Complex.le_def.1 h).1
    simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq, Complex.mul_im] at h'
    nlinarith [h']
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

end Fidelity

section Density

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

/-- **TQI (3.79)**: `F(ρ, σ) ≤ 1` for density operators. -/
theorem fidelity_le_one (hρ : IsDensity ρ) (hσ : IsDensity σ) : fidelity ρ σ ≤ 1 := by
  have h := fidelity_sq_le hρ.1 hσ.1
  rw [hρ.2, hσ.2, Complex.one_re, one_mul] at h
  exact (sq_le_one_iff₀ (fidelity_nonneg ρ σ)).1 h

/-- `F(P, P) = Tr P`, since `√P √P = P`. -/
lemma fidelity_self {P : Matrix ι ι ℂ} (hP : P.PosSemidef) : fidelity P P = (trace P).re := by
  rw [fidelity, sqrt_mul_sqrt hP, traceNorm_of_posSemidef hP]

/-- **TQI (3.79)**: `F(ρ, σ) = 1` if and only if `ρ = σ`. TQI gets it from the equality case of
Proposition 3.12, statement 6; here the Cauchy–Schwarz step is run directly: at `t = 1`,
`Tr W*W = 2 − 2F = 0`, so `√ρ U = √σ`, and `ρ = (√ρ U)(√ρ U)* = √σ √σ* = σ`. -/
theorem fidelity_eq_one_iff (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    fidelity ρ σ = 1 ↔ ρ = σ := by
  constructor
  · intro h
    obtain ⟨X, hXX, h1, h2⟩ := exists_polar_fidelity hρ.1 σ
    have h0 := trace_sub_expand hσ.1 h1 h2 1
    rw [hρ.2, hσ.2, h] at h0
    have h3 : trace ((X - ((1 : ℝ) : ℂ) • cfc Real.sqrt σ)ᴴ *
        (X - ((1 : ℝ) : ℂ) • cfc Real.sqrt σ)) = 0 := by
      rw [h0]
      push_cast
      ring
    have h4 := trace_conjTranspose_mul_self_eq_zero_iff.1 h3
    have h5 : X = cfc Real.sqrt σ := by
      rw [Complex.ofReal_one, one_smul] at h4
      exact sub_eq_zero.1 h4
    rw [← hXX, h5, sqrt_conjTranspose hσ.1, sqrt_mul_sqrt hσ.1]
  · rintro rfl
    rw [fidelity_self hρ.1, hρ.2, Complex.one_re]

end Density

/-- **The claim `Forms`** (NC (9.53) and the block; TQI (3.65)). -/
theorem forms_claim : Forms := fun _ _ _ _ _ hP hQ =>
  ⟨by rw [trace_sqrt_conj hQ hP, fidelity_comm hQ hP], trace_sqrt_conj hP hQ⟩

/-- **The claim `Symmetric`** (TQI Proposition 3.12, statement 2). -/
theorem symmetric_claim : Symmetric := fun _ _ _ _ _ hP hQ => fidelity_comm hP hQ

/-- **The claim `Bounds`** (TQI Proposition 3.12, statements 5 and 6, and (3.79)). -/
theorem bounds_claim : Bounds := fun _ _ _ =>
  ⟨fun P Q hP hQ => ⟨fidelity_nonneg P Q, fidelity_eq_zero_iff hP hQ, fidelity_sq_le hP hQ⟩,
    fun ρ σ hρ hσ => ⟨fidelity_nonneg ρ σ, fidelity_le_one hρ hσ,
      fidelity_eq_zero_iff hρ.1 hσ.1, fidelity_eq_one_iff hρ hσ⟩⟩

/-- **TQI (3.78)**, Proposition 3.12, statement 7: `F(VPV*, VQV*) = F(P, Q)` for an isometry `V`. -/
theorem fidelity_isometry_conj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {P Q : Matrix n n ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : fidelity (V * P * Vᴴ) (V * Q * Vᴴ) = fidelity P Q := by
  have h : V * cfc Real.sqrt P * Vᴴ * (V * cfc Real.sqrt Q * Vᴴ) =
      V * (cfc Real.sqrt P * cfc Real.sqrt Q) * Vᴴ := by
    calc V * cfc Real.sqrt P * Vᴴ * (V * cfc Real.sqrt Q * Vᴴ)
        = V * cfc Real.sqrt P * (Vᴴ * V) * cfc Real.sqrt Q * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (cfc Real.sqrt P * cfc Real.sqrt Q) * Vᴴ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [fidelity, sqrt_isometry_conj hV hP, sqrt_isometry_conj hV hQ, h,
    traceNorm_isometry_conj hV, fidelity]

/-- **The claim `Invariance`** (TQI Proposition 3.12, statement 7; NC (9.61)). -/
theorem invariance_claim : Invariance :=
  ⟨fun _ _ _ _ _ _ _ _ _ hV hP hQ => fidelity_isometry_conj hV hP hQ,
    fun _ _ _ _ _ _ hU hρ hσ =>
      fidelity_isometry_conj (conjTranspose_mul_self_of_mem hU) hρ.1 hσ.1⟩

end

end QCertBench.FIDELITY
