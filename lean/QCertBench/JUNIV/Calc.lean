import QCertBench.JUNIV.Statement
import QCertBench.JGADGET.Identities
import QCertBench.EXACTUNIV.Euler

/-!
# JUNIV: the `J` calculus (`2 × 2` identities)

The identities of DKP05 §2.1 that the proofs of Lemmas 1 and 2 use (rule 4; asserted without proof
in DKP05, issue JGADGET-1), and the two `2 × 2` products of Lemma 2's proof.

* `jMat_zero_mul_self`: `J(0)² = I`.
* `jMat_mul_pauliZ`: Eq. (1), `J(α)Z = J(α + π)`.
* `jMat_add_pi_add_pi`: `J(α + 2π) = J(α)`.
* `subtr`: subtractivity, `J(α)J(π)J(β) = e^{iα} Z J(β − α)`.
* `rzMat_eq_jMat`, `rxMat_eq_jMat`: Eqs. (5) and (3).
* `chain_zero`: Lemma 2's product with both `∧Z`'s replaced by `I` is `I` (the source's `ABC = I`).
* `chain_one`: with both `∧Z`'s replaced by `Z`, it is `e^{−i(β+γ+δ)/2} J(0)J(β)J(γ)J(δ)` (the
  source's computation of `AXBXC`, with `∧X = J(0) ∧Z J(0)`).
* `phase_scalar`: `(J(π)J(α))² = e^{iα} I`, the phase identity of reading choice R7.

The `*_ctx` forms act inside a left-associated product `M * …`, as the source's chains are written.
-/

namespace QCertBench.JUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.JGADGET
open QCertBench.EXACTUNIV (ph ph_add ph_congr rxMat rzMat rzMat_eq_phaseMat had_rz_had x_phase_x)

noncomputable section

/-- `J(0)² = I` (DKP05 p. 2). -/
theorem jMat_zero_mul_self : jMat 0 * jMat 0 = 1 := by
  rw [← hadamardMat_eq_jMat_zero, JGADGET.hadamardMat_mul_self]

theorem hadamard_mul_hadamard_mul (M : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardMat * (hadamardMat * M) = M := by
  rw [← Matrix.mul_assoc, JGADGET.hadamardMat_mul_self, Matrix.one_mul]

/-- `H X H = Z`. -/
theorem hadamard_pauliX_hadamard : hadamardMat * pauliXMat * hadamardMat = pauliZMat := by
  rw [← hadamard_pauliZ_hadamard, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    JGADGET.hadamardMat_mul_self, Matrix.one_mul, Matrix.mul_assoc, JGADGET.hadamardMat_mul_self,
    Matrix.mul_one]

/-- `P(α) X = X (e^{iα} P(−α))`. -/
theorem phaseMat_mul_pauliX (a : ℝ) :
    phaseMat a * pauliXMat = pauliXMat * (ph a • phaseMat (-a)) := by
  rw [← x_phase_x, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliXMat_mul_self, Matrix.one_mul]

/-- **Eq. (1)** (DKP05 p. 3), right half: `J(α)Z = J(α + π)`. -/
theorem jMat_mul_pauliZ (a : ℝ) : jMat a * pauliZMat = jMat (a + Real.pi) := by
  rw [jMat_eq_hadamard_mul_phase, jMat_eq_hadamard_mul_phase, ← phaseMat_pi, Matrix.mul_assoc,
    phaseMat_mul]

/-- `J(α + 2π) = J(α)`. -/
theorem jMat_add_pi_add_pi (a : ℝ) : jMat (a + Real.pi + Real.pi) = jMat a := by
  have h : Complex.exp (((a + Real.pi + Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [jMat, jMat, h]

/-- **Subtractivity** (DKP05 p. 2): `J(α)J(π)J(β) = e^{iα} Z J(β − α)`. -/
theorem subtr (a b : ℝ) :
    jMat a * jMat Real.pi * jMat b = ph a • (pauliZMat * jMat (b - a)) := by
  calc jMat a * jMat Real.pi * jMat b
      = hadamardMat * (phaseMat a * (hadamardMat * phaseMat Real.pi * hadamardMat) * phaseMat b) := by
        simp only [jMat_eq_hadamard_mul_phase, Matrix.mul_assoc]
    _ = hadamardMat * (pauliXMat * (ph a • phaseMat (-a)) * phaseMat b) := by
        rw [phaseMat_pi, hadamard_pauliZ_hadamard, phaseMat_mul_pauliX]
    _ = ph a • (hadamardMat * pauliXMat * phaseMat (b - a)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc pauliXMat,
          phaseMat_mul, ← Matrix.mul_assoc, show -a + b = b - a by ring]
    _ = ph a • (pauliZMat * jMat (b - a)) := by
        rw [jMat_eq_hadamard_mul_phase, ← hadamard_pauliX_hadamard]
        simp only [Matrix.mul_assoc, hadamard_mul_hadamard_mul]

/-- **Eq. (5)** (DKP05 p. 3): `R_z(α) = e^{−iα/2} J(0)J(α)`. -/
theorem rzMat_eq_jMat (θ : ℝ) : rzMat θ = ph (-(θ / 2)) • (jMat 0 * jMat θ) := by
  rw [rzMat_eq_phaseMat, phaseMat_eq_jMat_zero_mul]

/-- **Eq. (3)** (DKP05 p. 3): `R_x(α) = e^{−iα/2} J(α)J(0)`. -/
theorem rxMat_eq_jMat (θ : ℝ) : rxMat θ = ph (-(θ / 2)) • (jMat θ * jMat 0) := by
  rw [← had_rz_had, rzMat_eq_phaseMat, Matrix.mul_smul, Matrix.smul_mul,
    jMat_eq_hadamard_mul_phase θ, ← hadamardMat_eq_jMat_zero]

/-! ## The identities inside a left-associated product -/

theorem j00_ctx (M : Matrix (Fin 2) (Fin 2) ℂ) : M * jMat 0 * jMat 0 = M := by
  rw [Matrix.mul_assoc, jMat_zero_mul_self, Matrix.mul_one]

/-- Additivity (DKP05 p. 2, JGADGET's `jMat_mul_jMat_zero_mul`) after a prefix `M`. -/
theorem add_ctx (M : Matrix (Fin 2) (Fin 2) ℂ) (a b c : ℝ) (h : a + b = c) :
    M * jMat a * jMat 0 * jMat b = M * jMat c := by
  subst h
  rw [Matrix.mul_assoc (M * jMat a), Matrix.mul_assoc M, ← Matrix.mul_assoc (jMat a),
    jMat_mul_jMat_zero_mul]

/-- Eq. (1) after a prefix `M`. -/
theorem jz_ctx (M : Matrix (Fin 2) (Fin 2) ℂ) (a c : ℝ) (h : a + Real.pi = c) :
    M * jMat a * pauliZMat = M * jMat c := by
  subst h
  rw [Matrix.mul_assoc, jMat_mul_pauliZ]

/-- Subtractivity after a prefix `M`. -/
theorem subtr_ctx (M : Matrix (Fin 2) (Fin 2) ℂ) (a b c : ℝ) (h : b - a = c) :
    M * jMat a * jMat Real.pi * jMat b = ph a • (M * pauliZMat * jMat c) := by
  subst h
  rw [Matrix.mul_assoc (M * jMat a), Matrix.mul_assoc M, ← Matrix.mul_assoc (jMat a), subtr,
    Matrix.mul_smul, Matrix.mul_assoc M]

/-! ## Lemma 2's two products -/

/-- **`ABC = I`** (DKP05 p. 4, "using the additivity relation"): Lemma 2's product with both `∧Z`'s
replaced by `I`. -/
theorem chain_zero (β γ δ : ℝ) :
    jMat 0 * jMat (β + Real.pi) * jMat (-(γ / 2)) * jMat (-(Real.pi / 2)) * jMat 0 *
        jMat (Real.pi / 2) * jMat (γ / 2) * jMat ((-Real.pi - δ - β) / 2) * jMat 0 *
        jMat ((-β + δ - Real.pi) / 2) = 1 := by
  rw [add_ctx _ (-(Real.pi / 2)) (Real.pi / 2) 0 (by ring),
    add_ctx _ (-(γ / 2)) (γ / 2) 0 (by ring),
    add_ctx _ (β + Real.pi) ((-Real.pi - δ - β) / 2) (β + Real.pi + (-Real.pi - δ - β) / 2) rfl,
    add_ctx _ (β + Real.pi + (-Real.pi - δ - β) / 2) ((-β + δ - Real.pi) / 2) 0 (by ring),
    jMat_zero_mul_self]

/-- **`AXBXC`** (DKP05 p. 4, "using both the subtractivity relation and equations (1)"): Lemma 2's
product with both `∧Z`'s replaced by `Z` is `e^{−i(β+γ+δ)/2} J(0)J(β)J(γ)J(δ)`. -/
theorem chain_one (β γ δ : ℝ) :
    jMat 0 * jMat (β + Real.pi) * jMat (-(γ / 2)) * jMat (-(Real.pi / 2)) * jMat 0 * pauliZMat *
        jMat (Real.pi / 2) * jMat (γ / 2) * jMat ((-Real.pi - δ - β) / 2) * jMat 0 * pauliZMat *
        jMat ((-β + δ - Real.pi) / 2) =
      ph (-((β + γ + δ) / 2)) • (jMat 0 * jMat β * jMat γ * jMat δ) := by
  -- `J(0)Z = J(π)` (Eq. (1)), twice: the source's first line.
  rw [jz_ctx _ 0 Real.pi (by ring), jz_ctx _ 0 Real.pi (by ring)]
  -- Subtractivity, twice: the source's second line.
  rw [subtr_ctx _ (-(Real.pi / 2)) (Real.pi / 2) Real.pi (by ring)]
  simp only [Matrix.smul_mul]
  rw [subtr_ctx _ ((-Real.pi - δ - β) / 2) ((-β + δ - Real.pi) / 2) δ (by ring)]
  simp only [smul_smul]
  -- Eq. (1), twice: the third line.
  rw [jz_ctx _ (γ / 2) (γ / 2 + Real.pi) rfl, jz_ctx _ (-(γ / 2)) (-(γ / 2) + Real.pi) rfl]
  -- Subtractivity: the fourth line.
  rw [subtr_ctx _ (-(γ / 2) + Real.pi) (γ / 2 + Real.pi) γ (by ring)]
  simp only [Matrix.smul_mul, smul_smul]
  -- Eq. (1) and `J(β + 2π) = J(β)`: the last line.
  rw [jz_ctx _ (β + Real.pi) (β + Real.pi + Real.pi) rfl, jMat_add_pi_add_pi]
  congr 1
  rw [← ph_add, ← ph_add]
  exact ph_congr (by ring)

/-! ## The global phase (reading choice R7) -/

/-- `J(π)J(α) = X P(α)`. -/
theorem jMat_pi_mul (a : ℝ) : jMat Real.pi * jMat a = pauliXMat * phaseMat a := by
  rw [jMat_eq_hadamard_mul_phase Real.pi, jMat_eq_hadamard_mul_phase a, phaseMat_pi,
    ← Matrix.mul_assoc, hadamard_pauliZ_hadamard]

/-- **`(J(π)J(α))² = e^{iα} I`**: a global phase is a product of `J`'s. -/
theorem phase_scalar (a : ℝ) :
    jMat Real.pi * jMat a * (jMat Real.pi * jMat a) = ph a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [jMat_pi_mul, ← Matrix.mul_assoc, x_phase_x, Matrix.smul_mul, phaseMat_mul, neg_add_cancel,
    JGADGET.phaseMat_zero]

end

end QCertBench.JUNIV
