import QCertBench.CZCNOTPAT.Small

/-!
# CZCNOTPAT: one-qubit chains (proof)

The wire, the `P(α)` pattern and the general rotation are chains `E_12 … E_{n,n+1}`, measurements
`M_1 … M_n`, and corrections on qubit `n + 1`. On total assignments (`Tot`):

* `tM_tE`: a measurement commutes with an entanglement on other qubits, so the run is the chain of
  blocks `M_k E_{k,k+1}` (DKP07's composite `𝒥 ∘ ⋯ ∘ 𝒥` before standardization, read on branches);
* `block`: a block on a function that depends on qubit `k` through the vector `φ` gives the vector
  `X^{s_k} J(−θ_k) φ` on qubit `k + 1` (JGADGET's gadget without its correction);
* `corrX`, `corrZ`: corrections act on that vector.

The resulting product of `2 × 2` matrices is simplified with `J(a) X = e^{ia} Z J(−a)`,
`J(a) Z = X J(a)` and the Pauli relations (`jX`, `jZ`, …).
-/

namespace QCertBench.CZCNOTPAT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM
  QCertBench.OPENGRAPH QCertBench.JGADGET QCertBench.PAULI

noncomputable section

variable {Q : Type*} [DecidableEq Q]

/-! ## Commands on total assignments -/

/-- A measurement commutes with an entanglement of two other qubits. -/
lemma tM_tE (σ : Q → Fin 2) {i j k : Q} (hj : i ≠ j) (hk : i ≠ k) {p : Plane} {α : ℝ}
    {s t : Signal Q} {hjk : j ≠ k} (F : (Q → Fin 2) → ℂ) :
    tstep σ (.M i p α s t) (tstep σ (.E j k hjk) F) =
      tstep σ (.E j k hjk) (tstep σ (.M i p α s t) F) := by
  funext z
  simp only [tstep]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Function.update_of_ne hj.symm, Function.update_of_ne hk.symm]
  ring

lemma xj_apply (b : Fin 2) (θ : ℝ) (d c : Fin 2) :
    (pauliXMat ^ (b : ℕ) * jMat (-θ)) d c =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (-(θ : ℂ) * Complex.I)) ^ (c : ℕ) *
        (if c = 1 ∧ d = 1 then -1 else 1) := by
  fin_cases b <;> fin_cases d <;> fin_cases c <;>
    simp [jMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **A block `M_i E_ij`** on a function of qubit `i` gives a function of qubit `j`. -/
lemma block (σ : Q → Fin 2) {i j : Q} (hij : i ≠ j) (θ : ℝ) (s t : Signal Q)
    (F : (Q → Fin 2) → ℂ) (K : ℂ) (φ : Fin 2 → ℂ) (hF : ∀ z, F z = K * φ (z i))
    (z : Q → Fin 2) :
    tstep σ (.M i .XY θ s t) (tstep σ (.E i j hij) F) z =
      K * ((pauliXMat ^ (σ i : ℕ) * jMat (-(planeAngle .XY θ (s.eval σ) (t.eval σ)))) *ᵥ φ)
        (z j) := by
  simp only [tstep, Function.update_self, Function.update_of_ne hij.symm, hF, star_ketPlane_XY,
    mulVec, dotProduct, xj_apply, Fin.sum_univ_two]
  ring

lemma xpow_mulVec (e d : Fin 2) (ψ : Fin 2 → ℂ) : (pauliXMat ^ (e : ℕ) *ᵥ ψ) d = ψ (d + e) := by
  fin_cases e <;> fin_cases d <;> simp [mulVec, dotProduct, pauliXMat, Fin.sum_univ_two]

lemma zpow_mulVec (e d : Fin 2) (ψ : Fin 2 → ℂ) :
    (pauliZMat ^ (e : ℕ) *ᵥ ψ) d = (-1 : ℂ) ^ ((e : ℕ) * (d : ℕ)) * ψ d := by
  fin_cases e <;> fin_cases d <;> simp [mulVec, dotProduct, pauliZMat, Fin.sum_univ_two]

lemma corrX (σ : Q → Fin 2) (j : Q) (s : Signal Q) (F : (Q → Fin 2) → ℂ) (K : ℂ)
    (ψ : Fin 2 → ℂ) (hF : ∀ z, F z = K * ψ (z j)) (z : Q → Fin 2) :
    tstep σ (.X j s) F z = K * ((pauliXMat ^ (s.eval σ : ℕ)) *ᵥ ψ) (z j) := by
  simp only [tstep, hF, Function.update_self, xpow_mulVec]

lemma corrZ (σ : Q → Fin 2) (j : Q) (s : Signal Q) (F : (Q → Fin 2) → ℂ) (K : ℂ)
    (ψ : Fin 2 → ℂ) (hF : ∀ z, F z = K * ψ (z j)) (z : Q → Fin 2) :
    tstep σ (.Z j s) F z = K * ((pauliZMat ^ (s.eval σ : ℕ)) *ᵥ ψ) (z j) := by
  simp only [tstep, hF, zpow_mulVec]
  ring

lemma mulVec_basis {M : Matrix (Fin 2) (Fin 2) ℂ} (b d : Fin 2) :
    (M *ᵥ fun c => if c = b then (1 : ℂ) else 0) d = M d b := by
  fin_cases b <;> simp [mulVec, dotProduct]

/-! ## `J` and the Pauli matrices -/

lemma exp_mul_exp_neg (a : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (-(a : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

/-- `J(a) X = e^{ia} Z J(−a)`. -/
lemma jX (a : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    jMat a * (pauliXMat * T) =
      Complex.exp ((a : ℂ) * Complex.I) • (pauliZMat * (jMat (-a) * T)) := by
  have h : jMat a * pauliXMat = Complex.exp ((a : ℂ) * Complex.I) • (pauliZMat * jMat (-a)) := by
    have he : Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (-((a : ℂ) * Complex.I)) = 1 := by
      rw [← neg_mul]
      exact exp_mul_exp_neg a
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jMat, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, neg_mul] <;>
      first
        | ring1
        | linear_combination ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * he
        | linear_combination (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * he
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_assoc]

/-- `J(a) Z = X J(a)`. -/
lemma jZ (a : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    jMat a * (pauliZMat * T) = pauliXMat * (jMat a * T) := by
  have h : jMat a * pauliZMat = pauliXMat * jMat a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jMat, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma xX (T : Matrix (Fin 2) (Fin 2) ℂ) : pauliXMat * (pauliXMat * T) = T := by
  rw [← Matrix.mul_assoc, CIRCUIT.pauliXMat_mul_self, Matrix.one_mul]

lemma zZ (T : Matrix (Fin 2) (Fin 2) ℂ) : pauliZMat * (pauliZMat * T) = T := by
  have h : pauliZMat * pauliZMat = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

lemma zX (T : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliZMat * (pauliXMat * T) = -(pauliXMat * (pauliZMat * T)) := by
  have h : pauliZMat * pauliXMat = -(pauliXMat * pauliZMat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.mul_assoc]

lemma xZ (T : Matrix (Fin 2) (Fin 2) ℂ) : pauliXMat * (pauliZMat * (pauliXMat * T)) =
    -(pauliZMat * T) := by
  rw [zX, Matrix.mul_neg, xX]

end

end QCertBench.CZCNOTPAT
