import QCertBench.COMPACTIFY.Rules
import QCertBench.COMPACTIFY.Statement

/-!
# COMPACTIFY: Pauli propagation (SM p. 4, (S28)–(S29))

`propagation : Propagation`, with the two corrected signs (issue MBS-12), by direct computation with
item LOCALCOMP's closed form `e^{±iπσ/4} = (1 ± iσ)/√2`; the printed first identity of (S28) is refuted
(`printed_S28_false`). Then the one-qubit facts the seven steps use: a projector `P_{x,m}` through
`σ_z^a` and through `√(±iY)` (`px_mul_zPow`, `px_mul_qY`), `σ_z` powers, the kets of the measured
qubits, and unitarity of the factors.
-/

namespace QCertBench.COMPACTIFY

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.LOCALCOMP QCertBench.PAULIYZ

noncomputable section

/-- Two-by-two matrix identities with Pauli matrices, `±(√2/2)` and `i`, entry by entry. -/
macro "mat_tac" : tactic =>
  `(tactic| (ext i k; fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliProj, pauliMat, pauliXMat, pauliYMat, pauliZMat,
      PAULIYZ.sgn] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf))

lemma qE (j : Fin 4) (hj : j ≠ 0) :
    expPauli (Real.pi / 4) j = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 + Complex.I • pauliMat j) :=
  (expPauli_quarter_entries j hj).1

lemma qE' (j : Fin 4) (hj : j ≠ 0) :
    expPauli (-(Real.pi / 4)) j = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 - Complex.I • pauliMat j) :=
  (expPauli_quarter_entries j hj).2

/-- **SM p. 4, (S28)–(S29)**, with the first identity of (S28) and the last of (S29) corrected. -/
theorem propagation : Propagation := by
  intro s
  rw [qE 2 (by decide), qE' 2 (by decide), qE 3 (by decide), qE' 3 (by decide)]
  fin_cases s <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> mat_tac

/-- The printed first identity of (S28), `P_{x,±}√(iY) = √(iY)P_{z,±}`, is false (for `+`). -/
theorem printed_S28_false :
    pauliProj 1 0 * expPauli (Real.pi / 4) 2 ≠ expPauli (Real.pi / 4) 2 * pauliProj 3 0 := by
  intro h
  have h1 := (propagation 0).2.2.1
  rw [h1] at h
  have h2 : expPauli (-(Real.pi / 4)) 2 * (expPauli (Real.pi / 4) 2 * pauliProj 3 (0 + 1)) =
      expPauli (-(Real.pi / 4)) 2 * (expPauli (Real.pi / 4) 2 * pauliProj 3 0) := by rw [h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, expPauli_mul, show -(Real.pi / 4) + Real.pi / 4 = 0 by ring,
    expPauli_zero, Matrix.one_mul, Matrix.one_mul] at h2
  have := congrFun (congrFun h2 0) 0
  simp [pauliProj, pauliMat, pauliZMat, PAULIYZ.sgn] at this

/-- The printed last identity of (S29), `P_{z,±}√(−iY) = √(−iY)P_{x,±}`, is false (for `+`). -/
theorem printed_S29_false :
    pauliProj 3 0 * expPauli (-(Real.pi / 4)) 2 ≠ expPauli (-(Real.pi / 4)) 2 * pauliProj 1 0 := by
  intro h
  have h1 := (propagation 0).2.2.2.2.2.2.2.2.2
  rw [h1] at h
  have h2 : expPauli (Real.pi / 4) 2 * (expPauli (-(Real.pi / 4)) 2 * pauliProj 1 (0 + 1)) =
      expPauli (Real.pi / 4) 2 * (expPauli (-(Real.pi / 4)) 2 * pauliProj 1 0) := by rw [h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, expPauli_mul, show Real.pi / 4 + -(Real.pi / 4) = 0 by ring,
    expPauli_zero, Matrix.one_mul, Matrix.one_mul] at h2
  have := congrFun (congrFun h2 0) 1
  simp [pauliProj, pauliMat, pauliXMat, PAULIYZ.sgn] at this
  norm_num at this

/-! ## The one-qubit facts of the seven steps -/

lemma qY_zero : qY 0 = expPauli (Real.pi / 4) 2 := by
  simp [qY]

lemma qY_one : qY 1 = expPauli (-(Real.pi / 4)) 2 := by
  simp [qY]

/-- A `σ_z` flips the sign of an `x` projector (SM p. 4). -/
lemma px_mul_zPow (m a : Fin 2) : pauliProj 1 m * zPow a = zPow a * pauliProj 1 (m + a) := by
  fin_cases a
  · simp [zPow]
  · simpa [zPow] using (propagation m).1

/-- **Through `√(±iY)`** ((S28), corrected): `P_{x,m}√((−1)^t iY) = √((−1)^t iY) P_{z, 1+t+m}`, the `σ_z`
outcome `−(−1)^t m`. -/
lemma px_mul_qY (m t : Fin 2) : pauliProj 1 m * qY t = qY t * pauliProj 3 (1 + t + m) := by
  obtain rfl | rfl : t = 0 ∨ t = 1 := by fin_cases t <;> simp
  · rw [qY_zero, (propagation m).2.2.1]
    congr 2
    rw [add_zero, add_comm]
  · rw [qY_one, (propagation m).2.2.2.1]
    congr 2
    obtain rfl | rfl : m = 0 ∨ m = 1 := by fin_cases m <;> simp
    · rfl
    · rfl

lemma pauliZ_mul_self : pauliZMat * pauliZMat = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma zPow_mul (a b : Fin 2) : zPow a * zPow b = zPow (a + b) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · simp [zPow]
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simp [zPow]
    · simp [zPow, pauliZ_mul_self, show (1 + 1 : Fin 2) = 0 from rfl]

lemma ite_zero_Z (e : Fin 2) : (if e = 0 then pauliZMat else 1) = zPow (1 + e) := by
  fin_cases e <;> simp [zPow]

lemma ite_one_Z (e : Fin 2) : (if e = 1 then pauliZMat else 1) = zPow e := by
  fin_cases e <;> simp [zPow]

lemma zPow_unitary (a : Fin 2) : zPow a * (zPow a)ᴴ = 1 := by
  fin_cases a
  · simp [zPow]
  · have hZ : (pauliZMat)ᴴ = pauliZMat := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [pauliZMat, Matrix.conjTranspose_apply]
    simp [zPow, hZ, pauliZ_mul_self]

lemma qY_unitary (t : Fin 2) : qY t * (qY t)ᴴ = 1 := by
  rw [qY]
  exact expPauli_mul_conjTranspose _ _

/-- The ket left at a measured qubit of a `σ_z` step: `√((−1)^t iY)|z, 1+t+m⟩ = ±|x, m⟩`. -/
lemma act_qY_zKet (t m : Fin 2) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ act (op1 (qY t)) (zKet (1 + t + m)) = l • xKet m := by
  have h := PAULIYZ.sqrt2_inv_eq
  fin_cases t <;> fin_cases m
  · refine ⟨1, by simp, QCertBench.OPENGRAPH.state1_ext ?_ ?_⟩ <;>
      simp [qY_zero, qE 2 (by decide), op1_apply_state, zKet, ket_apply, xKet, PAULIYZ.sgn, h,
        pauliMat, pauliYMat]
  · refine ⟨1, by simp, QCertBench.OPENGRAPH.state1_ext ?_ ?_⟩ <;>
      simp [qY_zero, qE 2 (by decide), op1_apply_state, zKet, ket_apply, xKet, PAULIYZ.sgn, h,
        pauliMat, pauliYMat]
  · refine ⟨1, by simp, QCertBench.OPENGRAPH.state1_ext ?_ ?_⟩ <;>
      simp [qY_one, qE' 2 (by decide), op1_apply_state, zKet, ket_apply, xKet, PAULIYZ.sgn, h,
        pauliMat, pauliYMat]
  · refine ⟨-1, by simp, QCertBench.OPENGRAPH.state1_ext ?_ ?_⟩ <;>
      simp [qY_one, qE' 2 (by decide), op1_apply_state, zKet, ket_apply, xKet, PAULIYZ.sgn, h,
        pauliMat, pauliYMat]

end

end QCertBench.COMPACTIFY
