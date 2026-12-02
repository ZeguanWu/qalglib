import QCertBench.QFT.Statement
import QCertBench.DFT.Basic
import QCertBench.CIRCUIT.Basic

/-!
# QFT: `F_{2^n}` on `n` qubits

`F_{2^n}` on CIRCUIT's labels (`qftOp`): its entries, unitarity and its action on basis states
(de Wolf §4.4–4.5, arXiv:1907.09415v6; Dervovic et al. (6)–(7), arXiv:1802.08227v1). Everything
is DFT's (`QCertBench.DFT.Basic`), read through `labelEquiv`.
-/

namespace QCertBench.QFT

open QCertBench.CIRCUIT Matrix

noncomputable section

variable {n : ℕ}

/-- `labelEquiv` reads a label as CIRCUIT's integer `toNat`. -/
lemma labelEquiv_apply (x : Qubits n) : ((labelEquiv n x : Fin (2 ^ n)) : ℕ) = toNat x := by
  rw [toNat_eq]
  rfl

/-- `1/√(2^n)` as DFT writes it (`DFT.scale (2^n)`) and as the statement writes it. -/
lemma scale_two_pow (n : ℕ) : DFT.scale (2 ^ n) = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ := by
  simp [DFT.scale]

lemma qftOp_apply (x y : Qubits n) :
    qftOp n x y = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * DFT.root (2 ^ n) ^ (toNat x * toNat y) := by
  rw [qftOp, submatrix_apply, DFT.dft_apply, labelEquiv_apply, labelEquiv_apply, scale_two_pow]

lemma conjTranspose_qftOp_apply (x y : Qubits n) :
    (qftOp n)ᴴ x y =
      ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * DFT.root (2 ^ n) ^ (-((toNat x : ℤ) * (toNat y : ℤ))) := by
  rw [qftOp, conjTranspose_submatrix, submatrix_apply, DFT.conjTranspose_dft_apply,
    labelEquiv_apply, labelEquiv_apply, scale_two_pow]

lemma conjTranspose_qftOp_mul_qftOp : (qftOp n)ᴴ * qftOp n = 1 := by
  rw [qftOp, conjTranspose_submatrix, submatrix_mul_equiv, DFT.conjTranspose_dft_mul_dft,
    submatrix_one_equiv]

/-- de Wolf §4.4: "this will be an `n`-qubit unitary". -/
lemma qftOp_mem_unitaryGroup : qftOp n ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact conjTranspose_qftOp_mul_qftOp

lemma inv_qftOp : (qftOp n)⁻¹ = (qftOp n)ᴴ :=
  inv_eq_left_inv conjTranspose_qftOp_mul_qftOp

/-- A state is the sum of its amplitudes times the basis states. -/
lemma eq_sum_ket (φ : State n) : φ = ∑ x : Qubits n, φ x • ket x := by
  ext y
  simp [ket_apply]

/-- An operator maps `|y⟩` to its column `y`, `∑_x U_{xy} |x⟩`. -/
lemma act_ket_eq_sum (U : Op n) (y : Qubits n) : act U (ket y) = ∑ x : Qubits n, U x y • ket x := by
  conv_lhs => rw [eq_sum_ket (act U (ket y))]
  simp [act_ket]

/-- Operators with the same action on basis states are equal. -/
lemma op_ext_ket {U V : Op n} (h : ∀ y, act U (ket y) = act V (ket y)) : U = V := by
  ext x y
  have := congrArg (fun φ : State n => φ x) (h y)
  simpa [act_ket] using this

/-- de Wolf §4.5; Dervovic et al. (6): `F_N|k⟩ = (1/√N) ∑_j ω_N^{jk} |j⟩`. -/
lemma act_qftOp_ket (k : Qubits n) :
    act (qftOp n) (ket k) =
      ∑ j : Qubits n, (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
        DFT.root (2 ^ n) ^ (toNat j * toNat k)) • ket j := by
  rw [act_ket_eq_sum]
  simp only [qftOp_apply]

/-- Dervovic et al. (7): `F_N^† |k⟩ = (1/√N) ∑_j ω_N^{-kj} |j⟩`. -/
lemma act_conjTranspose_qftOp_ket (k : Qubits n) :
    act (qftOp n)ᴴ (ket k) =
      ∑ j : Qubits n, (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
        DFT.root (2 ^ n) ^ (-((toNat k : ℤ) * (toNat j : ℤ)))) • ket j := by
  rw [act_ket_eq_sum]
  simp only [conjTranspose_qftOp_apply, mul_comm ((toNat _ : ℕ) : ℤ) ((toNat k : ℕ) : ℤ)]

theorem labels : Labels :=
  fun _ x => labelEquiv_apply x

theorem qubitForm : QubitForm :=
  fun _ => ⟨qftOp_mem_unitaryGroup, act_qftOp_ket, act_conjTranspose_qftOp_ket⟩

end

end QCertBench.QFT
