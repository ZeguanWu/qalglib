import QCertBench.EXACTUNIV.Statement
import QCertBench.CIRCUIT.Basic
import QCertBench.CIRCUIT.Gates

/-!
# EXACTUNIV: sanity checks

Not part of the proof. They show that the definitions are the intended objects and that the
claims' hypotheses can hold together.

* The rotations are NC's exponential forms: `R_x(θ) = cos(θ/2) I − i sin(θ/2) X`,
  `R_y(θ) = cos(θ/2) I − i sin(θ/2) Y` (CIRCUIT's `ryMat`) and `R_z(θ) = cos(θ/2) I − i sin(θ/2) Z`
  (NC Eqs. (4.4)–(4.6), middle expressions).
* The identity and NC's first elimination matrix `U₁` of Eq. (4.45) (on three components) are
  two-level; `UnivGate`'s symbols are CIRCUIT's one-qubit gates and `CNOT`.
* `ControlledGate` holds for `U = X` with the one-instruction circuit `CNOT`.
* MBU-6: for `d = 1` the unitary `[−1]` is not a product of `k ≤ d(d−1)/2 = 0` two-level unitaries,
  so `TwoLevelDecomposition` needs `d ≥ 2`.
* For `n ≤ 2` there are no work wires: tensoring with the empty work register is the identity, so
  `Universality`'s conclusion is the operator equality `C = U` (checked for `n = 1` and `n = 2`).
-/

namespace QCertBench.EXACTUNIV.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.EXACTUNIV

noncomputable section

/-- `Y = [[0, −i], [i, 0]]` and `Z = [[1, 0], [0, −1]]` (NC Eq. (4.1)). -/
def Ymat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- `Z`. -/
def Zmat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- NC Eq. (4.4): `R_x(θ) = cos(θ/2) I − i sin(θ/2) X`. -/
theorem rxMat_eq (θ : ℝ) :
    rxMat θ = (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliXMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rxMat, pauliXMat]

/-- NC Eq. (4.5): `R_y(θ) = cos(θ/2) I − i sin(θ/2) Y` (CIRCUIT's `ryMat`). -/
theorem ryMat_eq (θ : ℝ) :
    ryMat θ = (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • Ymat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ryMat, Ymat] <;>
    first
    | linear_combination (-Complex.sin ((θ : ℂ) / 2)) * Complex.I_sq
    | linear_combination (Complex.sin ((θ : ℂ) / 2)) * Complex.I_sq

/-- NC Eq. (4.6): `R_z(θ) = cos(θ/2) I − i sin(θ/2) Z`. -/
theorem rzMat_eq (θ : ℝ) :
    rzMat θ = (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • Zmat := by
  have e1 : Complex.exp (-((θ : ℂ) / 2 * Complex.I)) =
      Complex.cos ((θ : ℂ) / 2) - Complex.I * Complex.sin ((θ : ℂ) / 2) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have e2 : Complex.exp ((θ : ℂ) / 2 * Complex.I) =
      Complex.cos ((θ : ℂ) / 2) + Complex.I * Complex.sin ((θ : ℂ) / 2) := by
    rw [Complex.exp_mul_I]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rzMat, Zmat] <;> first | exact e1 | exact e2

/-- The identity is two-level. -/
theorem isTwoLevel_one {ι : Type*} [DecidableEq ι] [Nonempty ι] :
    IsTwoLevel (1 : Matrix ι ι ℂ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨i, i, fun _ _ _ => rfl⟩

/-- NC Eq. (4.45)'s `U₁ = [[a*/r, b*/r, 0], [b/r, −a/r, 0], [0, 0, 1]]` is two-level (on the first
two components), for any `a, b` and `r`. -/
theorem isTwoLevel_U1 (a b r : ℂ) :
    IsTwoLevel (!![star a / r, star b / r, 0; b / r, -a / r, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℂ) := by
  refine ⟨0, 1, fun k l h => ?_⟩
  fin_cases k <;> fin_cases l <;> simp_all

/-- `UnivGate`'s symbols mean CIRCUIT's `R_φ`, `R_y(θ)` and `CNOT`. -/
theorem univMat_eq (φ θ : ℝ) :
    univMat 1 (UnivGate.phase φ) = op1 (phaseMat φ) ∧ univMat 1 (UnivGate.Ry θ) = op1 (ryMat θ) ∧
      univMat 2 UnivGate.CNOT = controlled (op1 pauliXMat) :=
  ⟨rfl, rfl, rfl⟩

/-- `ControlledGate` for `U = X`: the circuit with the single instruction `CNOT` on wires `0, 1`. -/
theorem controlled_X :
    Circuit.eval univMat [⟨UnivGate.CNOT, Function.Embedding.refl (Fin 2)⟩] =
      controlled (op1 pauliXMat) := by
  rw [Circuit.eval, Circuit.eval, Matrix.one_mul, Instr.eval, embed_refl]
  rfl

/-- **MBU-6**: on a one-dimensional space, `[−1]` is unitary but is not a product of
`k ≤ 1 · 0 / 2 = 0` two-level unitaries. -/
theorem scalar_case :
    (-1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ unitaryGroup (Fin 1) ℂ ∧
      ¬ ∃ (k : ℕ) (V : Fin k → Matrix (Fin 1) (Fin 1) ℂ),
        k ≤ Fintype.card (Fin 1) * (Fintype.card (Fin 1) - 1) / 2 ∧
        (∀ i, V i ∈ unitaryGroup (Fin 1) ℂ ∧ IsTwoLevel (V i)) ∧
        (-1 : Matrix (Fin 1) (Fin 1) ℂ) = (List.ofFn V).prod := by
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, one_mul]
  · rintro ⟨k, V, hk, -, h⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have h' := congrFun (congrFun h 0) 0
    simp at h'
    norm_num at h'

/-- An empty work register does nothing: `|ψ⟩ ⊗ |⟩ = |ψ⟩`. -/
theorem tensor_empty {n : ℕ} (ψ : State n) : tensor ψ (ket fun _ : Fin 0 => 0) = ψ := by
  ext z
  rw [tensor_apply, ket_apply, ite_eq_left (Subsingleton.elim _ _), mul_one]
  rfl

/-- **No work wires for `n ≤ 2`**: with an empty work register, `Universality`'s conclusion is the
operator equality `C = U`. -/
theorem conclusion_iff {n : ℕ} (C U : Op n) :
    (∀ ψ : State n, act (C : Op (n + 0)) (tensor ψ (ket fun _ : Fin 0 => 0)) =
      tensor (act U ψ) (ket fun _ : Fin 0 => 0)) ↔ C = U := by
  constructor
  · intro h
    ext x y
    have hy := congrArg (fun φ : State n => φ x) (h (ket y))
    simp only [tensor_empty] at hy
    rw [act_ket, act_ket] at hy
    exact hy
  · rintro rfl ψ
    rw [tensor_empty, tensor_empty]

/-- For `n = 1` and `n = 2` the register of `Universality` is the data register. -/
theorem no_work_wires : (1 : ℕ) + (1 - 2) = 1 ∧ (2 : ℕ) + (2 - 2) = 2 := ⟨rfl, rfl⟩

end

end QCertBench.EXACTUNIV.Sanity
