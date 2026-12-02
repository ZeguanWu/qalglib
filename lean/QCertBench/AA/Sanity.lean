import QCertBench.AA.Basic

/-!
# AA: sanity checks of the statement

* The hypotheses of `Rotation`, `MeasureAfter` and `Theorem2` can hold together, over the whole
  range the source covers: for every `a ∈ (0, 1]` (Theorem 2), every `a ∈ (0, 1)` (BHMT p. 7) and
  every real `θ` (block form), with `𝒜 = R_y(2θ)` on one qubit and `χ` true on `|1⟩`.
* The definitions mean what the header of `Statement.lean` says: `S₀` changes the sign of `|0⟩`
  only, `goodProb` is `∑_{χ(x) = 1} |φ_x|²` and is `‖P_K φ‖²`, the good basis states are in the
  good subspace and the others are orthogonal to it, and the access grants exactly `𝒜`, `𝒜⁻¹` and
  `S_χ`.
* The success condition is not trivial: a state can have good probability `0`.
-/

namespace QCertBench.AA.Sanity

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## The definitions -/

/-- `S₀` changes the sign of the zero state and of no other basis state. -/
theorem refl0_ket {n : ℕ} (x : Qubits n) :
    act (refl0 n) (ket x) = if x = 0 then -ket x else ket x := by
  rw [refl0, act_sub, act_one, act_smul, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    act_proj, ket_apply]
  by_cases h : x = 0
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, one_smul, two_smul]
    abel
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_smul, smul_zero, sub_zero]

/-- The probability of a good outcome, as a sum over good labels. -/
theorem goodProb_sum {n : ℕ} (χ : Qubits n → Fin 2) (φ : State n) :
    goodProb χ φ = ∑ x ∈ Finset.univ.filter (fun x => χ x = 1), ‖φ x‖ ^ 2 :=
  goodProb_eq_sum χ φ

/-- It is BHMT's `a = ⟨Ψ₁|Ψ₁⟩ = ‖P_K φ‖²` (item `ROT2`'s `succProb`). -/
theorem goodProb_succProb {n : ℕ} (χ : Qubits n → Fin 2) (φ : State n) :
    goodProb χ φ = ROT2.succProb (goodSub χ) φ :=
  goodProb_eq_succProb χ φ

theorem ket_good {n : ℕ} {χ : Qubits n → Fin 2} {x : Qubits n} (h : χ x = 1) :
    ket x ∈ goodSub χ :=
  ket_mem_goodSub h

theorem ket_bad {n : ℕ} {χ : Qubits n → Fin 2} {x : Qubits n} (h : χ x ≠ 1) :
    ket x ∈ (goodSub χ)ᗮ :=
  ket_mem_goodSub_orthogonal h

/-- The access: `𝒜` with its inverse and without control, `S_χ` with neither. -/
theorem access_spec :
    (access .A).inverse = true ∧ (access .A).controlled = false ∧
      (access .chi).inverse = false ∧ (access .chi).controlled = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The success condition is not trivial: if `χ(0) = 0`, the state `|0⟩` has good probability
`0`. -/
theorem goodProb_ket_zero {n : ℕ} (χ : Qubits n → Fin 2) (h : χ 0 = 0) :
    goodProb χ (ket 0) = 0 := by
  rw [goodProb_eq_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x ≠ 0 := by
    rintro rfl
    rw [Finset.mem_filter, h] at hx
    exact absurd hx.2 (by decide)
  rw [ket_apply, ite_eq_right hx', norm_zero]
  norm_num

/-! ## The hypotheses can hold together -/

/-- The example algorithm: `R_y(2θ)` on one qubit. -/
def exU (θ : ℝ) : Op 1 :=
  (Gate.Ry (2 * θ)).mat

/-- The example Boolean function: good when the qubit is `1`. -/
def exχ : Qubits 1 → Fin 2 :=
  fun x => x 0

theorem ket_zero_one : ket (0 : Qubits 1) = ket ![0] := by
  congr 1
  funext i
  fin_cases i
  rfl

theorem exU_unitary (θ : ℝ) : exU θ ∈ unitaryGroup (Qubits 1) ℂ :=
  (gate_mat_mem_unitaryGroup_and_adjoint _).1

theorem exU_ket (θ : ℝ) :
    act (exU θ) (ket 0) = (Real.sin θ : ℂ) • ket ![1] + (Real.cos θ : ℂ) • ket ![0] := by
  rw [ket_zero_one, exU, Gate.mat, act_op1_ket, add_comm]
  simp [ryMat, mul_div_cancel_left₀ θ (two_ne_zero' ℝ)]

theorem exχ_ket_one : ket ![1] ∈ goodSub exχ :=
  ket_mem_goodSub rfl

theorem exχ_ket_zero : ket ![0] ∈ (goodSub exχ)ᗮ :=
  ket_mem_goodSub_orthogonal (by decide)

theorem goodProb_ex (φ : State 1) : goodProb exχ φ = ‖φ ![1]‖ ^ 2 := by
  rw [goodProb_eq_sum]
  have h : Finset.univ.filter (fun x : Qubits 1 => exχ x = 1) = {![1]} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton, qubits1_eq x, vec1_inj]
    simp [exχ]
  rw [h, Finset.sum_singleton]

theorem goodProb_exU (θ : ℝ) : goodProb exχ (act (exU θ) (ket 0)) = Real.sin θ ^ 2 := by
  rw [goodProb_ex, exU_ket, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ket_apply,
    ket_apply, ite_eq_left rfl, ite_eq_right vec1_zero_ne_one.symm, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The hypotheses of the block form (`Rotation`), for every real `θ`. -/
theorem rotation_hyps (θ : ℝ) :
    exU θ ∈ unitaryGroup (Qubits 1) ℂ ∧ ket ![1] ∈ goodSub exχ ∧ ket ![0] ∈ (goodSub exχ)ᗮ ∧
      ‖ket (![1] : Qubits 1)‖ = 1 ∧ ‖ket (![0] : Qubits 1)‖ = 1 ∧
      act (exU θ) (ket 0) = (Real.sin θ : ℂ) • ket ![1] + (Real.cos θ : ℂ) • ket ![0] :=
  ⟨exU_unitary θ, exχ_ket_one, exχ_ket_zero, norm_ket _, norm_ket _, exU_ket θ⟩

/-- Every `a ∈ [0, 1]` has its angle: `sin²θ = a`, `0 ≤ θ ≤ π/2`, and `0 < θ` if `0 < a`. -/
theorem angle_exists (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∃ θ : ℝ, Real.sin θ ^ 2 = a ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ (0 < a → 0 < θ) := by
  have hs : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr h1
  refine ⟨Real.arcsin (Real.sqrt a), ?_, Real.arcsin_nonneg.mpr (Real.sqrt_nonneg a),
    Real.arcsin_le_pi_div_two _, fun ha => Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha)⟩
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hs, Real.sq_sqrt h0]

/-- The hypotheses of `Theorem2`, for every `a ∈ (0, 1]`. -/
theorem theorem2_hyps (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) :
    ∃ θ : ℝ, 0 < a ∧ Real.sin θ ^ 2 = a ∧ 0 < θ ∧ θ ≤ Real.pi / 2 ∧
      exU θ ∈ unitaryGroup (Qubits 1) ℂ ∧ goodProb exχ (act (exU θ) (ket 0)) = a := by
  obtain ⟨θ, hθ, _, hθ2, hθ0⟩ := angle_exists a h0.le h1
  exact ⟨θ, h0, hθ, hθ0 h0, hθ2, exU_unitary θ, (goodProb_exU θ).trans hθ⟩

/-- The hypotheses of `MeasureAfter`, for every `a ∈ (0, 1)`. -/
theorem measureAfter_hyps (a : ℝ) (h0 : 0 < a) (h1 : a < 1) :
    ∃ θ : ℝ, exU θ ∈ unitaryGroup (Qubits 1) ℂ ∧
      0 < goodProb exχ (act (exU θ) (ket 0)) ∧ goodProb exχ (act (exU θ) (ket 0)) < 1 ∧
      Real.sin θ ^ 2 = goodProb exχ (act (exU θ) (ket 0)) ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      goodProb exχ (act (exU θ) (ket 0)) = a := by
  obtain ⟨θ, hθ, hθ0, hθ2, _⟩ := angle_exists a h0.le h1.le
  have hp : goodProb exχ (act (exU θ) (ket 0)) = a := (goodProb_exU θ).trans hθ
  exact ⟨θ, exU_unitary θ, hp ▸ h0, hp ▸ h1, (goodProb_exU θ).symm, hθ0, hθ2, hp⟩

end

end QCertBench.AA.Sanity
