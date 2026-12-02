import QCertBench.FPAA.Main
import QCertBench.PHASEREFL.Sanity
import QCertBench.AA.Sanity

/-!
# FPAA: sanity checks of the statement

* **The hypotheses can hold together**, over the whole range the source covers:
  * abstract form (`Eq1`, `FixedPoint`, `NoOvercook`, `Eq3`): every `λ ∈ (0, 1]` is the `λ` of a
    unit state of `ℂ²` with `K = span{e₀}` (`eq1_hyps`); every `l` and `δ ∈ (0, 1]` are allowed;
  * programs (`ProgramClaim`, `QueryBound`): item `AA`'s bit oracle of a Boolean function `χ` is
    YLC's oracle for the good subspace (`isOracle_bitOracle`), and with item `AA`'s example
    `𝒜 = R_y(2θ)` every `λ ∈ (0, 1]` occurs (`program_hyps`).
* **`L = 1`**: `S_1 = I`, and Eq. (1)'s right side is `λ` (`L_one`).
* **`δ = 1` is Grover's search**: Eq. (1)'s right side is `sin²((2l + 1)θ)` for `λ = sin²θ`, item
  `AA`'s `Rotation` formula with `m = l` rounds (`grover_formula`); for `L = 3` the iterate is
  `G(π, −π) = −R_s R_t` (`L_three_grover`).
* **`L = 3`, `δ = 16/65`** (an explicit case with `δ < 1`): `T_{1/3}(65/16) = 5/4`, `γ = 4/5`,
  `w = 9/25`; Eq. (1) gives `P_3 = 1` at `λ = 13/25`, `P_3 = 1 − δ²` at `λ = w`, and
  `P_3 = 8629/10816 < 1 − δ²` at `λ = 1/4 < w` (`L_three_explicit`).
* **The fixed point at `λ = w`**: `P_L = 1 − δ²` exactly (`succFormula_width`).
-/

namespace QCertBench.FPAA.Sanity

open QCertBench.CIRCUIT QCertBench.Query QCertBench.PHASEREFL Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## The hypotheses can hold together -/

/-- Every `λ ∈ (0, 1]` is the `λ` of a unit state of `ℂ²` with `K = span{e₀}`. -/
theorem eq1_hyps (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) :
    ∃ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 ∧ ROT2.succProb (ROT2.K2 ℂ) ψ = a := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · obtain ⟨ψ, hn, -, -, ha⟩ := PHASEREFL.Sanity.plane_hyps a h0 h1
    exact ⟨ψ, hn, ha⟩
  · refine ⟨ROT2.e0 ℂ, ROT2.norm_e0 ℂ, ?_⟩
    rw [ROT2.succProb, ROT2.good, Submodule.starProjection_eq_self_iff.mpr (ROT2.e0_mem ℂ),
      ROT2.norm_e0, one_pow]

/-- **Item `AA`'s bit oracle of `χ` is YLC's oracle** for the good subspace of `χ`. -/
theorem isOracle_bitOracle {n : ℕ} (χ : Qubits n → Fin 2) :
    IsOracle (AA.goodSub χ) (bitOracle χ) := by
  have hK : ∀ v ∈ AA.goodSub χ, ∀ x, χ x ≠ 1 → v x = 0 := by
    intro v hv x hx
    have h := Submodule.starProjection_eq_self_iff.mpr hv
    rw [AA.starProjection_goodSub_apply] at h
    have h' := congrArg (fun w : State n => w x) h
    simp only [AA.act_goodMat_apply, ite_eq_right hx] at h'
    exact h'.symm
  have hKo : ∀ v ∈ (AA.goodSub χ)ᗮ, ∀ x, χ x = 1 → v x = 0 := by
    intro v hv x hx
    have h := Submodule.inner_right_of_mem_orthogonal (AA.ket_mem_goodSub hx) hv
    rwa [ket, EuclideanSpace.inner_single_left, map_one, one_mul] at h
  have hO : ∀ (v : State n) (b : Fin 2) (z : Qubits (n + 1)),
      act (bitOracle χ) (tensor v (ket ![b])) z =
        v (addr z) * (if target z + χ (addr z) = b then 1 else 0) := by
    intro v b z
    rw [AA.act_bitOracle_apply, tensor_apply, ket_apply, bitFlip]
    have h1 : (fun i : Fin n => Fin.append (addr z) ![target z + χ (addr z)] (Fin.castAdd 1 i)) =
        addr z := funext fun i => Fin.append_left _ _ i
    have h2 : (fun j : Fin 1 => Fin.append (addr z) ![target z + χ (addr z)] (Fin.natAdd n j)) =
        ![target z + χ (addr z)] := funext fun j => Fin.append_right _ _ j
    rw [h1, h2]
    simp only [vec1_inj]
  have hT : ∀ (v : State n) (b : Fin 2) (z : Qubits (n + 1)),
      tensor v (ket ![b]) z = v (addr z) * (if target z = b then 1 else 0) := by
    intro v b z
    rw [tensor_apply, ket_apply, AA.target_eq]
    simp only [vec1_inj]
    rfl
  have h2 : ∀ c : Fin 2, c ≠ 1 → c = 0 := by
    intro c hc; fin_cases c
    · rfl
    · exact absurd rfl hc
  constructor
  · intro v hv b
    ext z
    rw [hO, hT]
    by_cases hc : χ (addr z) = 1
    · rw [hc]
      congr 1
      generalize target z = t
      fin_cases t <;> fin_cases b <;> rfl
    · rw [hK v hv _ hc, zero_mul, zero_mul]
  · intro v hv b
    ext z
    rw [hO, hT]
    by_cases hc : χ (addr z) = 1
    · rw [hKo v hv _ hc, zero_mul, zero_mul]
    · rw [h2 _ hc, add_zero]

/-- The program's hypotheses hold for every `λ ∈ (0, 1]`: one qubit, item `AA`'s `𝒜 = R_y(2θ)`,
`χ` good on `|1⟩`, and the bit oracle of `χ`. -/
theorem program_hyps (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) :
    ∃ θ : ℝ, AA.Sanity.exU θ ∈ unitaryGroup (Qubits 1) ℂ ∧
      IsOracle (AA.goodSub AA.Sanity.exχ) (bitOracle AA.Sanity.exχ) ∧
      ROT2.succProb (AA.goodSub AA.Sanity.exχ) (act (AA.Sanity.exU θ) (ket 0)) = a := by
  obtain ⟨θ, -, -, -, -, hU, hp⟩ := AA.Sanity.theorem2_hyps a h0 h1
  exact ⟨θ, hU, isOracle_bitOracle _, by rw [← AA.goodProb_eq_succProb]; exact hp⟩

/-! ## `L = 1` -/

/-- `S_1 = I`, and Eq. (1)'s right side at `L = 1` is `λ`. -/
theorem L_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (lam : ℝ) (hlam : lam ≤ 1) :
    seqS K ψ 0 δ = 1 ∧ succFormula 1 δ lam = lam := by
  refine ⟨rfl, ?_⟩
  have hy := one_le_inv_of_le_one hδ0 hδ1
  have hc : chebTInv 1 δ⁻¹ = δ⁻¹ := by
    rw [chebTInv, Nat.cast_one, div_one, Real.cosh_arcosh hy]
  rw [succFormula, hc, chebT_one, mul_pow, Real.sq_sqrt (by linarith), ← mul_assoc, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 hδ0.ne'), one_mul]
  ring

/-! ## `δ = 1`: Grover's search -/

/-- At `δ = 1`, Eq. (1)'s right side for `λ = sin²θ` (`0 ≤ θ ≤ π/2`) is `sin²((2l + 1)θ)`, item
`AA`'s formula after `l` rounds of Grover's iterate. -/
theorem grover_formula (l : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    succFormula (2 * l + 1) 1 (Real.sin θ ^ 2) = Real.sin ((2 * l + 1 : ℕ) * θ) ^ 2 := by
  have hc : chebTInv (2 * l + 1) (1 : ℝ)⁻¹ = 1 := by
    rw [inv_one, chebTInv, Real.arcosh_zero, zero_div, Real.cosh_zero]
  have hcos : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
    rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith)
      h1)]
  rw [succFormula, hc, one_mul, hcos, chebT_cos, one_pow, one_mul, ← Real.sin_sq_add_cos_sq
    ((2 * l + 1 : ℕ) * θ)]
  ring

/-- `L = 3`, `δ = 1`: `α₁ = π`, `β₁ = −π`, and `G(α₁, β₁) = −R_s R_t`. -/
theorem L_three_grover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s t : E) :
    alpha 1 1 1 = Real.pi ∧ beta 1 1 1 = -Real.pi ∧
      ylcG s t (alpha 1 1 1) (beta 1 1 1) = -(ROT2.reflState s * ROT2.reflState t) := by
  obtain ⟨h1, h2, h3⟩ := grover_proof E 1 1 le_rfl le_rfl
  exact ⟨h1, h2, h3 s t⟩

/-! ## `L = 3`, `δ = 16/65` -/

lemma chebT_three (y : ℝ) : chebT 3 y = 4 * y ^ 3 - 3 * y := by
  have h3 : chebT 3 y = 2 * y * chebT 2 y - chebT 1 y := chebT_add_two 1 y
  have h2 : chebT 2 y = 2 * y * chebT 1 y - chebT 0 y := chebT_add_two 0 y
  rw [h3, h2, chebT_one, chebT_zero]
  ring

lemma chebTInv_example : chebTInv 3 (16 / 65 : ℝ)⁻¹ = 5 / 4 := by
  symm
  refine eq_chebTInv (by norm_num) (by norm_num) ?_
  rw [chebT_three]
  norm_num

lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The explicit case `L = 3`, `δ = 16/65`: `γ = 4/5`, `w = 9/25`, and the values of Eq. (1)'s right
side at `λ = 13/25` (`1`), `λ = w` (`1 − δ²`) and `λ = 1/4` (`8629/10816 < 1 − δ²`). -/
theorem L_three_explicit :
    gam 3 (16 / 65) = 4 / 5 ∧ width 3 (16 / 65) = 9 / 25 ∧
      succFormula 3 (16 / 65) (13 / 25) = 1 ∧
      succFormula 3 (16 / 65) (9 / 25) = 1 - (16 / 65) ^ 2 ∧
      succFormula 3 (16 / 65) (1 / 4) = 8629 / 10816 ∧ (8629 / 10816 : ℝ) < 1 - (16 / 65) ^ 2 := by
  set s := Real.sqrt 3 with hs_def
  have hs : s ^ 2 = 3 := sqrt_three_sq
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have e12 : (1 : ℝ) - 13 / 25 = (2 * s / 5) ^ 2 := by linear_combination (-4 / 25 : ℝ) * hs
  have e34 : (1 : ℝ) - 1 / 4 = (s / 2) ^ 2 := by linear_combination (-1 / 4 : ℝ) * hs
  have h12 : Real.sqrt (1 - 13 / 25) = 2 * s / 5 := by
    rw [e12]; exact Real.sqrt_sq (by positivity)
  have h16 : Real.sqrt (1 - 9 / 25) = 4 / 5 := by
    rw [show (1 : ℝ) - 9 / 25 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h34 : Real.sqrt (1 - 1 / 4) = s / 2 := by
    rw [e34]; exact Real.sqrt_sq (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [gam, chebTInv_example]; norm_num
  · rw [width, chebTInv_example]; norm_num
  · rw [succFormula, chebTInv_example, h12, chebT_three]
    have hz : 4 * (5 / 4 * (2 * s / 5)) ^ 3 - 3 * (5 / 4 * (2 * s / 5)) = 0 := by
      linear_combination (1 / 2 : ℝ) * s * hs
    rw [hz]
    ring
  · rw [succFormula, chebTInv_example, h16, chebT_three]; norm_num
  · rw [succFormula, chebTInv_example, h34, chebT_three]
    have hz : 4 * (5 / 4 * (s / 2)) ^ 3 - 3 * (5 / 4 * (s / 2)) = 135 / 128 * s := by
      linear_combination (500 / 512 : ℝ) * s * hs
    rw [hz]
    linear_combination (-(16 / 65 : ℝ) ^ 2 * (135 / 128) ^ 2) * hs


/-! ## The fixed point at `λ = w` -/

/-- **At `λ = w`, `P_L = 1 − δ²` exactly.** -/
theorem succFormula_width (L : ℕ) (δ : ℝ) :
    succFormula L δ (width L δ) = 1 - δ ^ 2 := by
  have hc := chebTInv_pos L δ⁻¹
  have hx : chebTInv L δ⁻¹ * Real.sqrt (1 - width L δ) = 1 := by
    rw [width, sub_sub_cancel, ← inv_pow, Real.sqrt_sq (inv_pos.2 hc).le, mul_inv_cancel₀ hc.ne']
  rw [succFormula, hx]
  simp [chebT, Polynomial.Chebyshev.T_eval_one]

end

end QCertBench.FPAA.Sanity
