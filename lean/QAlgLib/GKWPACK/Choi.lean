import QAlgLib.GKWPACK.Pure

/-!
# GKWPACK: Eqs. (75)–(77) and Fact 4.14

GKW24 p. 27. The amplitudes of `|ι_W⟩` are `2^{-n/2} W_{yz}` (item CTADAPTIVE's `choiState_append`),
so `‖|ι_W⟩‖² = 2^{-n} ∑ |W_{yz}|² = ‖W‖²_HS` (Eqs. (75)–(77) with `W = U − e^{iθ}V`). Fact 4.14 then
follows from (68) for the unit vectors `|ι_U⟩, |ι_V⟩`, as printed ("By (68), it suffices to observe
the following").
-/

namespace QAlgLib.GKWPACK

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

lemma card_qubits_real (n : ℕ) : (Fintype.card (Qubits n) : ℝ) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  ring

/-- `‖|ι_W⟩‖² = ‖W‖²_HS` for every `n`-qubit matrix `W`: Eqs. (75)–(77). -/
lemma norm_choiState_sq (W : Op n) : ‖choiState W‖ ^ 2 = hsNorm W ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_qubits_add, hsNorm_sq, card_qubits_real]
  simp only [choiState_append, norm_mul, mul_pow]
  simp only [← Finset.mul_sum]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity), Finset.sum_comm, div_eq_inv_mul]

/-- **Eqs. (75)–(77).** -/
theorem eq_75_77 : Eq_75_77 := by
  intro n U V _ _ θ
  rw [← choiState_sub_smul, norm_choiState_sq]

lemma norm_choiState_sub_smul (U V : Op n) (c : ℂ) :
    ‖choiState U - c • choiState V‖ = hsNorm (U - c • V) := by
  rw [← choiState_sub_smul, ← Real.sqrt_sq (norm_nonneg _), norm_choiState_sq,
    Real.sqrt_sq (hsNorm_nonneg _)]

/-- **Fact 4.14**, Eq. (74). -/
theorem fact_4_14 : Fact_4_14 := by
  intro n U V hU hV
  obtain ⟨htd, hle, heq, -, hleast⟩ :=
    eq_66_68 (Qubits (n + n)) (choiState U) (choiState V) (norm_choiState hU) (norm_choiState hV)
  have hfun : (fun θ : ℝ => hsNorm (U - Complex.exp (θ * Complex.I) • V)) =
      fun θ : ℝ => ‖choiState U - Complex.exp (θ * Complex.I) • choiState V‖ := by
    funext θ
    rw [norm_choiState_sub_smul]
  refine ⟨√(2 - 2 * ‖⟪choiState U, choiState V⟫_ℂ‖), ?_, ?_⟩
  · rw [hfun]
    exact hleast
  · rw [htd, ← heq]
    exact hle

end

end QAlgLib.GKWPACK
