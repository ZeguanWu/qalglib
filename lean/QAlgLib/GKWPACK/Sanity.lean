import QAlgLib.GKWPACK.Basic
import QAlgLib.TRACEDIST.Pure

/-!
# GKWPACK: sanity checks

* The definitions against the source: `‖U‖_HS = 1` for a unitary, as the normalization `1/d` in
  `√(Tr(A†A)/d)` intends.
* The hypotheses of every claim can hold together, for every `n` (and every `ε₀ > 0` in
  `Fact_4_16_restricted`), with `A ≠ B` in `Eq_78_80`.
* The conclusion of `Fact_4_16_restricted` is not trivial: two unitaries that differ by a global
  phase have Choi states at trace distance `0`.
* `printed_eq80_fails`: the counterexample to the printed line before (80) and to (80) itself
  (issue USYN-19). For `n ≥ 6`, `A = iπ|0⟩⟨0|` and `B = −A` are skew-Hermitian with
  `‖A‖_HS, ‖B‖_HS ≤ 1/2` and `e^A = e^B`, while `A ≠ B`; so `‖e^A − e^B‖_HS ≥ ‖A − B‖_HS/3` fails.
-/

namespace QAlgLib.GKWPACK

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open scoped InnerProductSpace

noncomputable section

/-! ## The definitions against the source -/

/-- `‖I‖_HS = 1`: the normalization of p. 27. -/
theorem hsNorm_one (n : ℕ) : hsNorm (1 : Op n) = 1 :=
  hsNorm_of_mem_unitaryGroup (one_mem _)

/-- Every unitary has `‖U‖_HS = 1`. -/
theorem hsNorm_unitary {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) : hsNorm U = 1 :=
  hsNorm_of_mem_unitaryGroup hU

/-! ## The hypotheses can hold together -/

/-- `Eq_66_68`: two orthogonal unit vectors. -/
theorem hyps_66_68 : ‖(ket 0 : State 1)‖ = 1 ∧ ‖(ket 1 : State 1)‖ = 1 ∧
    ⟪(ket 0 : State 1), ket 1⟫_ℂ = 0 := by
  refine ⟨norm_ket _, norm_ket _, ?_⟩
  have h01 : (0 : Qubits 1) ≠ 1 := by
    intro h
    have := congrFun h 0
    simp at this
  rw [ket, EuclideanSpace.inner_single_left, ket_apply, ite_eq_right h01, mul_zero]

/-- `Eq_75_77`, `Fact_4_14`: unitaries exist for every `n`. -/
theorem hyps_fact_4_14 (n : ℕ) : (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ :=
  one_mem _

/-- `Eq_78_80`: two different skew-Hermitian `A, B` with operator norms `1/2`, for every `n`. -/
theorem hyps_78_80 (n : ℕ) :
    ∃ A B : Op n, A + Aᴴ = 0 ∧ B + Bᴴ = 0 ∧ ‖act A‖ ≤ 1 / 2 ∧ ‖act B‖ ≤ 1 / 2 ∧ A ≠ B := by
  have hskew : ((Complex.I / 2) • (1 : Op n)) + ((Complex.I / 2) • (1 : Op n))ᴴ = 0 := by
    rw [conjTranspose_smul, conjTranspose_one, ← add_smul]
    have : star (Complex.I / 2) = -(Complex.I / 2) := by
      exact Complex.ext (by simp) (by simp; norm_num)
    rw [this, add_neg_cancel, zero_smul]
  have hnorm : ‖act ((Complex.I / 2) • (1 : Op n))‖ ≤ 1 / 2 := by
    rw [act_smul, act_one, norm_smul, norm_one, mul_one, norm_div, Complex.norm_I]
    norm_num
  refine ⟨(Complex.I / 2) • 1, -((Complex.I / 2) • 1), hskew, ?_, hnorm, ?_, ?_⟩
  · rw [conjTranspose_neg, ← neg_add, hskew, neg_zero]
  · have hneg : act (-((Complex.I / 2) • (1 : Op n))) = -act ((Complex.I / 2) • (1 : Op n)) := by
      simp [act]
    rw [hneg, norm_neg]
    exact hnorm
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.neg_apply] at h1
    have h2 : Complex.I = 0 := by linear_combination h1
    exact Complex.I_ne_zero h2

/-- `Fact_4_16_restricted`: for every `ε₀ > 0` and every `n`, the range of `ε` is not empty. -/
theorem hyps_fact_4_16 (ε₀ : ℝ) (h₀ : 0 < ε₀) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ((2 : ℝ) ^ n)⁻¹ :=
  ⟨min ε₀ ((2 : ℝ) ^ n)⁻¹, lt_min h₀ (by positivity), min_le_left _ _, min_le_right _ _⟩

/-! ## The conclusion of Fact 4.16 is not trivial -/

/-- Unitaries that differ by a global phase have Choi states at trace distance `0`. -/
theorem traceDist_choiState_phase {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) :
    traceDist (ketbra (choiState U)) (ketbra (choiState (c • U))) = 0 := by
  have h1 := norm_choiState hU
  have h2 : ‖choiState (c • U)‖ = 1 := by rw [choiState_smul, norm_smul, hc, h1, one_mul]
  rw [(pureStates_claim _ _ _ h1 h2).2.2, choiState_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, h1]
  simp [hc]

/-! ## The counterexample to the printed (80) (issue USYN-19) -/

/-- The diagonal of `iπ|0⟩⟨0|`. -/
def cexDiag (n : ℕ) : Qubits n → ℂ := fun x => if x = 0 then (Real.pi : ℂ) * Complex.I else 0

lemma cexDiag_zero (n : ℕ) : cexDiag n 0 = (Real.pi : ℂ) * Complex.I := by
  simp [cexDiag]

lemma cexDiag_of_ne {n : ℕ} {x : Qubits n} (hx : x ≠ 0) : cexDiag n x = 0 := by
  simp [cexDiag, hx]

lemma sum_norm_cexDiag (n : ℕ) (c : ℝ) :
    ∑ x : Qubits n, ‖(c : ℂ) * cexDiag n x‖ ^ 2 = c ^ 2 * Real.pi ^ 2 := by
  rw [Finset.sum_eq_single 0 (fun x _ hx => by rw [cexDiag_of_ne hx]; simp)
    (fun h => absurd (Finset.mem_univ _) h), cexDiag_zero]
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, mul_pow,
    sq_abs]

lemma exp_diag_cex (n : ℕ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    NormedSpace.exp (diagonal (s • cexDiag n)) = diagonal fun x => if x = 0 then -1 else 1 := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  by_cases hx : x = 0
  · subst hx
    rw [Pi.smul_apply, cexDiag_zero, smul_eq_mul, ite_eq_left rfl]
    rcases hs with rfl | rfl
    · rw [one_mul, Complex.exp_pi_mul_I]
    · rw [neg_one_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  · rw [Pi.smul_apply, cexDiag_of_ne hx, smul_eq_mul, mul_zero, Complex.exp_zero, ite_eq_right hx]

/-- **The counterexample** (issue USYN-19): for `n ≥ 6`, `A = iπ|0⟩⟨0|` and `B = −A` satisfy the
printed hypotheses of (78)–(80) (skew-Hermitian, `‖A‖_HS, ‖B‖_HS ≤ 1/2`), and `e^A = e^B` while
`A ≠ B`; so (80), `‖e^A − e^B‖_HS ≥ ‖A − B‖_HS/3`, fails. -/
theorem printed_eq80_fails (n : ℕ) (hn : 6 ≤ n) :
    ∃ A B : Op n, A + Aᴴ = 0 ∧ B + Bᴴ = 0 ∧ hsNorm A ≤ 1 / 2 ∧ hsNorm B ≤ 1 / 2 ∧
      NormedSpace.exp A = NormedSpace.exp B ∧ A ≠ B ∧
      hsNorm (NormedSpace.exp A - NormedSpace.exp B) < hsNorm (A - B) / 3 := by
  have hcard : (Fintype.card (Qubits n) : ℝ) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have h64 : (64 : ℝ) ≤ 2 ^ n := by
    have : (2 : ℝ) ^ 6 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at this ⊢; linarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  -- `A = diagonal (c • d)` with `c = ±1, ±2`
  have hdiag : ∀ c : ℝ, hsNorm (diagonal ((c : ℂ) • cexDiag n)) =
      Real.sqrt (c ^ 2 * Real.pi ^ 2 / 2 ^ n) := by
    intro c
    rw [hsNorm_diagonal, hcard]
    congr 2
    simpa [Pi.smul_apply, smul_eq_mul] using sum_norm_cexDiag n c
  have hskew : ∀ c : ℝ, diagonal ((c : ℂ) • cexDiag n) + (diagonal ((c : ℂ) • cexDiag n))ᴴ = 0 := by
    intro c
    rw [diagonal_conjTranspose, diagonal_add]
    convert diagonal_zero (n := Qubits n) (α := ℂ) using 2
    funext x
    by_cases hx : x = 0
    · subst hx
      simp only [Pi.star_apply, Pi.smul_apply, cexDiag_zero, smul_eq_mul,
        star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    · simp [cexDiag_of_ne hx]
  have hsmall : ∀ c : ℝ, c ^ 2 = 1 → hsNorm (diagonal ((c : ℂ) • cexDiag n)) ≤ 1 / 2 := by
    intro c hc
    rw [hdiag, hc, one_mul, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨diagonal (((1 : ℝ) : ℂ) • cexDiag n), diagonal (((-1 : ℝ) : ℂ) • cexDiag n),
    hskew 1, hskew (-1), hsmall 1 (by norm_num), hsmall (-1) (by norm_num), ?_, ?_, ?_⟩
  · rw [exp_diag_cex n _ (Or.inl (by simp)), exp_diag_cex n _ (Or.inr (by simp))]
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simp only [diagonal_apply_eq, Pi.smul_apply, cexDiag_zero, smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) * Complex.I = 0 := by push_cast at h1; linear_combination h1 / 2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hpi0.ne' (by exact_mod_cast h3)
    · exact Complex.I_ne_zero h3
  · have hdiff : diagonal (((1 : ℝ) : ℂ) • cexDiag n) - diagonal (((-1 : ℝ) : ℂ) • cexDiag n) =
        diagonal (((2 : ℝ) : ℂ) • cexDiag n) := by
      rw [diagonal_sub]
      congr 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [exp_diag_cex n _ (Or.inl (by simp)), exp_diag_cex n _ (Or.inr (by simp)), sub_self,
      hsNorm_zero, hdiff, hdiag]
    apply div_pos _ (by norm_num)
    apply Real.sqrt_pos.2
    positivity

end

end QAlgLib.GKWPACK
