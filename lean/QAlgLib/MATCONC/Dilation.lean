import QAlgLib.MATCONC.Signs

/-!
# MATCONC: the self-adjoint dilation

`Tro12` (arXiv:1004.4389v7) §2.6, p. 8: the dilation `𝒮(B) = (0 B; B* 0)` of a rectangular matrix
(2.10) is linear in `B` over the reals, `𝒮(B)² = diag(BB*, B*B)` (2.11), and
`λ_max(𝒮(B)) = ‖𝒮(B)‖ = ‖B‖` (2.12). Used here:

* `‖B‖ ≤ λ_max(𝒮(B))` (`exists_norm_le_eigenvalue`), one half of (2.12) ("it can also be verified"). If
  `λI − 𝒮(B) ≽ 0`, its quadratic form at the vector `(cBx, x)` gives `‖Bx‖² ≤ λ²‖x‖²`.
* `e^{θ‖B‖} ≤ tr e^{θ𝒮(B)}` for `θ ≥ 0` (`exp_norm_le_trExp`), the step
  `e^{λ_max(θY)} = λ_max(e^{θY}) ≤ tr e^{θY}` in the proof of Proposition 3.1 (p. 10).
* `∑_k 𝒮(B_k)² ≼ vI` for `v ≥ σ²`, where `σ² = max{‖∑B_kB_k*‖, ‖∑B_k*B_k‖}` (`psd_sum_dil_sq`;
  proof of Corollary 4.2, p. 16).
-/

namespace QAlgLib.MATCONC

open Matrix QAlgLib.MMW
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ## The dilation (2.10) and (2.11) -/

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- **`Tro12` (2.10)**: the self-adjoint dilation `𝒮(B) = (0 B; B* 0)`. -/
def dil (B : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks 0 B Bᴴ 0

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma isHermitian_dil (B : Matrix m n ℂ) : (dil B).IsHermitian :=
  IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma dil_add (B C : Matrix m n ℂ) : dil (B + C) = dil B + dil C := by
  simp only [dil, fromBlocks_add, conjTranspose_add, add_zero]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma dil_zero : dil (0 : Matrix m n ℂ) = 0 := by
  rw [dil, conjTranspose_zero, fromBlocks_zero]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma dil_real_smul (c : ℝ) (B : Matrix m n ℂ) : dil (c • B) = (c : ℂ) • dil B := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [dil]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma dil_sum {ι : Type*} (s : Finset ι) (B : ι → Matrix m n ℂ) :
    dil (∑ k ∈ s, B k) = ∑ k ∈ s, dil (B k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dil_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, dil_add, ih]

/-- **`Tro12` (2.11)**: `𝒮(B)² = diag(BB*, B*B)`. -/
lemma dil_sq (B : Matrix m n ℂ) : dil B ^ 2 = fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by
  simp [sq, dil, fromBlocks_multiply]

/-! ## `‖B‖ ≤ λ_max(𝒮(B))` (2.12) -/

omit [DecidableEq n] in
lemma star_dotProduct_self (u : n → ℂ) : star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- The quadratic form of `λI − 𝒮(B)` at `(cBx, x)`. -/
lemma quad_dil (B : Matrix m n ℂ) (lam c : ℝ) (x : n → ℂ) :
    star (Sum.elim ((c : ℂ) • (B *ᵥ x)) x) ⬝ᵥ
        (((lam : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - dil B) *ᵥ Sum.elim ((c : ℂ) • (B *ᵥ x)) x) =
      ((lam * (c ^ 2 * ∑ i, ‖(B *ᵥ x) i‖ ^ 2 + ∑ i, ‖x i‖ ^ 2) -
        2 * c * ∑ i, ‖(B *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  have hz : star (Sum.elim ((c : ℂ) • (B *ᵥ x)) x) = Sum.elim ((c : ℂ) • star (B *ᵥ x)) (star x) := by
    funext i
    rcases i with i | i <;> simp
  have hcross : star x ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ x)) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [dotProduct_mulVec, ← star_mulVec]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dil, fromBlocks_mulVec, dotProduct_sub, dotProduct_smul,
    hz, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, smul_zero, zero_add, add_zero,
    mulVec_smul, dotProduct_smul, smul_dotProduct, hcross, star_dotProduct_self, smul_eq_mul]
  push_cast
  ring

/-- If `λI − 𝒮(B) ≽ 0`, then `‖B‖ ≤ λ`. -/
lemma norm_le_of_psd_dil {B : Matrix m n ℂ} {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ((lam : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - dil B).PosSemidef) : ‖B‖ ≤ lam := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hlam fun x => ?_
  have hy : ‖((toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap B) x‖ ^ 2
      = ∑ i, ‖(B *ᵥ x.ofLp) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hx : ‖x‖ ^ 2 = ∑ i, ‖x.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq x
  have hq : ∀ c : ℝ, 0 ≤ lam * (c ^ 2 * ∑ i, ‖(B *ᵥ x.ofLp) i‖ ^ 2 + ∑ i, ‖x.ofLp i‖ ^ 2) -
      2 * c * ∑ i, ‖(B *ᵥ x.ofLp) i‖ ^ 2 := by
    intro c
    have h1 := h.dotProduct_mulVec_nonneg (Sum.elim ((c : ℂ) • (B *ᵥ x.ofLp)) x.ofLp)
    rw [quad_dil] at h1
    exact Complex.zero_le_real.1 h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hy, mul_pow, hx]
  set N := ∑ i, ‖(B *ᵥ x.ofLp) i‖ ^ 2
  set X := ∑ i, ‖x.ofLp i‖ ^ 2
  rcases hlam.eq_or_lt with h0 | hpos
  · have h1 := hq 1
    rw [← h0] at h1 ⊢
    linarith
  · have h1 := mul_nonneg hlam (hq (1 / lam))
    have h2 : lam * (lam * ((1 / lam) ^ 2 * N + X) - 2 * (1 / lam) * N) = lam ^ 2 * X - N := by
      field_simp
      ring
    rw [h2] at h1
    linarith

/-- **`Tro12` (2.12)**, the part that is used: `‖B‖ ≤ λ_max(𝒮(B))`. -/
lemma exists_norm_le_eigenvalue [Nonempty m] (B : Matrix m n ℂ) :
    ∃ i, ‖B‖ ≤ (isHermitian_dil B).eigenvalues i := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (isHermitian_dil B).eigenvalues
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have hpsd : (((isHermitian_dil B).eigenvalues i : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) -
      dil B).PosSemidef := by
    have e : ((isHermitian_dil B).eigenvalues i : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - dil B =
        specFun (isHermitian_dil B) (fun x => (isHermitian_dil B).eigenvalues i - x) := by
      rw [specFun_sub, specFun_id, specFun_const]
    rw [e]
    exact specFun_psd _ _ fun j => sub_nonneg.2 (hi j (Finset.mem_univ j))
  refine norm_le_of_psd_dil ?_ hpsd
  obtain ⟨a⟩ := ‹Nonempty m›
  have h := hpsd.diag_nonneg (i := Sum.inl a)
  simpa [dil] using h

/-- `e^{θ‖B‖} ≤ tr e^{θ𝒮(B)}` for `θ ≥ 0` (`Tro12` (2.12) and the proof of Proposition 3.1). -/
theorem exp_norm_le_trExp [Nonempty m] (B : Matrix m n ℂ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.exp (θ * ‖B‖) ≤ trExp ((θ : ℂ) • dil B) := by
  obtain ⟨i, hi⟩ := exists_norm_le_eigenvalue B
  exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hi hθ)).trans
    (exp_eigenvalue_le_trace_exp (isHermitian_dil B) θ i)

/-! ## The variance parameter -/

/-- `A ≼ vI` for Hermitian `A` with `‖A‖ ≤ v`. -/
lemma psd_smul_one_sub {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : ℝ} (h : ‖A‖ ≤ v) :
    ((v : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
  have e : (v : ℂ) • (1 : Matrix n n ℂ) - A = specFun hA (fun x => v - x) := by
    rw [specFun_sub, specFun_id, specFun_const]
  rw [e]
  refine specFun_psd hA _ fun i => ?_
  have : Nonempty n := ⟨i⟩
  have h1 := spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real i)
  have h2 := Real.le_norm_self (hA.eigenvalues i)
  linarith

omit [DecidableEq m] [DecidableEq n] in
lemma psd_fromBlocks_diag {X : Matrix m m ℂ} {Y : Matrix n n ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : (fromBlocks X 0 0 Y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.fromBlocks hX.1 (by simp) hY.1) fun z => ?_
  have hz : star z = Sum.elim (star (z ∘ Sum.inl)) (star (z ∘ Sum.inr)) := by
    funext i
    rcases i with i | i <;> simp
  rw [fromBlocks_mulVec, hz, sumElim_dotProduct_sumElim, zero_mulVec, zero_mulVec, add_zero, zero_add]
  exact add_nonneg (hX.dotProduct_mulVec_nonneg _) (hY.dotProduct_mulVec_nonneg _)

variable {ι : Type*} [Fintype ι]

/-- **`Tro12`, proof of Corollary 4.2**: `∑_k 𝒮(B_k)² = diag(∑B_kB_k*, ∑B_k*B_k) ≼ vI` for
`v ≥ σ² = max{‖∑B_kB_k*‖, ‖∑B_k*B_k‖}`. -/
lemma psd_sum_dil_sq (B : ι → Matrix m n ℂ) {v : ℝ} (h : varianceParam B ≤ v) :
    ((v : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - ∑ k, dil (B k) ^ 2).PosSemidef := by
  have e : (v : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - ∑ k, dil (B k) ^ 2 =
      fromBlocks ((v : ℂ) • (1 : Matrix m m ℂ) - ∑ k, B k * (B k)ᴴ) 0 0
        ((v : ℂ) • (1 : Matrix n n ℂ) - ∑ k, (B k)ᴴ * B k) := by
    simp only [dil_sq]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.sum_apply, Matrix.one_apply]
  rw [e]
  refine psd_fromBlocks_diag
    (psd_smul_one_sub (isSelfAdjoint_sum _ fun k _ => isHermitian_mul_conjTranspose_self (B k))
      ((le_max_left _ _).trans h))
    (psd_smul_one_sub (isSelfAdjoint_sum _ fun k _ => isHermitian_conjTranspose_mul_self (B k))
      ((le_max_right _ _).trans h))

end

end QAlgLib.MATCONC
