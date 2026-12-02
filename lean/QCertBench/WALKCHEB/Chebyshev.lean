import QCertBench.WALKCHEB.Lemma15
import QCertBench.WALKCHEB.Lemma16

/-!
# WALKCHEB: Eqs. (71) and (72)

CKS p. 18. "From Lemma 15 and Lemma 16" (71): on the pair `T|λ⟩, |⊥_λ⟩`, `W` acts by the matrix of
Lemma 15, so `Wⁿ` acts by its `n`-th power (`pow_pair`), which Lemma 16 computes. For `|λ| = 1`,
`WT|λ⟩ = λT|λ⟩`, `𝒯_n(±1) = (±1)ⁿ` (Mathlib's `T_eval_one`, `T_eval_neg_one`) and `|⊥_λ⟩ = 0`.
(72): "Since the eigenvectors `|λ⟩` of `H` span all of `ℂ^N`" (Mathlib's
`Matrix.IsHermitian.eigenvectorBasis`, `mat_eq_of_eigen`), `T†WⁿT` and `𝒯_n(H)` agree on an
eigenbasis, because `T†|⊥_λ⟩ = 0`; `|⊥_ψ⟩ = WⁿT|ψ⟩ − T𝒯_n(H)|ψ⟩` is then orthogonal to every `T|j⟩`.
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (mv mv_apply mv_mul mv_smul inner_mv mv_ext mv_add mv_sub rotBlock)
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## Powers of a `2 × 2` block -/

/-- If `W` maps `v, p` to the columns of a `2 × 2` matrix `M`, then `Wⁿ` maps them to the columns of
`Mⁿ`. -/
lemma pow_pair {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Matrix κ κ ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (v p : EuclideanSpace ℂ κ)
    (hv : mv W v = M 0 0 • v + M 1 0 • p) (hp : mv W p = M 0 1 • v + M 1 1 • p) (n : ℕ) :
    mv (W ^ n) v = (M ^ n) 0 0 • v + (M ^ n) 1 0 • p ∧
      mv (W ^ n) p = (M ^ n) 0 1 • v + (M ^ n) 1 1 • p := by
  induction n with
  | zero => simp [mv_one]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [pow_succ, pow_succ, mv_mul, mv_mul, hv, hp, mv_add, mv_add, mv_smul, mv_smul, mv_smul,
      mv_smul, ih1, ih2]
    simp only [mul_apply, Fin.sum_univ_two]
    constructor <;> module

/-! ## Polynomials of `H` on eigenvectors -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mv_add_mat {m n : Type*} [Fintype n] (B C : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    mv (B + C) x = mv B x + mv C x := by
  simp only [mv, add_mulVec, WithLp.toLp_add]

/-- `p(H)|λ⟩ = p(λ)|λ⟩` (item `QUBITIZATION`'s `act_aeval_eigen`, for `mv`). -/
lemma mv_aeval_eigen {H : Matrix ι ι ℂ} {x : EuclideanSpace ℂ ι} {l : ℂ} (hHx : mv H x = l • x)
    (p : Polynomial ℂ) : mv (Polynomial.aeval H p) x = p.eval l • x := by
  have hpow : ∀ n : ℕ, mv (H ^ n) x = l ^ n • x := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, mv_one]
    | succ n ih => rw [pow_succ, mv_mul, hHx, mv_smul, ih, smul_smul, pow_succ, mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mv_add_mat, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mv_smul_mat, hpow, smul_smul]

/-- `mv B` is linear, so it commutes with finite sums. -/
lemma mv_sum {m n κ : Type*} [Fintype n] (B : Matrix m n ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ n) : mv B (∑ i ∈ s, f i) = ∑ i ∈ s, mv B (f i) := by
  let L : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m :=
    { toFun := mv B, map_add' := mv_add B, map_smul' := mv_smul B }
  exact map_sum L f s

/-- **The eigenvectors of a Hermitian `H` span `ℂ^N`** (block `spectral`): two matrices that agree
on every unit eigenvector of `H` are equal. Mathlib's `Matrix.IsHermitian.eigenvectorBasis` is an
orthonormal basis of eigenvectors. -/
lemma mat_eq_of_eigen {H M N : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (h : ∀ (l : ℝ) (x : EuclideanSpace ℂ ι), ‖x‖ = 1 → mv H x = (l : ℂ) • x → mv M x = mv N x) :
    M = N := by
  have hb : ∀ j, mv M (hH.eigenvectorBasis j) = mv N (hH.eigenvectorBasis j) := by
    intro j
    refine h (hH.eigenvalues j) _ (hH.eigenvectorBasis.orthonormal.1 j) ?_
    simp only [mv]
    rw [hH.mulVec_eigenvectorBasis j]
    ext x
    simp [RCLike.real_smul_eq_coe_mul]
  refine mv_ext fun y => ?_
  rw [← hH.eigenvectorBasis.sum_repr y, mv_sum, mv_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mv_smul, mv_smul, hb j]

/-! ## Eq. (71) -/

variable {d : ℕ} {A : Matrix ι ι ℂ} {ν : ι → Fin d → ι} {r : ι → ι → ℂ}

/-- `T†|⊥_λ⟩ = (T†ST|λ⟩ − λT†T|λ⟩)/√(1 − λ²) = (H|λ⟩ − λ|λ⟩)/√(1 − λ²) = 0`. -/
lemma mv_conjTranspose_perp (hT : (isoT d A ν r)ᴴ * isoT d A ν r = 1)
    (hS : (isoT d A ν r)ᴴ * swapOp ι * isoT d A ν r = hamH d A) {l : ℝ}
    {x : EuclideanSpace ℂ ι} (hHx : mv (hamH d A) x = (l : ℂ) • x) :
    mv (isoT d A ν r)ᴴ (perpVec d A ν r l x) = 0 := by
  rw [perpVec, mv_smul, mv_sub, mv_smul, ← mv_mul, ← mv_mul, ← mv_mul, hT, hS,
    hHx, mv_one, sub_self, smul_zero]

/-- `𝒯_n(±1) = (±1)ⁿ`. -/
lemma T_eval_of_abs_eq_one {l : ℝ} (hl : |l| = 1) (n : ℕ) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (l : ℂ) = (l : ℂ) ^ n := by
  rcases (abs_eq zero_le_one).1 hl with h | h
  · rw [h]; simp
  · rw [h, Complex.ofReal_neg, Complex.ofReal_one, Polynomial.Chebyshev.T_eval_neg_one,
      Int.cast_negOnePow_natCast]

/-- **CKS Eq. (71) and the sentence after it.** -/
theorem eq71_proof : Eq71 := by
  intro ι _ _ d A ν r h l x hx hHx n hn
  have h15 := lemma15_proof ι d A ν r h l x hx hHx
  obtain ⟨hd, -, hmax, ⟨hinj, hcov⟩, hr⟩ := h
  have hT := isometry hd hmax hinj hcov (fun j k => (hr j k).1)
  have hS := swap_eq hinj hcov hr
  have hle := abs_le_one hT hS hx hHx
  have hle' := abs_le.1 hle
  by_cases hl : |l| < 1
  · obtain ⟨-, -, -, -, -, hWv, hWp⟩ := h15.1 hl
    have hpow := (pow_pair _ _ _ _ hWv hWp n).1
    rw [lemma16_proof l hle'.1 hle'.2 n hn] at hpow
    refine ⟨hpow, fun h1 => absurd h1 (ne_of_lt hl)⟩
  · have hl1 : |l| = 1 := le_antisymm hle (not_lt.1 hl)
    have hWv := h15.2 hl1
    have hs0 : Real.sqrt (1 - l ^ 2) = 0 := by
      rw [← sq_abs, hl1]; simp
    have hperp : perpVec d A ν r l x = 0 := by
      rw [perpVec, hs0, Complex.ofReal_zero, _root_.inv_zero, zero_smul]
    have hWn : ∀ k : ℕ, mv (walkOp d A ν r ^ k) (mv (isoT d A ν r) x) =
        (l : ℂ) ^ k • mv (isoT d A ν r) x := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, one_smul, mv_one]
      | succ k ih => rw [pow_succ', mv_mul, ih, mv_smul, hWv, smul_smul, pow_succ]
    have hT1 := T_eval_of_abs_eq_one hl1 n
    refine ⟨?_, fun _ => ⟨hperp, hT1, hWn n⟩⟩
    rw [hWn n, hperp, smul_zero, add_zero, powBlock]
    simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one]
    rw [hT1]

/-! ## The block form and Eq. (72) -/

omit [Fintype ι] [DecidableEq ι] in
lemma hamH_isHermitian (hA : A.IsHermitian) : (hamH d A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [hamH, conjTranspose_smul, hA.eq]
  congr 1
  simp

/-- **The block's `T†WⁿT = 𝒯_n(H)`**, from (71) on an eigenbasis of `H`. -/
theorem blockForm_proof : BlockForm := by
  intro ι _ _ d A ν r h n hn
  have h71 := eq71_proof ι d A ν r h
  obtain ⟨hd, hA, hmax, ⟨hinj, hcov⟩, hr⟩ := h
  have hT := isometry hd hmax hinj hcov (fun j k => (hr j k).1)
  have hS := swap_eq hinj hcov hr
  refine mat_eq_of_eigen (hamH_isHermitian (d := d) hA) fun l x hx hHx => ?_
  rw [mv_aeval_eigen hHx, mv_mul, mv_mul, (h71 l x hx hHx n hn).1, mv_add, mv_smul, mv_smul,
    mv_conjTranspose_perp hT hS hHx, smul_zero, add_zero, ← mv_mul, hT, mv_one]
  rfl

/-- **CKS Eq. (72)**: `|⊥_ψ⟩ = WⁿT|ψ⟩ − T𝒯_n(H)|ψ⟩` has `T†|⊥_ψ⟩ = 0`. -/
theorem eq72_proof : Eq72 := by
  intro ι _ _ d A ν r h n hn ψ
  have hB := blockForm_proof ι d A ν r h n hn
  obtain ⟨hd, -, hmax, ⟨hinj, hcov⟩, hr⟩ := h
  have hT := isometry hd hmax hinj hcov (fun j k => (hr j k).1)
  refine ⟨mv (walkOp d A ν r ^ n) (mv (isoT d A ν r) ψ) -
      mv (isoT d A ν r) (mv (Polynomial.aeval (hamH d A) (Polynomial.Chebyshev.T ℂ (n : ℤ))) ψ),
    by abel, fun j => ?_⟩
  rw [inner_mv, mv_sub, ← mv_mul, ← mv_mul, ← mv_mul, hB, hT, mv_one,
    sub_self, inner_zero_right]

end

end QCertBench.WALKCHEB
