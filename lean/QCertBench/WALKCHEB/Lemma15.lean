import QCertBench.WALKCHEB.Basic

/-!
# WALKCHEB: Lemma 15

CKS Lemma 15 by its proof, (58)–(66). With `T†T = 𝟙` and `T†ST = H` (`Basic`):
* `walk_mul_isoT`: `WT = ST`, (59)–(60);
* `walk_mul_swap_isoT`: `WST = 2STH − T`, the step (63)–(64);
* for a unit eigenvector `|λ⟩`, `v = T|λ⟩` and `u = ST|λ⟩` are unit vectors with `⟨v, u⟩ = λ`
  (`inner_v_u`), so `|λ| ≤ 1` (`abs_le_one`);
* `|⊥_λ⟩ = (u − λv)/√(1 − λ²)` and the block form, (61)–(66); for `|λ| = 1`, `u = λv`.
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (mv mv_apply mv_mul mv_smul inner_mv mv_ext mv_add mv_sub rotBlock
  rotBlock_00 rotBlock_01 rotBlock_10 rotBlock_11)
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## Vectors -/

lemma mv_one {n : Type*} [Fintype n] [DecidableEq n] (x : EuclideanSpace ℂ n) :
    mv (1 : Matrix n n ℂ) x = x := by
  simp [mv]

lemma mv_sub_mat {m n : Type*} [Fintype n] (B C : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    mv (B - C) x = mv B x - mv C x := by
  simp only [mv, sub_mulVec, WithLp.toLp_sub]

lemma mv_smul_mat {m n : Type*} [Fintype n] (c : ℂ) (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    mv (c • B) x = c • mv B x := by
  simp only [mv, smul_mulVec, WithLp.toLp_smul]

/-- `‖Bx‖ = ‖x‖` for `B†B = 𝟙`. -/
lemma norm_mv_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B : Matrix m n ℂ} (hB : Bᴴ * B = 1) (x : EuclideanSpace ℂ n) : ‖mv B x‖ = ‖x‖ := by
  have h : ⟪mv B x, mv B x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_mv, ← mv_mul, hB, mv_one]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖mv B x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- A unit vector `w` with `⟨u, w⟩ = l` real, `|l| ≥ 1`, for a unit `u`, is `l u` (item
`QUBITIZATION`'s `eq_smul_of_inner`, on any complex inner product space). -/
lemma eq_smul_of_inner' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u w : E}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {l : ℝ} (h : ⟪u, w⟫_ℂ = l) (hl : 1 ≤ |l|) :
    w = (l : ℂ) • u := by
  have hl2 : 1 ≤ l ^ 2 := by
    have := sq_abs l
    nlinarith [abs_nonneg l]
  have h2 : ‖w - (l : ℂ) • u‖ ^ 2 = 1 - l ^ 2 := by
    rw [@norm_sub_sq ℂ, hw, norm_smul, hu, inner_smul_right, ← inner_conj_symm, h]
    simp only [Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs, Complex.conj_ofReal,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have h3 : ‖w - (l : ℂ) • u‖ ^ 2 = 0 :=
    le_antisymm (by rw [h2]; linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3))

/-! ## The swap -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma swapOp_mul_self : swapOp ι * swapOp ι = 1 := by
  ext x y
  rw [mul_apply, Finset.sum_eq_single x.swap]
  · simp only [swapOp, of_apply, Prod.swap_swap, ite_true, one_mul, one_apply,
      Prod.swap_injective.eq_iff]
  · intro z _ hz
    have : x ≠ z.swap := fun h => hz (by rw [h, Prod.swap_swap])
    simp only [swapOp, of_apply, this, ite_false, zero_mul]
  · simp

omit [Fintype ι] in
lemma swapOp_conjTranspose : (swapOp ι)ᴴ = swapOp ι := by
  ext x y
  have : (y = x.swap) ↔ (x = y.swap) := by
    constructor <;> rintro rfl <;> simp
  simp only [conjTranspose_apply, swapOp, of_apply, this, apply_ite star, star_one, star_zero]

lemma norm_mv_swap (y : WalkSpace ι) : ‖mv (swapOp ι) y‖ = ‖y‖ :=
  norm_mv_of_isometry (by rw [swapOp_conjTranspose, swapOp_mul_self]) y

/-! ## `W` on `T` and on `ST` -/

variable {d : ℕ} {A : Matrix ι ι ℂ} {ν : ι → Fin d → ι} {r : ι → ι → ℂ}

/-- (59)–(60): `WT = S(2TT† − 𝟙)T = ST`. -/
lemma walk_mul_isoT (hT : (isoT d A ν r)ᴴ * isoT d A ν r = 1) :
    walkOp d A ν r * isoT d A ν r = swapOp ι * isoT d A ν r := by
  rw [walkOp, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hT,
    Matrix.mul_one, Matrix.one_mul, two_smul, add_sub_cancel_right]

/-- (63)–(64): `WST = S(2TT† − 𝟙)ST = 2STH − T`. -/
lemma walk_mul_swap_isoT (hS : (isoT d A ν r)ᴴ * swapOp ι * isoT d A ν r = hamH d A) :
    walkOp d A ν r * (swapOp ι * isoT d A ν r) =
      (2 : ℂ) • (swapOp ι * isoT d A ν r * hamH d A) - isoT d A ν r := by
  have h : isoT d A ν r * (isoT d A ν r)ᴴ * (swapOp ι * isoT d A ν r) =
      isoT d A ν r * hamH d A := by
    rw [← hS]; simp only [Matrix.mul_assoc]
  rw [walkOp, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, h, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_smul, ← Matrix.mul_assoc (swapOp ι) (swapOp ι), swapOp_mul_self, Matrix.one_mul,
    Matrix.mul_assoc]

/-! ## The two vectors -/

/-- `⟨T|λ⟩, ST|λ⟩⟩ = ⟨λ|H|λ⟩ = λ`. -/
lemma inner_v_u (hS : (isoT d A ν r)ᴴ * swapOp ι * isoT d A ν r = hamH d A) {l : ℝ}
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hHx : mv (hamH d A) x = (l : ℂ) • x) :
    ⟪mv (isoT d A ν r) x, mv (swapOp ι) (mv (isoT d A ν r) x)⟫_ℂ = l := by
  rw [inner_mv, ← mv_mul, ← mv_mul, hS, hHx, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hx]
  simp

/-- The eigenvalues of `H` lie in `[−1, 1]`: `|λ| = |⟨T|λ⟩, ST|λ⟩⟩| ≤ 1`. -/
lemma abs_le_one (hT : (isoT d A ν r)ᴴ * isoT d A ν r = 1)
    (hS : (isoT d A ν r)ᴴ * swapOp ι * isoT d A ν r = hamH d A) {l : ℝ}
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hHx : mv (hamH d A) x = (l : ℂ) • x) : |l| ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (mv (isoT d A ν r) x)
    (mv (swapOp ι) (mv (isoT d A ν r) x))
  rw [inner_v_u hS hx hHx, norm_mv_swap, norm_mv_of_isometry hT, hx, Complex.norm_real,
    Real.norm_eq_abs, mul_one] at h
  exact h

/-! ## Lemma 15 -/

/-- **CKS Lemma 15** with (58). -/
theorem lemma15_proof : Lemma15 := by
  intro ι _ _ d A ν r h l x hx hHx
  obtain ⟨hd, -, hmax, ⟨hinj, hcov⟩, hr⟩ := h
  have hT := isometry hd hmax hinj hcov (fun j k => (hr j k).1)
  have hS := swap_eq hinj hcov hr
  set v := mv (isoT d A ν r) x with hv_def
  set u := mv (swapOp ι) v with hu_def
  have hv : ‖v‖ = 1 := by rw [hv_def, norm_mv_of_isometry hT, hx]
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_mv_swap, hv]
  have hvu : ⟪v, u⟫_ℂ = l := inner_v_u hS hx hHx
  have hWv : mv (walkOp d A ν r) v = u := by
    rw [hv_def, ← mv_mul, walk_mul_isoT hT, mv_mul]
  have hWu : mv (walkOp d A ν r) u = (2 * (l : ℂ)) • u - v := by
    rw [hu_def, hv_def, ← mv_mul, ← mv_mul, Matrix.mul_assoc, walk_mul_swap_isoT hS,
      mv_sub_mat, mv_smul_mat, mv_mul (swapOp ι * isoT d A ν r), mv_mul (swapOp ι), hHx, mv_smul,
      mv_smul, smul_smul]
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · set s : ℂ := ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) with hs_def
    have hpos := QUBITIZATION.one_sub_sq_pos hl
    have hs0 : s ≠ 0 := by
      rw [hs_def, Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 hpos).ne'
    have hs2 : s * s = 1 - (l : ℂ) ^ 2 := by
      rw [hs_def, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; ring
    have hp : perpVec d A ν r l x = s⁻¹ • (u - (l : ℂ) • v) := rfl
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    have huv : ⟪u, v⟫_ℂ = l := by rw [← inner_conj_symm, hvu, Complex.conj_ofReal]
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have h58 : u = (l : ℂ) • v + s • perpVec d A ν r l x := by
      rw [hp, smul_smul, mul_inv_cancel₀ hs0, one_smul, add_sub_cancel]
    have hperp : ⟪v, perpVec d A ν r l x⟫_ℂ = 0 := by
      rw [hp, inner_smul_right, inner_sub_right, inner_smul_right, hvu, hvv, mul_one, sub_self,
        mul_zero]
    have hpp : ⟪perpVec d A ν r l x, perpVec d A ν r l x⟫_ℂ = 1 := by
      rw [hp, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, huu, huv, hvu, hvv,
        hs_def, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal, ← hs_def]
      field_simp
      linear_combination -hs2
    refine ⟨hv, ?_, hperp, h58, ?_, ?_, ?_⟩
    · rw [inner_self_eq_norm_sq_to_K] at hpp
      have h' : ‖perpVec d A ν r l x‖ ^ 2 = 1 := by
        rw [← Complex.ofReal_inj]; push_cast; exact hpp
      nlinarith [norm_nonneg (perpVec d A ν r l x)]
    · -- the two spans
      apply le_antisymm
      · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨Submodule.subset_span (Set.mem_insert _ _), ?_⟩
        rw [SetLike.mem_coe, hp, Submodule.mem_span_pair]
        exact ⟨-(s⁻¹ * l), s⁻¹, by rw [smul_sub, smul_smul, neg_smul]; abel⟩
      · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨Submodule.subset_span (Set.mem_insert _ _), ?_⟩
        rw [SetLike.mem_coe, Submodule.mem_span_pair]
        exact ⟨l, s, h58.symm⟩
    · rw [hWv, rotBlock_00, rotBlock_10]; exact h58
    · rw [rotBlock_01, rotBlock_11, hp, mv_smul, mv_sub, mv_smul, hWu, hWv]
      have hsc : -s⁻¹ + s + (l : ℂ) * l * s⁻¹ = 0 := by
        field_simp
        linear_combination hs2
      linear_combination (norm := module) hsc • v
  · have h1 : 1 ≤ |l| := hl.symm ▸ le_refl 1
    rw [hWv]
    exact eq_smul_of_inner' hv hu hvu h1

end

end QCertBench.WALKCHEB
