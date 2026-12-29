import QAlgLib.HALMOSDIL.Statement
import QAlgLib.FIDELITY.Basic

/-!
# HALMOSDIL: the claims for any finite index type (proof)

YZZ26's route (P. Yuan, S. Zhang, W. Zi, arXiv:2608.17846v2, §IV, p. 5), for a contraction `C`
over any finite index type:
* `posSemidef_one_sub_mul_star`, `posSemidef_one_sub_star_mul`: `I − CC†` and `I − C†C` are
  positive semidefinite, so the two square roots of `hal C` are positive semidefinite square roots
  (item FIDELITY's `sqrt_mul_sqrt`, `sqrt_conjTranspose`);
* `sqrt_diagonal`: the square root of a diagonal matrix with non-negative entries;
* `intertwining_of_decomposition`: Eqs. (45)–(46) for a singular value decomposition `C = LΣR†`:
  `I − C†C = R(I − Σ²)R†` and `I − CC† = L(I − Σ²)L†`, so the square roots are `R(I − Σ²)^{1/2}R†`
  and `L(I − Σ²)^{1/2}L†` (item FIDELITY's `sqrt_isometry_conj`), and `(I − Σ²)^{1/2}` is diagonal,
  so it commutes with `Σ`;
* `intertwining_claim`: Eqs. (45)–(46), with a decomposition from item SVD (`matrixForm_claim`);
* `unitarity_claim`: Eq. (47), "direct block multiplication", with the intertwining identity and
  its adjoint for the off-diagonal blocks;
* `corner_claim`: Eq. (44), from the definition (43).
-/

namespace QAlgLib.HALMOSDIL

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The square roots -/

open scoped MatrixOrder in
/-- For a contraction `C`, `I − CC†` is positive semidefinite: `CC† ≤ ‖C‖² I ≤ I` (Mathlib's
`CStarAlgebra.mul_star_le_algebraMap_norm_sq`). The same proof as `Sanity.lean`'s
`posSemidef_one_sub_mul_conjTranspose`. -/
lemma posSemidef_one_sub_mul_star {C : Matrix ι ι ℂ} (hC : ‖C‖ ≤ 1) :
    (1 - C * Cᴴ).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg]
  refine (CStarAlgebra.mul_star_le_algebraMap_norm_sq C).trans ?_
  rw [Matrix.le_iff, ← map_one (algebraMap ℝ (Matrix ι ι ℂ)), ← map_sub,
    Algebra.algebraMap_eq_smul_one]
  exact PosSemidef.one.smul (by nlinarith [norm_nonneg C])

/-- For a contraction `C`, `I − C†C` is positive semidefinite. -/
lemma posSemidef_one_sub_star_mul {C : Matrix ι ι ℂ} (hC : ‖C‖ ≤ 1) :
    (1 - Cᴴ * C).PosSemidef := by
  have h := posSemidef_one_sub_mul_star (C := Cᴴ) (by rwa [l2_opNorm_conjTranspose])
  rwa [conjTranspose_conjTranspose] at h

/-- The square root of a diagonal matrix with non-negative real entries `r` is the diagonal matrix
of the `√r_j`. -/
lemma sqrt_diagonal {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) :
    cfc Real.sqrt (diagonal fun j => (r j : ℂ)) = diagonal fun j => (Real.sqrt (r j) : ℂ) := by
  refine FIDELITY.sqrt_eq_of_mul_self (posSemidef_diagonal_iff.2 fun j => ?_) ?_
  · exact Complex.zero_le_real.2 (Real.sqrt_nonneg _)
  · rw [diagonal_mul_diagonal]
    congr 1
    funext j
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr j)]

/-- `√I = I`. -/
lemma sqrt_one_matrix : cfc Real.sqrt (1 : Matrix ι ι ℂ) = 1 :=
  FIDELITY.sqrt_eq_of_mul_self PosSemidef.one (Matrix.one_mul 1)

/-! ## The intertwining identity, YZZ26 Eqs. (45)–(46) -/

/-- `R†(RXR†)R = X` for a unitary `R`. -/
lemma conj_cancel {R : Matrix ι ι ℂ} (hR : Rᴴ * R = 1) (X : Matrix ι ι ℂ) :
    Rᴴ * (R * X * Rᴴ) * R = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul, Matrix.mul_assoc, hR,
    Matrix.mul_one]

/-- **YZZ26 Eqs. (45)–(46)** for a singular value decomposition `C = LΣR†` of a contraction
(`L`, `R` unitary, `Σ = diag(σ)` real): `C(I − C†C)^{1/2} = LΣ(I − Σ²)^{1/2}R† =
(I − CC†)^{1/2}C`. The proof does not use `σ ≥ 0`, which a singular value decomposition also has:
`σ_j² ≤ 1` follows from `‖C‖ ≤ 1`, and a real diagonal `Σ` commutes with `(I − Σ²)^{1/2}`. -/
theorem intertwining_of_decomposition {C L R : Matrix ι ι ℂ} {σ : ι → ℝ} (hC : ‖C‖ ≤ 1)
    (hL : L ∈ unitaryGroup ι ℂ) (hR : R ∈ unitaryGroup ι ℂ)
    (hdec : C = L * diagonal (fun j => (σ j : ℂ)) * Rᴴ) :
    C * cfc Real.sqrt (1 - Cᴴ * C) =
        L * diagonal (fun j => (σ j : ℂ)) *
          cfc Real.sqrt (1 - diagonal (fun j => (σ j : ℂ)) ^ 2) * Rᴴ ∧
      L * diagonal (fun j => (σ j : ℂ)) *
          cfc Real.sqrt (1 - diagonal (fun j => (σ j : ℂ)) ^ 2) * Rᴴ =
        cfc Real.sqrt (1 - C * Cᴴ) * C := by
  set D : Matrix ι ι ℂ := diagonal fun j => (σ j : ℂ) with hD
  have hDh : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]
    congr 1
    funext j
    exact Complex.conj_ofReal _
  have hLL : Lᴴ * L = 1 := mem_unitaryGroup_iff'.1 hL
  have hLL' : L * Lᴴ = 1 := mem_unitaryGroup_iff.1 hL
  have hRR : Rᴴ * R = 1 := mem_unitaryGroup_iff'.1 hR
  have hRR' : R * Rᴴ = 1 := mem_unitaryGroup_iff.1 hR
  -- `C†C = RΣ²R†` and `CC† = LΣ²L†`
  have hCC : Cᴴ * C = R * D ^ 2 * Rᴴ := by
    rw [hdec]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDh, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᴴ L, hLL, Matrix.one_mul]
  have hCC' : C * Cᴴ = L * D ^ 2 * Lᴴ := by
    rw [hdec]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDh, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᴴ R, hRR, Matrix.one_mul]
  -- `I − C†C = R(I − Σ²)R†` and `I − CC† = L(I − Σ²)L†`
  have h1r : 1 - Cᴴ * C = R * (1 - D ^ 2) * Rᴴ := by
    rw [hCC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRR']
  have h1l : 1 - C * Cᴴ = L * (1 - D ^ 2) * Lᴴ := by
    rw [hCC', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hLL']
  -- `I − Σ² = R†(I − C†C)R` is positive semidefinite, so `σ_j² ≤ 1`
  have hPD : (1 - D ^ 2).PosSemidef := by
    have h := (posSemidef_one_sub_star_mul hC).conjTranspose_mul_mul_same R
    rwa [h1r, conj_cancel hRR] at h
  have hDsq : 1 - D ^ 2 = diagonal fun j => ((1 - σ j ^ 2 : ℝ) : ℂ) := by
    rw [hD, sq, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
    congr 1
    funext j
    push_cast
    ring
  have hσ1 : ∀ j, 0 ≤ 1 - σ j ^ 2 := by
    intro j
    rw [hDsq] at hPD
    exact Complex.zero_le_real.1 (posSemidef_diagonal_iff.1 hPD j)
  -- `(I − Σ²)^{1/2}` is diagonal, so it commutes with `Σ`
  have hS : cfc Real.sqrt (1 - D ^ 2) = diagonal fun j => (Real.sqrt (1 - σ j ^ 2) : ℂ) := by
    rw [hDsq]
    exact sqrt_diagonal hσ1
  have hcomm : D * cfc Real.sqrt (1 - D ^ 2) = cfc Real.sqrt (1 - D ^ 2) * D := by
    rw [hS, hD, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext j
    ring
  -- the square roots through the unitary conjugations
  have hsr : cfc Real.sqrt (1 - Cᴴ * C) = R * cfc Real.sqrt (1 - D ^ 2) * Rᴴ := by
    rw [h1r]
    exact FIDELITY.sqrt_isometry_conj hRR hPD
  have hsl : cfc Real.sqrt (1 - C * Cᴴ) = L * cfc Real.sqrt (1 - D ^ 2) * Lᴴ := by
    rw [h1l]
    exact FIDELITY.sqrt_isometry_conj hLL hPD
  set S := cfc Real.sqrt (1 - D ^ 2) with hSdef
  refine ⟨?_, ?_⟩
  · rw [hsr, hdec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᴴ R, hRR, Matrix.one_mul]
  · rw [hsl, hdec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᴴ L, hLL, Matrix.one_mul, ← Matrix.mul_assoc S D, ← hcomm,
      Matrix.mul_assoc]

/-- **YZZ26 Eqs. (45)–(46)**: the intertwining identity `C(I − C†C)^{1/2} = (I − CC†)^{1/2}C` for
every contraction (with a singular value decomposition from item SVD's `matrixForm_claim`), and
the printed middle term for every singular value decomposition. -/
theorem intertwining_claim : Intertwining := by
  intro ι _ _ C hC
  refine ⟨?_, fun L R σ hL hR _ hdec => intertwining_of_decomposition hC hL hR hdec⟩
  obtain ⟨U, hU, V, hV, d, -, hdec⟩ := SVD.matrixForm_claim ι C
  have hdec' : C = U * diagonal (fun j => (d j : ℂ)) * (star V)ᴴ := by
    rwa [star_eq_conjTranspose, conjTranspose_conjTranspose]
  obtain ⟨h1, h2⟩ := intertwining_of_decomposition hC hU (Unitary.star_mem hV) hdec'
  exact h1.trans h2

/-! ## Unitarity, YZZ26 Eq. (47), and the corner, Eq. (44) -/

/-- The adjoint of the intertwining identity: `(I − C†C)^{1/2}C† = C†(I − CC†)^{1/2}`. -/
lemma intertwining_adjoint {C : Matrix ι ι ℂ} (hC : ‖C‖ ≤ 1)
    (h : C * cfc Real.sqrt (1 - Cᴴ * C) = cfc Real.sqrt (1 - C * Cᴴ) * C) :
    cfc Real.sqrt (1 - Cᴴ * C) * Cᴴ = Cᴴ * cfc Real.sqrt (1 - C * Cᴴ) := by
  have h' := congrArg conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_mul,
    FIDELITY.sqrt_conjTranspose (posSemidef_one_sub_star_mul hC),
    FIDELITY.sqrt_conjTranspose (posSemidef_one_sub_mul_star hC)] at h'

/-- `Hal(C)† = [[C†, (I − C†C)^{1/2}], [(I − CC†)^{1/2}, −C]]` for a contraction: both square roots
are Hermitian. -/
lemma hal_conjTranspose {C : Matrix ι ι ℂ} (hC : ‖C‖ ≤ 1) :
    (hal C)ᴴ = fromBlocks Cᴴ (cfc Real.sqrt (1 - Cᴴ * C)) (cfc Real.sqrt (1 - C * Cᴴ)) (-C) := by
  rw [hal, fromBlocks_conjTranspose, FIDELITY.sqrt_conjTranspose (posSemidef_one_sub_mul_star hC),
    FIDELITY.sqrt_conjTranspose (posSemidef_one_sub_star_mul hC), conjTranspose_neg,
    conjTranspose_conjTranspose]

/-- **YZZ26 Eq. (47)**, by "direct block multiplication": for a contraction `C`,
`Hal(C) Hal(C)† = Hal(C)† Hal(C) = I_{2b}`. The diagonal blocks are `CC† + (I − CC†) = I` and
`(I − C†C) + C†C = I`; the off-diagonal blocks vanish by the intertwining identity and its
adjoint. -/
theorem unitarity_claim : Unitarity := by
  intro ι _ _ C hC
  have hl := FIDELITY.sqrt_mul_sqrt (posSemidef_one_sub_mul_star hC)
  have hr := FIDELITY.sqrt_mul_sqrt (posSemidef_one_sub_star_mul hC)
  have hint := (intertwining_claim ι C hC).1
  have hint' := intertwining_adjoint hC hint
  rw [hal_conjTranspose hC, hal, fromBlocks_multiply, fromBlocks_multiply, ← fromBlocks_one]
  refine ⟨fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩, fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hl, add_sub_cancel]
  · rw [mul_neg, hint, add_neg_cancel]
  · rw [neg_mul, hint', add_neg_cancel]
  · rw [hr, neg_mul_neg, sub_add_cancel]
  · rw [hr, add_sub_cancel]
  · rw [mul_neg, hint', add_neg_cancel]
  · rw [neg_mul, ← hint, add_neg_cancel]
  · rw [hl, neg_mul_neg, sub_add_cancel]

/-- **YZZ26 Eq. (44)**: `(⟨0| ⊗ I_b) Hal(C) (|0⟩ ⊗ I_b) = C`, the flag-`0` block of (43). -/
theorem corner_claim : Corner := by
  intro ι _ _ C _
  rw [zeroTensorId, hal, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
    conjTranspose_zero, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp

end

end QAlgLib.HALMOSDIL
