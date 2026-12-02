import QCertBench.JORDANROT.Eigen

/-!
# JORDANROT: readings of the blocks (lemmas for later items)

Not part of the statement, and not used by its proof. They read the theorem in the forms the later
items and the other sources use (`szegedyspec`, `qsvt`, `walkcheb`, `effgap`, `qubitization`).
* `reflProd_of_eigen`: when `P x = a x` and `Q x = b x`, `R_P R_Q x = (2a − 1)(2b − 1) x`. So on a
  one-dimensional block the sign is `+1` when `P` and `Q` agree and `−1` when they differ
  (Szegedy's `A ∩ B` and idle subspace, `+1`; his `λ = 0` table, `−1`; GSLW Eqs. (25), (27)).
* `isJordanDecomposition_symm`: a Jordan decomposition for `P, Q` is one for `Q, P`, so the theorem
  also covers the order `R_Q R_P`.
* `rotation_other_order`: LL's form. `R_Q R_P` in the basis `v, u` with `P`'s line first has LL's
  matrix (7.18), `[[λ, −√(1−λ²)], [√(1−λ²), λ]]`, with `λ = cos 2θ`; and `refl_inner_line`:
  `λ = ⟨v|R_Q|v⟩ = cos 2θ`, LL's `λ_i = ⟨0,v_i|U_A|0,v_i⟩` (7.9).
* `eigenvector_block`: the eigenvectors `e₀ ∓ i e₁` for `e^{±2iθ}` lie in the block.
* `szegedy_row`: Szegedy's table (Theorem 1, the two rows with `1 > λ > 0`), with `ã = v`, `b̃ = w`,
  `λ = cos θ`, `√(1 − λ²) = sin θ` and his `μ = ref_B ref_A = R_Q R_P`.
-/

namespace QCertBench.JORDANROT

open scoped InnerProductSpace
open QCertBench.JORDAN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a common eigenvector of `P` and `Q`, `R_P R_Q` is multiplication by `(2a − 1)(2b − 1)`. -/
theorem reflProd_of_eigen {P Q : E →L[ℂ] E} {x : E} {a b : ℂ} (hP : P x = a • x)
    (hQ : Q x = b • x) : reflProd P Q x = ((2 * a - 1) * (2 * b - 1)) • x := by
  have hrq : refl Q x = (2 * b - 1) • x := by
    rw [refl_apply, hQ]
    module
  rw [reflProd_apply, hrq, map_smul, refl_apply, hP]
  module

/-- A Jordan decomposition for `P, Q` is one for `Q, P`. -/
theorem isJordanDecomposition_symm {P Q : E →L[ℂ] E} {n : ℕ} {V : Fin n → Submodule ℂ E}
    (h : IsJordanDecomposition P Q V) : IsJordanDecomposition Q P V := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  obtain ⟨hPV, hQV, hdim⟩ := h.2.2 i
  refine ⟨hQV, hPV, ?_⟩
  rcases hdim with h1 | ⟨h2, θ, hθ, hang⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, θ, hθ, isAngleBlock_symm hang⟩

section Lines

variable {P Q : E →L[ℂ] E} {V : Submodule ℂ E} {θ : ℝ} {v w : E}

/-- `⟨v|R_Q|v⟩ = cos 2θ`: LL's `λ_i` (Eq. (7.9)) is `cos 2θ`, so LL's angle `arccos λ_i`
(Eq. (7.4)) is twice the angle between the two lines. -/
theorem refl_inner_line (hv : v ∈ V) (hw : w ∈ V) (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℂ = (Real.cos θ : ℂ))
    (hact : ∀ x ∈ V, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w) :
    ⟪v, refl Q v⟫_ℂ = (Real.cos (2 * θ) : ℂ) := by
  obtain ⟨-, -, -, hQv⟩ := angle_apply hv hw hv1 hw1 hvw hact
  rw [refl_apply, hQv, inner_sub_right, inner_smul_right, inner_smul_right, hvw,
    inner_self_of_norm_one hv1, Real.cos_two_mul]
  push_cast
  ring

/-- **Szegedy's table** (Theorem 1, rows with `1 > λ > 0`; §12, Eqs. (36)–(41)). With `z² = −1`,
`z = ±i`, the vector `v + (−cos θ + z sin θ) w` is an eigenvector of `R_Q R_P` with eigenvalue
`2 cos² θ − 1 − 2 z cos θ sin θ`. -/
theorem szegedy_row (hv : v ∈ V) (hw : w ∈ V) (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℂ = (Real.cos θ : ℂ))
    (hact : ∀ x ∈ V, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w) {z : ℂ} (hz : z * z = -1) :
    reflProd Q P (v + (-(Real.cos θ : ℂ) + z * (Real.sin θ : ℂ)) • w) =
      (2 * (Real.cos θ : ℂ) ^ 2 - 1 - 2 * z * (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) •
        (v + (-(Real.cos θ : ℂ) + z * (Real.sin θ : ℂ)) • w) := by
  obtain ⟨hPv, hQw, hPw, hQv⟩ := angle_apply hv hw hv1 hw1 hvw hact
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (Real.cos θ : ℂ) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (Real.sin θ : ℂ) := ⟨_, rfl⟩
  rw [← hc, ← hs] at hcs ⊢
  rw [← hc] at hPw hQv
  have hRPv : refl P v = v := by rw [refl_apply, hPv, two_smul, add_sub_cancel_right]
  have hRPw : refl P w = (2 * c) • v - w := by rw [refl_apply, hPw, smul_smul]
  have hRQv : refl Q v = (2 * c) • w - v := by rw [refl_apply, hQv, smul_smul]
  have hRQw : refl Q w = w := by rw [refl_apply, hQw, two_smul, add_sub_cancel_right]
  have hcoef : 2 * c + (-c + z * s) * (4 * c ^ 2 - 1) =
      (2 * c ^ 2 - 1 - 2 * z * c * s) * (-c + z * s) := by
    linear_combination (-2 * c) * hcs + (2 * c * s ^ 2) * hz
  have hcoef' : -1 - 2 * c * (-c + z * s) = 2 * c ^ 2 - 1 - 2 * z * c * s := by ring
  have hT : reflProd Q P (v + (-c + z * s) • w) =
      (-1 - 2 * c * (-c + z * s)) • v + (2 * c + (-c + z * s) * (4 * c ^ 2 - 1)) • w := by
    rw [reflProd_apply, map_add, map_smul, hRPv, hRPw, map_add, map_smul, map_sub, map_smul, hRQv,
      hRQw]
    module
  rw [hT, hcoef, hcoef']
  module

variable [FiniteDimensional ℂ E]

/-- **LL's form.** In the basis `v, u` of a two-dimensional block, with `P`'s line first, `R_Q R_P`
has the matrix `[[cos 2θ, −sin 2θ], [sin 2θ, cos 2θ]]`, which is LL Eq. (7.18) at `λ = cos 2θ`. -/
theorem rotation_other_order (hP : IsStarProjection P) (hV : Module.finrank ℂ V = 2)
    (hPV : Invariant P V) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hv : v ∈ V) (hw : w ∈ V)
    (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℂ = (Real.cos θ : ℂ))
    (hact : ∀ x ∈ V, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w) :
    ∃ u : E, u ∈ V ∧ ‖u‖ = 1 ∧ ⟪v, u⟫_ℂ = 0 ∧ P u = 0 ∧ Submodule.span ℂ {v, u} = V ∧
      w = (Real.cos θ : ℂ) • v + (Real.sin θ : ℂ) • u ∧
      reflProd Q P v = (Real.cos (2 * θ) : ℂ) • v + (Real.sin (2 * θ) : ℂ) • u ∧
      reflProd Q P u = (-(Real.sin (2 * θ) : ℂ)) • v + (Real.cos (2 * θ) : ℂ) • u := by
  have hwv : ⟪w, v⟫_ℂ = (Real.cos θ : ℂ) := by
    rw [← inner_conj_symm, hvw, Complex.conj_ofReal]
  exact rotation_of_pair hP hV hPV hθ hw hv hw1 hv1 hwv
    (fun x hx => ⟨(hact x hx).2, (hact x hx).1⟩)

/-- The eigenvectors for `e^{±2iθ}` lie in the two-dimensional block. -/
theorem eigenvector_block (hQ : IsStarProjection Q) (hV : Module.finrank ℂ V = 2)
    (hQV : Invariant Q V) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hang : IsAngleBlock P Q V θ) :
    ∃ xp ∈ V, ∃ xm ∈ V, xp ≠ 0 ∧ xm ≠ 0 ∧
      reflProd P Q xp = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) • xp ∧
      reflProd P Q xm = Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I)) • xm := by
  obtain ⟨e₀, e₁, he₀, -, he, hspan, -, h0, h1⟩ := isRotationBlock hQ hV hQV hθ hang
  have h₀V : e₀ ∈ V := hspan ▸ Submodule.subset_span (Set.mem_insert _ _)
  have h₁V : e₁ ∈ V := hspan ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  refine ⟨e₀ - Complex.I • e₁, V.sub_mem h₀V (V.smul_mem _ h₁V),
    e₀ + Complex.I • e₁, V.add_mem h₀V (V.smul_mem _ h₁V), ?_,
    add_smul_ne_zero he₀ he Complex.I, ?_, ?_⟩
  · have := add_smul_ne_zero he₀ he (-Complex.I)
    rwa [neg_smul, ← sub_eq_add_neg] at this
  · rw [exp_two_mul]
    exact rotation_eigenvector h0 h1
  · rw [exp_neg_two_mul]
    exact rotation_eigenvector' h0 h1

end Lines

end QCertBench.JORDANROT
