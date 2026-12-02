import QCertBench.EFFGAP.Main
import QCertBench.JORDANROT.Sanity

/-!
# EFFGAP: sanity checks for the statement

Everything here is proved; nothing here is part of the statement. Checks 1–8 compute `P_Θ` directly and
do not use the main theorem; they were written before it, and checks 9–12 were added with the proof.

1. **`Θ < 0` is excluded for a reason.** Then `P_Θ = 0`, so the bound fails for every `w ≠ 0`
   (`not_bound_of_neg`). `Mon18` prints no range for `χ`.
2. **Repeated eigenvalues.** For `Π_A = Π_B = 0`, `R_B R_A = I`, the eigenvalue `1` has the whole
   space as its eigenspace, and `P_Θ = I` for each `Θ ≥ 0` (`smallPhaseProj_zero_zero`).
3. **The eigenvalue `−1`, and `Π_A = 0`.** For `Π_A = 0`, `Π_B = I`, `R_B R_A = −I`. Then `P_Θ = 0` for
   `Θ < π` (`smallPhaseProj_zero_one_of_lt`), and `P_π = I`, so that `‖P_π Π_B w‖ = ‖w‖`
   (`norm_smallPhaseProj_zero_one_pi`). So the conclusion can concern a nonzero vector.
4. **`Π_A = I`.** The hypothesis `Π_A w = 0` forces `w = 0` (`eq_zero_of_one`).
5. **The order of the reflections does not change `P_Θ`** (`smallPhaseSpace_swap`), because
   `R_A R_B` is the inverse of `R_B R_A` and the arc `|θ| ≤ Θ` is symmetric.
6. **`Mon18`'s `P_χ` is `P_{2χ}`** (`mon18Space_eq`).
7. **The constant is right, and the conclusion is not trivial for small `Θ`.** On `ℂ²`, with `Π_A` the
   projector onto `e₀` and `Π_B` onto `cos φ e₀ + sin φ e₁`, `φ ∈ (0, π/2)`, the vector `w = e₁` has
   `Π_A w = 0`, and `‖P_{2φ} Π_B w‖ = sin φ ‖w‖` (`example_tight`). So at `Θ = 2φ` the lemma's
   `(Θ/2)‖w‖ = φ‖w‖` is compared with `sin φ‖w‖`. As `φ → 0` the ratio tends to `1`, so no constant
   smaller than `1/2` can replace the printed one.
8. **`LMRSS11`'s form is not vacuous.** For `Π_A = 0`, `Π_B = I`, any orthonormal basis with all
   phases `π` is a complete orthonormal set of eigenvectors (`example_phaseEigenbasis`).
   Such a set exists for all projectors (`exists_phaseEigenbasis'`), so the hypothesis of clause 2 can
   always hold.
9. **`Θ ≥ π`.** Then `P_Θ = I` (`smallPhaseProj_of_pi_le`), and the bound holds trivially, as
   `‖Π_B w‖ ≤ ‖w‖ ≤ (Θ/2)‖w‖`.
10. **`Θ = 0`.** The lemma says `P_0 Π_B w = 0` (`theta_zero`).
11. **Issue EFFGAP-2: `LMRSS11`'s display is false for `Θ > π`.** For `Π = 1`, `Λ = 0`, `Θ = 2π`, `w ≠ 0`,
    `|v⟩ = P_Θ Π|w⟩ = |w⟩`, `‖|v⟩ − |v″⟩‖² = 4‖|v⟩‖²`, but `2(1 − cos Θ)‖|v⟩‖² = 0` (`display_false`).
12. **Issue EFFGAP-4: `Mon18`'s form for `χ < 0`** fails for every `ψ ≠ 0` (`not_mon18_bound_of_neg`).
-/

namespace QCertBench.EFFGAP

open scoped InnerProductSpace
open QCertBench.JORDANROT QCertBench.JORDAN

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `|θ| ≤ Θ` has no solution for `Θ < 0`, so the span is `0`. -/
theorem smallPhaseSpace_of_neg (U : E →L[ℂ] E) {Θ : ℝ} (hΘ : Θ < 0) : smallPhaseSpace U Θ = ⊥ := by
  rw [smallPhaseSpace, Submodule.span_eq_bot]
  rintro v ⟨θ, hθ, -⟩
  exact absurd (lt_of_le_of_lt (abs_nonneg θ) (lt_of_le_of_lt hθ hΘ)) (lt_irrefl 0)

/-- `Π_A = I` leaves only `w = 0`. -/
theorem eq_zero_of_one {w : E} (h : (1 : E →L[ℂ] E) w = 0) : w = 0 := h

/-- The eigenvectors of the identity with eigenvalue `e^{i0}` are all vectors. -/
theorem smallPhaseSpace_one {Θ : ℝ} (hΘ : 0 ≤ Θ) : smallPhaseSpace (1 : E →L[ℂ] E) Θ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine Submodule.subset_span ⟨0, by simpa using hΘ, ?_⟩
  simp

/-- For `U = −I` and `Θ < π`, the only eigenvector with eigenvalue `e^{iθ}`, `|θ| ≤ Θ`, is `0`. -/
theorem smallPhaseSpace_neg_one_of_lt {Θ : ℝ} (hΘ : Θ < Real.pi) :
    smallPhaseSpace (-1 : E →L[ℂ] E) Θ = ⊥ := by
  rw [smallPhaseSpace, Submodule.span_eq_bot]
  rintro v ⟨θ, hθ, hv⟩
  by_contra hne
  have hlt : |θ| < Real.pi := lt_of_le_of_lt hθ hΘ
  have hμ : Complex.exp ((θ : ℂ) * Complex.I) = -1 := by
    have h : (Complex.exp ((θ : ℂ) * Complex.I) + 1) • v = 0 := by
      rw [add_smul, one_smul, ← hv]
      simp
    rcases smul_eq_zero.mp h with h | h
    · exact eq_neg_of_add_eq_zero_left h
    · exact absurd h hne
  have hc : Real.cos θ = -1 := by
    have := congrArg Complex.re hμ
    rw [Complex.exp_ofReal_mul_I_re] at this
    simpa using this
  have hc' : Real.cos |θ| = -1 := by rw [Real.cos_abs]; exact hc
  have hmem : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ, hlt.le⟩
  have hinj := Real.injOn_cos hmem ⟨Real.pi_pos.le, le_refl _⟩ (hc'.trans Real.cos_pi.symm)
  exact absurd hinj hlt.ne

/-- For `U = −I`, every vector is an eigenvector with eigenvalue `e^{iπ}`. -/
theorem smallPhaseSpace_neg_one_pi : smallPhaseSpace (-1 : E →L[ℂ] E) Real.pi = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine Submodule.subset_span ⟨Real.pi, by rw [abs_of_pos Real.pi_pos], ?_⟩
  rw [Complex.exp_pi_mul_I]
  simp

/-- **The order of the reflections does not change `P_Θ`.** -/
theorem smallPhaseSpace_swap {U V : E →L[ℂ] E} (hUV : U * V = 1) (hVU : V * U = 1) (Θ : ℝ) :
    smallPhaseSpace U Θ = smallPhaseSpace V Θ := by
  have key : ∀ {U V : E →L[ℂ] E}, U * V = 1 → smallPhaseSpace V Θ ≤ smallPhaseSpace U Θ := by
    intro U V hUV
    rw [smallPhaseSpace, Submodule.span_le]
    rintro v ⟨θ, hθ, hv⟩
    refine Submodule.subset_span ⟨-θ, by rwa [abs_neg], ?_⟩
    have h1 : U (V v) = v := by
      have := congrArg (fun T : E →L[ℂ] E => T v) hUV
      simpa using this
    rw [hv, map_smul] at h1
    have h2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
      simp
    calc U v = (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((θ : ℂ) * Complex.I)) • U v := by rw [h2, one_smul]
      _ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • v := by rw [mul_smul, h1]
  exact le_antisymm (key hVU) (key hUV)

variable [FiniteDimensional ℂ E]

/-- `R_A R_B` and `R_B R_A` are inverse to each other. -/
theorem reflProd_mul_swap {A B : E →L[ℂ] E} (hA : IsStarProjection A) (hB : IsStarProjection B) :
    reflProd A B * reflProd B A = 1 := by
  rw [reflProd, reflProd, mul_assoc, ← mul_assoc (refl B), refl_mul_self hB, one_mul,
    refl_mul_self hA]

/-- **For `Θ < 0` the bound fails for every `w ≠ 0`.** -/
theorem not_bound_of_neg (U B : E →L[ℂ] E) {Θ : ℝ} (hΘ : Θ < 0) {w : E} (hw : w ≠ 0) :
    ¬ ‖smallPhaseProj U Θ (B w)‖ ≤ Θ / 2 * ‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hneg : Θ / 2 * ‖w‖ < 0 := mul_neg_of_neg_of_pos (by linarith) hn
  intro h
  linarith [norm_nonneg (smallPhaseProj U Θ (B w))]

/-- `Π_A = Π_B = 0`: `P_Θ = I`, a repeated eigenvalue. -/
theorem smallPhaseProj_zero_zero {Θ : ℝ} (hΘ : 0 ≤ Θ) (x : E) :
    smallPhaseProj (reflProd (0 : E →L[ℂ] E) 0) Θ x = x := by
  rw [reflProd_zero_zero, smallPhaseProj]
  have h : x ∈ smallPhaseSpace (1 : E →L[ℂ] E) Θ := by
    rw [smallPhaseSpace_one hΘ]; trivial
  exact Submodule.starProjection_eq_self_iff.mpr h

/-- `Π_A = 0`, `Π_B = I`, `Θ < π`: `P_Θ = 0`. -/
theorem smallPhaseProj_zero_one_of_lt {Θ : ℝ} (hΘ : Θ < Real.pi) (x : E) :
    smallPhaseProj (reflProd (1 : E →L[ℂ] E) 0) Θ x = 0 := by
  rw [reflProd_one_zero, smallPhaseProj]
  have key : ∀ y, y ∈ smallPhaseSpace (-1 : E →L[ℂ] E) Θ → y = 0 := fun y hy => by
    rw [smallPhaseSpace_neg_one_of_lt hΘ] at hy
    exact (Submodule.mem_bot ℂ).mp hy
  exact key _ (Submodule.starProjection_apply_mem _ x)

/-- `Π_A = 0`, `Π_B = I`, `Θ = π`: `P_π Π_B w = w`, so the conclusion concerns a nonzero vector. -/
theorem norm_smallPhaseProj_zero_one_pi (w : E) :
    ‖smallPhaseProj (reflProd (1 : E →L[ℂ] E) 0) Real.pi ((1 : E →L[ℂ] E) w)‖ = ‖w‖ := by
  have h : w ∈ smallPhaseSpace (-1 : E →L[ℂ] E) Real.pi := by
    rw [smallPhaseSpace_neg_one_pi]; trivial
  rw [reflProd_one_zero, smallPhaseProj]
  exact congrArg norm (Submodule.starProjection_eq_self_iff.mpr h)

omit [FiniteDimensional ℂ E] in
/-- **`LMRSS11`'s hypotheses can hold**: for `Π_A = 0`, `Π_B = I`, any orthonormal basis with all
phases `π`. -/
theorem example_phaseEigenbasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) :
    IsPhaseEigenbasis (reflProd (1 : E →L[ℂ] E) 0) b (fun _ => Real.pi) := by
  intro i
  refine ⟨⟨by linarith [Real.pi_pos], le_refl _⟩, ?_⟩
  rw [reflProd_one_zero, Complex.exp_pi_mul_I]
  simp

/-- **The order of the reflections does not change `P_Θ`**, for two reflections. -/
theorem smallPhaseSpace_reflProd_swap {A B : E →L[ℂ] E} (hA : IsStarProjection A)
    (hB : IsStarProjection B) (Θ : ℝ) :
    smallPhaseSpace (reflProd A B) Θ = smallPhaseSpace (reflProd B A) Θ :=
  smallPhaseSpace_swap (reflProd_mul_swap hA hB) (reflProd_mul_swap hB hA) Θ

/-- `Mon18`'s form fails for `χ < 0`, for every `ψ ≠ 0`. -/
theorem not_mon18_bound_of_neg (U B : E →L[ℂ] E) {χ : ℝ} (hχ : χ < 0) {w : E} (hw : w ≠ 0) :
    ¬ ‖mon18Proj U χ (B w)‖ ≤ χ * ‖w‖ := by
  have hneg : χ * ‖w‖ < 0 := mul_neg_of_neg_of_pos hχ (norm_pos_iff.mpr hw)
  intro h
  linarith [norm_nonneg (mon18Proj U χ (B w))]

/-- A complete orthonormal set of eigenvectors with phases in `(−π, π]` exists for all projectors. -/
theorem exists_phaseEigenbasis' {A B : E →L[ℂ] E} (hA : IsStarProjection A)
    (hB : IsStarProjection B) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (θ : Fin (Module.finrank ℂ E) → ℝ), IsPhaseEigenbasis (reflProd B A) b θ :=
  exists_phaseEigenbasis _ (reflProd_inner hA hB)

/-- For `Θ ≥ π`, `P_Θ = I`. -/
theorem smallPhaseProj_of_pi_le {A B : E →L[ℂ] E} (hA : IsStarProjection A)
    (hB : IsStarProjection B) {Θ : ℝ} (hΘ : Real.pi ≤ Θ) (x : E) :
    smallPhaseProj (reflProd B A) Θ x = x := by
  obtain ⟨b, θ, hb⟩ := exists_phaseEigenbasis' hA hB
  rw [smallPhaseProj_eq_lmrProj (reflProd_inner hA hB) hb, lmrProj,
    Finset.filter_true_of_mem fun i _ => (abs_le.mpr ⟨(hb i).1.1.le, (hb i).1.2⟩).trans hΘ]
  exact b.sum_repr' x

/-- `Θ = 0`: `P_0 Π_B w = 0`. -/
theorem theta_zero {A B : E →L[ℂ] E} (hA : IsStarProjection A) (hB : IsStarProjection B) {w : E}
    (hw : A w = 0) : smallPhaseProj (reflProd B A) 0 (B w) = 0 := by
  have h := smallPhase_bound hA hB (le_refl (0 : ℝ)) hw
  simpa using h

/-- **Issue EFFGAP-2.** `LMRSS11`'s display `‖|v⟩ − |v″⟩‖² ≤ 2(1 − cos Θ)‖|v⟩‖²` fails at `Π = 1`, `Λ = 0`,
`Θ = 2π`, `|w⟩ ≠ 0`, where `|v⟩ = P_Θ Π|w⟩ = |w⟩`. -/
theorem display_false {w : E} (hw : w ≠ 0) :
    let U := reflProd (1 : E →L[ℂ] E) 0
    let v := smallPhaseProj U (2 * Real.pi) ((1 : E →L[ℂ] E) w)
    v = w ∧ ¬ ‖v - U v‖ ^ 2 ≤ 2 * (1 - Real.cos (2 * Real.pi)) * ‖v‖ ^ 2 := by
  intro U v
  have hv : v = w := smallPhaseProj_of_pi_le (A := (0 : E →L[ℂ] E)) (B := 1)
    (IsStarProjection.zero _) (IsStarProjection.one _)
    (by linarith [Real.pi_pos]) w
  refine ⟨hv, ?_⟩
  have hU : U w = -w := by
    change reflProd (1 : E →L[ℂ] E) 0 w = -w
    rw [reflProd_one_zero]
    simp
  rw [hv, hU, Real.cos_two_pi, sub_neg_eq_add]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have : ‖w + w‖ = 2 * ‖w‖ := by
    rw [← two_smul ℂ w, norm_smul]
    simp
  rw [this]
  nlinarith [sq_pos_of_pos hn]

end General

section Example

/-- The plane `ℂ²`. -/
local notation "C2" => EuclideanSpace ℂ (Fin 2)

theorem inner_vθ (φ : ℝ) (u : C2) :
    ⟪vθ φ, u⟫_ℂ = (Real.cos φ : ℂ) * u 0 + (Real.sin φ : ℂ) * u 1 := by
  rw [vθ, inner_add_left, inner_smul_left, inner_smul_left, inner_e0, inner_e1, Complex.conj_ofReal,
    Complex.conj_ofReal]

theorem vθ_apply_zero (φ : ℝ) : vθ φ 0 = (Real.cos φ : ℂ) := by
  simp [vθ, e0_apply, e1_apply]

theorem vθ_apply_one (φ : ℝ) : vθ φ 1 = (Real.sin φ : ℂ) := by
  simp [vθ, e0_apply, e1_apply]

theorem Pθ_e1 (φ : ℝ) : Pθ φ e1 = (Real.sin φ : ℂ) • vθ φ := by
  have h : ⟪vθ φ, e1⟫_ℂ = (Real.sin φ : ℂ) := by
    rw [inner_vθ, e1_apply, e1_apply]
    simp
  simp [Pθ, InnerProductSpace.rankOne_apply, h]

theorem Qe_e1 : Qe e1 = 0 := by
  simp [Qe, InnerProductSpace.rankOne_apply, inner_e0, e1_apply]

/-- `R_B R_A` on `ℂ²` in coordinates: the rotation by `2φ`, computed directly. -/
theorem reflProd_coords (φ : ℝ) (u : C2) :
    (reflProd (Pθ φ) Qe u) 0 = (Real.cos (2 * φ) : ℂ) * u 0 - (Real.sin (2 * φ) : ℂ) * u 1 ∧
    (reflProd (Pθ φ) Qe u) 1 = (Real.sin (2 * φ) : ℂ) * u 0 + (Real.cos (2 * φ) : ℂ) * u 1 := by
  have hq0 : (refl Qe u) 0 = u 0 := by
    rw [refl_C2_apply]
    simp [Qe, InnerProductSpace.rankOne_apply, inner_e0, e0_apply]
    ring
  have hq1 : (refl Qe u) 1 = -u 1 := by
    rw [refl_C2_apply]
    simp [Qe, InnerProductSpace.rankOne_apply, inner_e0, e0_apply]
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hc2 : (Real.cos (2 * φ) : ℂ) = 2 * (Real.cos φ : ℂ) ^ 2 - 1 := by
    rw [Real.cos_two_mul]
    push_cast
    ring
  have hs2 : (Real.sin (2 * φ) : ℂ) = 2 * (Real.sin φ : ℂ) * (Real.cos φ : ℂ) := by
    rw [Real.sin_two_mul]
    push_cast
    ring
  have hp : ∀ y : C2, ∀ j, (Pθ φ y) j = ⟪vθ φ, y⟫_ℂ * vθ φ j := by
    intro y j
    simp [Pθ, InnerProductSpace.rankOne_apply]
  constructor
  · rw [reflProd_apply, refl_C2_apply, hp, inner_vθ, vθ_apply_zero, hq0, hq1, hc2, hs2]
    ring
  · rw [reflProd_apply, refl_C2_apply, hp, inner_vθ, vθ_apply_one, hq0, hq1, hc2, hs2]
    linear_combination (-2 * u 1 : ℂ) * hcs

/-- An eigenvector equation for the rotation, in coordinates. -/
theorem eigen_of_coords (φ : ℝ) (f : C2) (μ : ℂ)
    (h0 : (Real.cos (2 * φ) : ℂ) * f 0 - (Real.sin (2 * φ) : ℂ) * f 1 = μ * f 0)
    (h1 : (Real.sin (2 * φ) : ℂ) * f 0 + (Real.cos (2 * φ) : ℂ) * f 1 = μ * f 1) :
    reflProd (Pθ φ) Qe f = μ • f := by
  obtain ⟨c0, c1⟩ := reflProd_coords φ f
  ext j
  fin_cases j
  · simpa using c0.trans h0
  · simpa using c1.trans h1

/-- `e₀ − i e₁` is an eigenvector of the rotation by `2φ`, with eigenvalue `e^{2iφ}`. -/
theorem rotation_eigenvector_pos (φ : ℝ) :
    reflProd (Pθ φ) Qe (e0 - Complex.I • e1) =
      Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) • (e0 - Complex.I • e1) := by
  have hE : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) =
      (Real.cos (2 * φ) : ℂ) + (Real.sin (2 * φ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have c0 : (e0 - Complex.I • e1) 0 = 1 := by simp [e0_apply, e1_apply]
  have c1 : (e0 - Complex.I • e1) 1 = -Complex.I := by simp [e0_apply, e1_apply]
  refine eigen_of_coords φ _ _ ?_ ?_
  · rw [c0, c1, hE]
    ring
  · rw [c0, c1, hE]
    linear_combination (Real.sin (2 * φ) : ℂ) * Complex.I_mul_I

/-- `e₀ + i e₁` is an eigenvector of the rotation by `2φ`, with eigenvalue `e^{−2iφ}`. -/
theorem rotation_eigenvector_neg (φ : ℝ) :
    reflProd (Pθ φ) Qe (e0 + Complex.I • e1) =
      Complex.exp (((-(2 * φ) : ℝ) : ℂ) * Complex.I) • (e0 + Complex.I • e1) := by
  have hE : Complex.exp (((-(2 * φ) : ℝ) : ℂ) * Complex.I) =
      (Real.cos (2 * φ) : ℂ) - (Real.sin (2 * φ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  have c0 : (e0 + Complex.I • e1) 0 = 1 := by simp [e0_apply, e1_apply]
  have c1 : (e0 + Complex.I • e1) 1 = Complex.I := by simp [e0_apply, e1_apply]
  refine eigen_of_coords φ _ _ ?_ ?_
  · rw [c0, c1, hE]
    ring
  · rw [c0, c1, hE]
    linear_combination (Real.sin (2 * φ) : ℂ) * Complex.I_mul_I

/-- At `Θ = 2φ` both eigenvectors are in the span, so the span is the whole plane. -/
theorem mem_smallPhaseSpace_example {φ : ℝ} (hφ : 0 ≤ φ) (x : C2) :
    x ∈ smallPhaseSpace (reflProd (Pθ φ) Qe) (2 * φ) := by
  have habs : |2 * φ| ≤ 2 * φ := by rw [abs_of_nonneg (by linarith)]
  have hp : e0 - Complex.I • e1 ∈ smallPhaseSpace (reflProd (Pθ φ) Qe) (2 * φ) :=
    Submodule.subset_span ⟨2 * φ, habs, rotation_eigenvector_pos φ⟩
  have hn : e0 + Complex.I • e1 ∈ smallPhaseSpace (reflProd (Pθ φ) Qe) (2 * φ) :=
    Submodule.subset_span ⟨-(2 * φ), by rwa [abs_neg], rotation_eigenvector_neg φ⟩
  have h0 : e0 ∈ smallPhaseSpace (reflProd (Pθ φ) Qe) (2 * φ) := by
    have := Submodule.smul_mem _ (1 / 2 : ℂ) (Submodule.add_mem _ hp hn)
    convert this using 1
    rw [sub_add_add_cancel, ← two_smul ℂ e0, smul_smul]
    norm_num
  have h1 : e1 ∈ smallPhaseSpace (reflProd (Pθ φ) Qe) (2 * φ) := by
    have := Submodule.smul_mem _ (-Complex.I / 2 : ℂ) (Submodule.sub_mem _ hn hp)
    convert this using 1
    rw [add_sub_sub_cancel, ← two_smul ℂ, smul_smul, smul_smul]
    have : -Complex.I / 2 * (2 * Complex.I) = 1 := by
      linear_combination -Complex.I_mul_I
    rw [show (-Complex.I / 2 * 2) * Complex.I = -Complex.I / 2 * (2 * Complex.I) by ring, this, one_smul]
  have hx : x = x 0 • e0 + x 1 • e1 := by
    ext j
    fin_cases j <;> simp [e0_apply, e1_apply]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- **The bound compared with the truth**: on the example, `‖P_{2φ} Π_B e₁‖ = sin φ ‖e₁‖`. -/
theorem example_tight {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Qe e1 = 0 ∧
      ‖smallPhaseProj (reflProd (Pθ φ) Qe) (2 * φ) (Pθ φ e1)‖ = Real.sin φ * ‖e1‖ := by
  refine ⟨Qe_e1, ?_⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  rw [smallPhaseProj,
    Submodule.starProjection_eq_self_iff.mpr (mem_smallPhaseSpace_example hφ.1.le _), Pθ_e1,
    norm_smul, norm_vθ, norm_e1, Complex.norm_real, Real.norm_of_nonneg hs.le]

end Example

end

end QCertBench.EFFGAP
