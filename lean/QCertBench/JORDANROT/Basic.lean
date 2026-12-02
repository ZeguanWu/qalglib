import QCertBench.JORDANROT.Statement
import QCertBench.JORDAN.Main
import QCertBench.ROT2.Main

/-!
# JORDANROT: reflections on invariant subspaces, and the rotation on one block

* `refl_apply`, `invariant_refl`, `invariant_reflProd`: the definitions as formulas; a subspace
  invariant under `P` and `Q` is invariant under `R_P R_Q`.
* `oneDim_act`: on a one-dimensional block `R_P R_Q` is multiplication by `±1`, with the sign read
  off from JORDAN's `oneDim_cases` (GSLW Eqs. (25) and (27) at `U = I`; Szegedy Lemma 8 and §12).
* `isAngleBlock_symm`: an angle block for `P, Q` is one for `Q, P`.
* `rotation_of_pair`: the rotation by `2θ` on a two-dimensional block, for every pair of lines
  `v, w`. The proof reuses ROT2's `rotation_step`, with good subspace `(img Q)ᗮ` and `ψ = v`: then
  ROT2's `iter = −R_ψ R_K` agrees with `R_P R_Q` on the block, because `R_K = 2Q − I` everywhere and
  `R_ψ = I − 2P` on the block.
-/

namespace QCertBench.JORDANROT

open scoped InnerProductSpace
open QCertBench.JORDAN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem refl_apply (P : E →L[ℂ] E) (x : E) : refl P x = (2 : ℂ) • P x - x := by
  simp [refl]

theorem reflProd_apply (P Q : E →L[ℂ] E) (x : E) : reflProd P Q x = refl P (refl Q x) :=
  rfl

theorem invariant_refl {P : E →L[ℂ] E} {V : Submodule ℂ E} (h : Invariant P V) :
    Invariant (refl P) V := by
  intro x hx
  rw [refl_apply]
  exact V.sub_mem (V.smul_mem _ (h x hx)) hx

theorem invariant_reflProd {P Q : E →L[ℂ] E} {V : Submodule ℂ E} (hP : Invariant P V)
    (hQ : Invariant Q V) : Invariant (reflProd P Q) V :=
  fun x hx => invariant_refl hP _ (invariant_refl hQ x hx)

/-- On a one-dimensional block, `R_P R_Q` is multiplication by `1` when `P` and `Q` agree there,
and by `−1` when they differ. -/
theorem oneDim_act [CompleteSpace E] {P Q : E →L[ℂ] E} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) {V : Submodule ℂ E} (hV : Module.finrank ℂ V = 1)
    (hPV : Invariant P V) (hQV : Invariant Q V) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ V, reflProd P Q x = ε • x := by
  rcases oneDim_cases hP hV hPV with hp | hp <;> rcases oneDim_cases hQ hV hQV with hq | hq
  · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
    have hrq : refl Q x = x := by rw [refl_apply, hq x hx, two_smul, add_sub_cancel_right]
    rw [reflProd_apply, hrq, refl_apply, hp x hx, two_smul, add_sub_cancel_right, one_smul]
  · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
    have hrq : refl Q x = -x := by rw [refl_apply, hq x hx, smul_zero, zero_sub]
    rw [reflProd_apply, hrq, map_neg, refl_apply, hp x hx, two_smul, add_sub_cancel_right,
      neg_smul, one_smul]
  · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
    have hrq : refl Q x = x := by rw [refl_apply, hq x hx, two_smul, add_sub_cancel_right]
    rw [reflProd_apply, hrq, refl_apply, hp x hx, smul_zero, zero_sub, neg_smul, one_smul]
  · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
    have hrq : refl Q x = -x := by rw [refl_apply, hq x hx, smul_zero, zero_sub]
    rw [reflProd_apply, hrq, map_neg, refl_apply, hp x hx, smul_zero, zero_sub, neg_neg, one_smul]

/-- `P` and `Q` play symmetric roles in an angle block. -/
theorem isAngleBlock_symm {P Q : E →L[ℂ] E} {V : Submodule ℂ E} {θ : ℝ}
    (h : IsAngleBlock P Q V θ) : IsAngleBlock Q P V θ := by
  obtain ⟨v, w, hv, hw, hv1, hw1, hvw, hact⟩ := h
  refine ⟨w, v, hw, hv, hw1, hv1, ?_, fun x hx => ⟨(hact x hx).2, (hact x hx).1⟩⟩
  rw [← inner_conj_symm, hvw, Complex.conj_ofReal]

variable [CompleteSpace E]

/-- **The rotation by `2θ`, for given lines `v, w` of a two-dimensional block.** In the orthonormal
basis `e₀ = w`, `e₁ = u` of the block, with `v = cos θ w + sin θ u`, the matrix of `R_P R_Q` is
`[[cos 2θ, −sin 2θ], [sin 2θ, cos 2θ]]`. -/
theorem rotation_of_pair [FiniteDimensional ℂ E] {P Q : E →L[ℂ] E} (hQ : IsStarProjection Q)
    {V : Submodule ℂ E} {θ : ℝ} (hV : Module.finrank ℂ V = 2) (hQV : Invariant Q V)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {v w : E} (hv : v ∈ V) (hw : w ∈ V)
    (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℂ = (Real.cos θ : ℂ))
    (hact : ∀ x ∈ V, P x = ⟪v, x⟫_ℂ • v ∧ Q x = ⟪w, x⟫_ℂ • w) :
    ∃ u : E, u ∈ V ∧ ‖u‖ = 1 ∧ ⟪w, u⟫_ℂ = 0 ∧ Q u = 0 ∧ Submodule.span ℂ {w, u} = V ∧
      v = (Real.cos θ : ℂ) • w + (Real.sin θ : ℂ) • u ∧
      reflProd P Q w = (Real.cos (2 * θ) : ℂ) • w + (Real.sin (2 * θ) : ℂ) • u ∧
      reflProd P Q u = (-(Real.sin (2 * θ) : ℂ)) • w + (Real.cos (2 * θ) : ℂ) • u := by
  have hwv : ⟪w, v⟫_ℂ = (Real.cos θ : ℂ) := by
    rw [← inner_conj_symm, hvw, Complex.conj_ofReal]
  obtain ⟨u, huV, hu1, hwu, hQu, hvdef⟩ :=
    angle_basis (P := Q) (Q := P) hθ hw hv hw1 hv1 hwv
      (fun x hx => ⟨(hact x hx).2, (hact x hx).1⟩)
  have hspan := angle_span hV hw huV hw1 hu1 hwu
  have hQw : Q w = w := (angle_apply hv hw hv1 hw1 hvw hact).2.1
  obtain ⟨L, _, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hQ
  -- `R_K = 2Q − I` for the good subspace `K = Lᗮ`, and ROT2's iterate is `R_P R_Q` on the block.
  have hrefl : ∀ x, ROT2.reflSub (𝕜 := ℂ) Lᗮ x = refl L.starProjection x := by
    intro x
    rw [ROT2.reflSub_apply, refl_apply, Submodule.starProjection_orthogonal_val]
    module
  have hiter : ∀ x ∈ V, ROT2.iter (𝕜 := ℂ) Lᗮ v x = reflProd P L.starProjection x := by
    intro x hx
    have hy := invariant_refl hQV x hx
    rw [ROT2.iter_apply, hrefl, ROT2.reflState_apply, reflProd_apply, refl_apply P,
      (hact _ hy).1]
    abel
  have hg : u ∈ Lᗮ := (Submodule.starProjection_apply_eq_zero_iff L).mp hQu
  have hb : w ∈ Lᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.starProjection_eq_self_iff.mp hQw
  have hψ : (Real.sin θ : ℂ) • u + (Real.cos θ : ℂ) • w = v := by
    rw [hvdef, add_comm]
  have hstep : ∀ φ : ℝ, reflProd P L.starProjection
      ((Real.sin φ : ℂ) • u + (Real.cos φ : ℂ) • w) =
        (Real.sin (φ + 2 * θ) : ℂ) • u + (Real.cos (φ + 2 * θ) : ℂ) • w := by
    intro φ
    have h := ROT2.rotation_step (𝕜 := ℂ) Lᗮ θ φ hg hb hu1 hw1
    have h' : ROT2.iter (𝕜 := ℂ) Lᗮ v ((Real.sin φ : ℂ) • u + (Real.cos φ : ℂ) • w) =
        (Real.sin (φ + 2 * θ) : ℂ) • u + (Real.cos (φ + 2 * θ) : ℂ) • w := by
      rw [← hψ]
      exact h
    rw [← hiter _ (V.add_mem (V.smul_mem _ huV) (V.smul_mem _ hw)), h']
  refine ⟨u, huV, hu1, hwu, hQu, hspan, hvdef, ?_, ?_⟩
  · have h := hstep 0
    simp only [Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_smul,
      one_smul, zero_add] at h
    rw [h, add_comm]
  · have h := hstep (Real.pi / 2)
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      zero_smul, one_smul, add_zero] at h
    rw [h, Real.sin_add, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two, add_comm]
    simp

/-- `IsRotationBlock` from an angle block of dimension two. -/
theorem isRotationBlock [FiniteDimensional ℂ E] {P Q : E →L[ℂ] E} (hQ : IsStarProjection Q)
    {V : Submodule ℂ E} {θ : ℝ} (hV : Module.finrank ℂ V = 2) (hQV : Invariant Q V)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (h : IsAngleBlock P Q V θ) :
    IsRotationBlock P Q V θ := by
  obtain ⟨v, w, hv, hw, hv1, hw1, hvw, hact⟩ := h
  obtain ⟨u, -, hu1, hwu, -, hspan, hvdef, h0, h1⟩ :=
    rotation_of_pair hQ hV hQV hθ hv hw hv1 hw1 hvw hact
  refine ⟨w, u, hw1, hu1, hwu, hspan, fun x hx => ⟨(hact x hx).2, ?_⟩, h0, h1⟩
  rw [← hvdef]
  exact (hact x hx).1

end QCertBench.JORDANROT
