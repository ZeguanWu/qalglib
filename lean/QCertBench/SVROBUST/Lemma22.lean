import QCertBench.SVROBUST.Statement
import QCertBench.SVROBUST.Rotation
import QCertBench.SVROBUST.Hybrid

/-!
# SVROBUST: GSLW Lemma 22

The proof of GSLW (pp. 23–24), on `F E` (`Space`):
* `U = dil T₀ T₁` has `T₀`, `T₁` in its blocks `(0, 0)`, `(1, 1)` (`Dilation`); with
  `ιΠι†`, `ιΠ̃ι†` its compression is `ιΠ̃T₀Πι†` (`dil_pr_emb`, `compress_lift`);
* `Ū = W†UW` has the compression `ι Π̃(c²T₀ + s²T₁)Π ι†` (`conj_pr_emb`), `c² = 1/(1+ε)`,
  `s² = ε/(1+ε)`;
* Theorem 17 (item `QSVT`) for `U` and `Ū`, on the lifted decompositions (`Space`), and
  `‖Π'U_ΦΠ − Π'Ū_ΦΠ‖ ≤ ‖U_Φ − Ū_Φ‖ ≤ n‖U − Ū‖ ≤ n(‖I − W†‖ + ‖I − W‖) ≤ 2n√ε` (`Hybrid`, `Rotation`):
  this is `half`;
* the first half with `T₀ = A`, `T₁ = (Ã − A)/ε`, the second with `T₀ = Ã`, `T₁ = 0`; both compress to
  `Ã/(1+ε)`; the triangle inequality gives `4n√ε` (`lemma22_of_achieves`).
`Φ` comes from Corollary 8 (item `QSPREAL`, `corollary8_of_condP`) for `n ≥ 1`. For `n = 0`, `P` is a
constant `c` and `P^{(SV)}(A) = cΠ` for every `A` (issue SVROBUST-1). At `ε = 0` the print's
`(Ã − A)/ε` is read as `0` (Lean's `0⁻¹ = 0`), and the same proof runs (issue SVROBUST-2).
-/

namespace QCertBench.SVROBUST

open scoped InnerProductSpace
open Polynomial QCertBench.QSVT
open QCertBench.QSPREAL (Achieves Requirements corollary8_of_condP)
open QCertBench.QSPCHAR (CondP)

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### The compressions -/

/-- If the first block of `V(ιy)` is `Ty` for every `y`, then `ιΠ̃ι† V ιΠι† = ι Π̃TΠ ι†`. -/
theorem compress_lift {V : F E →L[ℂ] F E} {T Pi Pit : E →L[ℂ] E} (hV : ∀ y, pr (V (emb y)) = T y) :
    lift Pit * V * lift Pi = lift (Pit * T * Pi) := by
  ext v : 1
  show lift Pit (V (lift Pi v)) = lift (Pit * T * Pi) v
  rw [lift_apply Pit, lift_apply Pi, lift_apply (Pit * T * Pi), hV]
  rfl

theorem emb_mem_low (y : E) : emb y ∈ low :=
  mem_low.mpr ⟨by simp [emb_apply], by simp [emb_apply]⟩

variable {T₀ T₁ : E →L[ℂ] E}

/-- **`Π̃UΠ = A`**: the block `(0, 0)` of `U` is `T₀`. -/
theorem dil_pr_emb (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) (y : E) : pr (dil h₀ h₁ (emb y)) = T₀ y := by
  rw [dil_apply h₀ h₁ (emb_mem_low y), pr_apply, colMap_apply_zero, ← pr_apply, pr_emb]

/-- **`Π̃W†UWΠ = Ã/(1+ε)`**, in general: the block `(0, 0)` of `W†UW` is `c²T₀ + s²T₁`. -/
theorem conj_pr_emb (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (y : E) :
    pr ((rotInv ε * dil h₀ h₁ * rot ε : F E →L[ℂ] F E) (emb y)) =
      ((((1 + ε)⁻¹ : ℝ) : ℂ) • T₀ + ((ε * (1 + ε)⁻¹ : ℝ) : ℂ) • T₁) y := by
  show pr (rotInv ε (dil h₀ h₁ (rot ε (emb y)))) = _
  rw [pr_apply, rotInv_apply_zero, dil_apply h₀ h₁ (rot_emb_mem_low y), colMap_apply_zero,
    colMap_apply_one, rot_emb_zero, rot_emb_one, map_smul, map_smul, smul_smul, smul_smul,
    ← rs_mul_rs hε, ← rc_mul_rc hε]
  push_cast
  rfl

/-- `‖ΠXQ‖ ≤ ‖X‖` for orthogonal projectors `Π`, `Q`. -/
theorem norm_proj_mul_mul_proj_le {P Q X : F E →L[ℂ] F E} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : ‖P * X * Q‖ ≤ ‖X‖ := by
  have hp := hP.norm_le
  have hq := hQ.norm_le
  calc ‖P * X * Q‖ ≤ ‖P‖ * ‖X‖ * ‖Q‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

/-! ### One half of the proof -/

/-- **One half of GSLW's proof of Lemma 22.** For contractions `T₀`, `T₁`, a decomposition of `T₀` and
one of `c²T₀ + s²T₁` (between `img Π` and `img Π̃`), and `Φ`, `P` related by (14): the transforms differ
by at most `2n√ε`. The first half of the print is `T₀ = A`, `T₁ = (Ã − A)/ε`; the second is `T₀ = Ã`,
`T₁ = 0`. -/
theorem half {n : ℕ} {Φ : Fin n → ℝ} {P : ℂ[X]} (hA : Achieves Φ P) {Pi Pit : E →L[ℂ] E}
    (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit) (h₀ : ‖T₀‖ ≤ 1) (h₁ : ‖T₁‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E} (h : IsSVD Pi Pit T₀ d dt ς ψ ψt)
    {d' dt' : ℕ} {ς' : ℕ → ℝ} {ψ' ψt' : ℕ → E}
    (h' : IsSVD Pi Pit ((((1 + ε)⁻¹ : ℝ) : ℂ) • T₀ + ((ε * (1 + ε)⁻¹ : ℝ) : ℂ) • T₁)
      d' dt' ς' ψ' ψt') :
    (Odd n → ‖svOdd (polyFun P) d dt ς ψ ψt - svOdd (polyFun P) d' dt' ς' ψ' ψt'‖ ≤
      2 * n * √ε) ∧
    (Even n → ‖svEven (polyFun P) d ς ψ - svEven (polyFun P) d' ς' ψ'‖ ≤ 2 * n * √ε) := by
  have hU : dil h₀ h₁ ∈ unitary (F E →L[ℂ] F E) := dil_mem_unitary h₀ h₁
  have hUb : rotInv ε * dil h₀ h₁ * rot ε ∈ unitary (F E →L[ℂ] F E) :=
    mul_mem (mul_mem (rotInv_mem_unitary hε) hU) (rot_mem_unitary hε)
  have hLP := isStarProjection_lift hP
  have hLPt := isStarProjection_lift hPt
  have c1 : lift Pit * dil h₀ h₁ * lift Pi = lift T₀ := by
    rw [compress_lift (dil_pr_emb h₀ h₁), isSVD_compress hP hPt h]
  have c2 : lift Pit * (rotInv ε * dil h₀ h₁ * rot ε) * lift Pi =
      lift ((((1 + ε)⁻¹ : ℝ) : ℂ) • T₀ + ((ε * (1 + ε)⁻¹ : ℝ) : ℂ) • T₁) := by
    rw [compress_lift (conj_pr_emb h₀ h₁ hε), isSVD_compress hP hPt h']
  have H : IsSVD (lift Pi) (lift Pit) (lift Pit * dil h₀ h₁ * lift Pi) d dt ς
      (fun i => emb (ψ i)) (fun i => emb (ψt i)) := by
    rw [c1]; exact isSVD_lift h
  have H' : IsSVD (lift Pi) (lift Pit) (lift Pit * (rotInv ε * dil h₀ h₁ * rot ε) * lift Pi)
      d' dt' ς' (fun i => emb (ψ' i)) (fun i => emb (ψt' i)) := by
    rw [c2]; exact isSVD_lift h'
  have hd : ‖dil h₀ h₁ - rotInv ε * dil h₀ h₁ * rot ε‖ ≤ 2 * √ε := by
    have := norm_sub_conj_le (W := rot ε) (W' := rotInv ε) (norm_le_one_of_mem_unitary hU)
      (norm_le_one_of_mem_unitary (rotInv_mem_unitary hε))
    linarith [norm_one_sub_rot (E := E) hε, norm_one_sub_rotInv (E := E) hε]
  have hphi := norm_Uphi_sub_le hU hUb hLP hLPt Φ
  have hbound : (n : ℝ) * ‖dil h₀ h₁ - rotInv ε * dil h₀ h₁ * rot ε‖ ≤ 2 * n * √ε := by
    calc (n : ℝ) * ‖dil h₀ h₁ - rotInv ε * dil h₀ h₁ * rot ε‖ ≤ n * (2 * √ε) :=
          mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
      _ = 2 * n * √ε := by ring
  constructor
  · intro hn
    have t1 := theorem17_odd hU hLP hLPt H hA hn
    have t2 := theorem17_odd hUb hLP hLPt H' hA hn
    rw [svOdd_emb] at t1 t2
    rw [← norm_lift, lift_sub, t1, t2, ← sub_mul, ← mul_sub]
    exact (norm_proj_mul_mul_proj_le hLPt hLP).trans (hphi.trans hbound)
  · intro hn
    have t1 := theorem17_even hU hLP hLPt H hA hn
    have t2 := theorem17_even hUb hLP hLPt H' hA hn
    rw [svEven_emb] at t1 t2
    rw [← norm_lift, lift_sub, t1, t2, ← sub_mul, ← mul_sub]
    exact (norm_proj_mul_mul_proj_le hLP hLP).trans (hphi.trans hbound)

/-! ### Lemma 22 -/

/-- **GSLW Lemma 22 for `Φ`, `P` related by (14)**, for every `n`. -/
theorem lemma22_of_achieves {n : ℕ} {Φ : Fin n → ℝ} {P : ℂ[X]} (hA : Achieves Φ P)
    {Pi Pit A At : E →L[ℂ] E} (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (hA1 : ‖A‖ ≤ 1) (hAt1 : ‖At‖ ≤ 1)
    {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E} (h : IsSVD Pi Pit A d dt ς ψ ψt)
    {d' dt' : ℕ} {ς' : ℕ → ℝ} {ψ' ψt' : ℕ → E} (h' : IsSVD Pi Pit At d' dt' ς' ψ' ψt') :
    (Odd n → ‖svOdd (polyFun P) d dt ς ψ ψt - svOdd (polyFun P) d' dt' ς' ψ' ψt'‖ ≤
      4 * (n : ℝ) * √‖A - At‖) ∧
    (Even n → ‖svEven (polyFun P) d ς ψ - svEven (polyFun P) d' ς' ψ'‖ ≤
      4 * (n : ℝ) * √‖A - At‖) := by
  set ε := ‖A - At‖ with hεdef
  have hε : 0 ≤ ε := norm_nonneg _
  have hr : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr (by linarith)
  -- the decomposition of `Ã/(1+ε)`
  have hK := isSVD_smul h' hr
  -- `B̃ = (Ã − A)/ε`, read as `0` at `ε = 0`
  set Bt : E →L[ℂ] E := ((ε⁻¹ : ℝ) : ℂ) • (At - A) with hBt
  have hB1 : ‖Bt‖ ≤ 1 := by
    rw [hBt, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hε),
      norm_sub_rev, ← hεdef]
    rcases eq_or_lt_of_le hε with h0 | h0
    · rw [← h0]; simp
    · rw [inv_mul_cancel₀ h0.ne']
  have e1 : (((1 + ε)⁻¹ : ℝ) : ℂ) • A + ((ε * (1 + ε)⁻¹ : ℝ) : ℂ) • Bt =
      (((1 + ε)⁻¹ : ℝ) : ℂ) • At := by
    rcases eq_or_lt_of_le hε with h0 | h0
    · have hAA : A = At := sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hεdef, ← h0]))
      rw [hBt, ← h0, hAA]
      simp
    · rw [hBt, smul_smul, ← Complex.ofReal_mul,
        show ε * (1 + ε)⁻¹ * ε⁻¹ = (1 + ε)⁻¹ by field_simp, ← smul_add, add_sub_cancel]
  have e2 : (((1 + ε)⁻¹ : ℝ) : ℂ) • At + ((ε * (1 + ε)⁻¹ : ℝ) : ℂ) • (0 : E →L[ℂ] E) =
      (((1 + ε)⁻¹ : ℝ) : ℂ) • At := by
    rw [smul_zero, add_zero]
  have H1 := half hA hP hPt hA1 hB1 hε h (e1 ▸ hK)
  have H2 := half hA hP hPt hAt1 (by simp : ‖(0 : E →L[ℂ] E)‖ ≤ 1) hε h' (e2 ▸ hK)
  constructor
  · intro hn
    calc _ ≤ ‖svOdd (polyFun P) d dt ς ψ ψt - svOdd (polyFun P) d' dt' (fun i => (1 + ε)⁻¹ * ς' i) ψ' ψt'‖ +
          ‖svOdd (polyFun P) d' dt' ς' ψ' ψt' -
            svOdd (polyFun P) d' dt' (fun i => (1 + ε)⁻¹ * ς' i) ψ' ψt'‖ := by
          rw [norm_sub_rev (svOdd (polyFun P) d' dt' ς' ψ' ψt')]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * n * √ε + 2 * n * √ε := add_le_add (H1.1 hn) (H2.1 hn)
      _ = 4 * (n : ℝ) * √ε := by ring
  · intro hn
    calc _ ≤ ‖svEven (polyFun P) d ς ψ - svEven (polyFun P) d' (fun i => (1 + ε)⁻¹ * ς' i) ψ'‖ +
          ‖svEven (polyFun P) d' ς' ψ' - svEven (polyFun P) d' (fun i => (1 + ε)⁻¹ * ς' i) ψ'‖ := by
          rw [norm_sub_rev (svEven (polyFun P) d' ς' ψ')]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * n * √ε + 2 * n * √ε := add_le_add (H1.2 hn) (H2.2 hn)
      _ = 4 * (n : ℝ) * √ε := by ring

/-- For a constant `c`, `c^{(SV)}(A) = cΠ` for every decomposition (Definition 16, even form). -/
theorem svEven_const {Pi Pit A : E →L[ℂ] E} (hP : IsStarProjection Pi) {d dt : ℕ} {ς : ℕ → ℝ}
    {ψ ψt : ℕ → E} (h : IsSVD Pi Pit A d dt ς ψ ψt) (c : ℂ) :
    svEven (fun _ => c) d ς ψ = c • Pi := by
  ext x : 1
  rw [svEven_apply]
  show ∑ i ∈ Finset.range d, c • ⟪ψ i, x⟫_ℂ • ψ i = c • Pi x
  rw [h.pi_apply hP x, Finset.smul_sum]

/-- **GSLW Lemma 22 with `deg P ≤ n`** (the requirements of Corollary 8 as `QSPCHAR.CondP n P`), for every
`n`: `Φ` from Corollary 8 for `n ≥ 1` (`QSPREAL.corollary8_of_condP`); for `n = 0`, `P` is constant and
both sides are `0` (issue SVROBUST-1). -/
theorem lemma22_of_condP {n : ℕ} {P : ℂ[X]} (hPc : CondP n P)
    {Pi Pit A At : E →L[ℂ] E} (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit)
    (hA1 : ‖A‖ ≤ 1) (hAt1 : ‖At‖ ≤ 1)
    {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E} (h : IsSVD Pi Pit A d dt ς ψ ψt)
    {d' dt' : ℕ} {ς' : ℕ → ℝ} {ψ' ψt' : ℕ → E} (h' : IsSVD Pi Pit At d' dt' ς' ψ' ψt') :
    (Odd n → ‖svOdd (polyFun P) d dt ς ψ ψt - svOdd (polyFun P) d' dt' ς' ψ' ψt'‖ ≤
      4 * (n : ℝ) * √‖A - At‖) ∧
    (Even n → ‖svEven (polyFun P) d ς ψ - svEven (polyFun P) d' ς' ψ'‖ ≤
      4 * (n : ℝ) * √‖A - At‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun h0 => absurd h0 (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩), fun _ => ?_⟩
    have hdeg : P.degree ≤ 0 := by simpa using hPc.1.1
    have hfun : polyFun P = fun _ => P.coeff 0 := by
      funext x
      rw [polyFun, Polynomial.eq_C_of_degree_le_zero hdeg, Polynomial.eval_C, Polynomial.coeff_C_zero]
    rw [hfun, svEven_const hP h, svEven_const hP h', sub_self, norm_zero]
    simp
  · obtain ⟨Φ, hΦ⟩ := corollary8_of_condP n hn P hPc
    exact lemma22_of_achieves hΦ hP hPt hA1 hAt1 h h'

/-- **GSLW Lemma 22** (the statement's form). -/
theorem lemma22 : Lemma22 E :=
  fun _ _ hP _ _ _ _ hPi hPit hA hAt _ _ _ _ _ h _ _ _ _ _ h' =>
    lemma22_of_condP hP.2 hPi hPit hA hAt h h'

end

end QCertBench.SVROBUST
