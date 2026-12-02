import QCertBench.INTPIC.Statement
import QCertBench.TORDERED.Main
import QCertBench.DISCADIAB.Steps

/-!
# INTPIC: the proofs

* **CSTWZ Lemma 2** (`lemma2`): the right-hand side of (12) solves `U' = (A + B)U`, `U(0) = I`
  (`exp_T(∫₀ᵗ A) exp_T⁻¹(∫₀ᵗ A) = I`), and item TORDERED's uniqueness (`eq_texp_of_isTOE`). The rotated
  operator is continuous because `exp_T⁻¹(∫₀^τ A)` is TORDERED's continuous `adj A 0 τ`.
* **LW (17)–(19)** (`eq17`, `eq18`, `eq19`): `e^{±iAt}` and `e^{−i(A+B)t}` are constant-generator
  time-ordered evolutions (TORDERED's constant case), so they are differentiable with the expected
  derivatives; (17) by the product rule (`hasDerivAt_mulVec`, proved entrywise); (18) because
  `e^{iAt}e^{−i(A+B)t}` solves `U' = −iH_I U`, `U(0) = I`; (19) from `e^{L•X} = (e^X)^L`.
* **The norm** (`normHI`): `e^{iAs}` is unitary for Hermitian `A`, with `(e^{iAs})* = e^{−iAs}`; item
  DISCADIAB's `norm_unitary_mul`, `norm_mul_unitary`.
-/

namespace QCertBench.INTPIC

open Matrix QCertBench.TORDERED
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## CSTWZ Lemma 2 -/

lemma inv_texp_eq_adj {A : ℝ → Matrix ι ι ℂ} (hA : Continuous A) (τ : ℝ) :
    (texp A 0 τ)⁻¹ = adj A 0 τ :=
  Matrix.inv_eq_right_inv (texp_mul_adj hA 0 τ)

lemma continuous_rotated {A B : ℝ → Matrix ι ι ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (rotated A B) := by
  have h : rotated A B = fun τ => adj A 0 τ * B τ * texp A 0 τ := by
    funext τ
    rw [rotated, inv_texp_eq_adj hA]
  rw [h]
  exact ((continuous_adj hA 0).mul hB).mul (continuous_texp hA 0)

/-- **CSTWZ Lemma 2.** -/
theorem lemma2 : Lemma2 ι := by
  intro A B hA hB t
  have hR := continuous_rotated hA hB
  have hAB : Continuous (fun τ => A τ + B τ) := hA.add hB
  have hU : IsTOE (fun τ => A τ + B τ) 0 (fun t => texp A 0 t * texp (rotated A B) 0 t) := by
    refine ⟨show texp A 0 0 * texp (rotated A B) 0 0 = 1 by
      rw [texp_self hA, texp_self hR, Matrix.one_mul], fun t => ?_⟩
    have h := (hasDerivAt_texp hA 0 t).mul (hasDerivAt_texp hR 0 t)
    convert h using 1
    have hcancel : texp A 0 t * rotated A B t = B t * texp A 0 t := by
      rw [rotated, inv_texp_eq_adj hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        texp_mul_adj hA, Matrix.one_mul]
    rw [Matrix.add_mul, ← Matrix.mul_assoc (texp A 0 t), hcancel]
    simp only [Matrix.mul_assoc]
  exact (eq_texp_of_isTOE hAB hU t).symm

/-! ## The exponentials as constant-generator evolutions -/

/-- `e^{−iMt} = exp_T(∫₀ᵗ (−iM))`. -/
lemma schr_eq_texp (M : Matrix ι ι ℂ) (t : ℝ) :
    schr M t = texp (fun _ => -(Complex.I • M)) 0 t := by
  rw [TORDERED.constantCase (ι := ι), schr]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, sub_zero]
  rw [Complex.real_smul]
  ring

/-- `e^{iAt} = exp_T(∫₀ᵗ (iA))`. -/
lemma expI_eq_texp (A : Matrix ι ι ℂ) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • A) = texp (fun _ => Complex.I • A) 0 t := by
  rw [TORDERED.constantCase (ι := ι)]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, sub_zero]
  rw [Complex.real_smul]
  ring

lemma hasDerivAt_schr (M : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (schr M) (-(Complex.I • M) * schr M t) t := by
  have h := hasDerivAt_texp (H := fun _ => -(Complex.I • M)) continuous_const 0 t
  have he : schr M = texp (fun _ => -(Complex.I • M)) 0 := funext (schr_eq_texp M)
  rw [he]
  exact h

lemma hasDerivAt_expI (A : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((Complex.I * (t : ℂ)) • A))
      ((Complex.I • A) * NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) t := by
  have he : (fun t : ℝ => NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) =
      texp (fun _ => Complex.I • A) 0 := funext (expI_eq_texp A)
  rw [he, expI_eq_texp A t]
  exact hasDerivAt_texp continuous_const 0 t

lemma continuous_schr (M : Matrix ι ι ℂ) : Continuous (schr M) := by
  rw [funext (schr_eq_texp M)]
  exact continuous_texp continuous_const 0

lemma continuous_expI (A : Matrix ι ι ℂ) :
    Continuous (fun t : ℝ => NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) := by
  rw [funext (expI_eq_texp A)]
  exact continuous_texp continuous_const 0

/-- `e^{x} e^{−x} = 1` for matrices. -/
lemma exp_mul_exp_neg (x : Matrix ι ι ℂ) : NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
  rw [← Matrix.exp_add_of_commute x (-x) (Commute.neg_right (Commute.refl x)), add_neg_cancel,
    NormedSpace.exp_zero]

lemma expI_mul_schr (A : Matrix ι ι ℂ) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * schr A t = 1 := by
  rw [schr, neg_smul]
  exact exp_mul_exp_neg _

lemma schr_mul_expI (A : Matrix ι ι ℂ) (t : ℝ) :
    schr A t * NormedSpace.exp ((Complex.I * (t : ℂ)) • A) = 1 := by
  rw [schr, neg_smul]
  simpa using exp_mul_exp_neg (-((Complex.I * (t : ℂ)) • A))

lemma commute_expI (A : Matrix ι ι ℂ) (t : ℝ) :
    Commute A (NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) :=
  ((Commute.refl A).smul_right _).exp_right

lemma continuous_interactionH (A B : Matrix ι ι ℂ) : Continuous (interactionH A B) := by
  have h : interactionH A B =
      fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • A) * B * schr A s := rfl
  rw [h]
  exact ((continuous_expI A).mul continuous_const).mul (continuous_schr A)

/-- The generator identity behind (17) and (18): `iA e^{iAt} + e^{iAt}(−i(A + B)) = −i H_I(t) e^{iAt}`. -/
lemma generator_eq (A B : Matrix ι ι ℂ) (t : ℝ) :
    (Complex.I • A) * NormedSpace.exp ((Complex.I * (t : ℂ)) • A) +
        NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * (-(Complex.I • (A + B))) =
      -(Complex.I • interactionH A B t) * NormedSpace.exp ((Complex.I * (t : ℂ)) • A) := by
  set E := NormedSpace.exp ((Complex.I * (t : ℂ)) • A) with hE
  have hc : A * E = E * A := (commute_expI A t).eq
  have hH : interactionH A B t * E = E * B := by
    rw [interactionH, ← hE, Matrix.mul_assoc, schr_mul_expI, Matrix.mul_one]
  rw [Matrix.neg_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_add]
  rw [hH, hc, smul_add]
  abel

/-! ## LW (18) and (19) -/

/-- The interaction-picture evolution `e^{iAt} e^{−i(A+B)t}` is `𝒯[e^{−i∫₀ᵗ H_I}]`. -/
lemma expI_mul_schr_eq (A B : Matrix ι ι ℂ) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * schr (A + B) t = interactionU A B t := by
  have hcont : Continuous (fun s => -(Complex.I • interactionH A B s)) :=
    ((continuous_interactionH A B).const_smul Complex.I).neg
  have hU : IsTOE (fun s => -(Complex.I • interactionH A B s)) 0
      (fun t => NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * schr (A + B) t) := by
    refine ⟨?_, fun t => ?_⟩
    · simp [schr]
    · have h := (hasDerivAt_expI A t).mul (hasDerivAt_schr (A + B) t)
      convert h using 1
      show -(Complex.I • interactionH A B t) *
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * schr (A + B) t) =
        Complex.I • A * NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * schr (A + B) t +
          NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * (-(Complex.I • (A + B)) * schr (A + B) t)
      rw [← Matrix.mul_assoc (NormedSpace.exp ((Complex.I * (t : ℂ)) • A)) _ (schr (A + B) t),
        ← Matrix.add_mul, generator_eq, Matrix.mul_assoc]
  exact eq_texp_of_isTOE hcont hU t

/-- **LW (18)** for every `t`. -/
lemma eq18_all (A B : Matrix ι ι ℂ) (t : ℝ) : schr (A + B) t = schr A t * interactionU A B t := by
  rw [← expI_mul_schr_eq, ← Matrix.mul_assoc, schr_mul_expI, Matrix.one_mul]

theorem eq18 : Eq18 ι := fun A B _ _ t _ => eq18_all A B t

/-- `e^{−iMt} = (e^{−iMt/L})^L` for `L ≥ 1`. -/
lemma schr_pow (M : Matrix ι ι ℂ) (t : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    schr M t = schr M (t / L) ^ L := by
  rw [schr, schr, ← Matrix.exp_nsmul]
  congr 1
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

/-- **LW (19).** -/
theorem eq19 : Eq19 ι := by
  intro A B _ _ t L _ hL
  exact ⟨schr_pow (A + B) t hL, by rw [eq18_all]⟩

/-! ## LW (17) -/

/-- The entry `(i, j)` of a matrix, as a continuous `ℝ`-linear map. -/
def entryCLM (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The product rule for `M(t) ψ(t)`. -/
lemma hasDerivAt_mulVec {E : ℝ → Matrix ι ι ℂ} {E' : Matrix ι ι ℂ} {ψ : ℝ → ι → ℂ} {ψ' : ι → ℂ}
    {t : ℝ} (hE : HasDerivAt E E' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun t => E t *ᵥ ψ t) (E' *ᵥ ψ t + E t *ᵥ ψ') t := by
  rw [hasDerivAt_pi]
  intro i
  have hent : ∀ j, HasDerivAt (fun t => E t i j) (E' i j) t := fun j =>
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hE
  have hψj : ∀ j, HasDerivAt (fun t => ψ t j) (ψ' j) t := fun j => (hasDerivAt_pi.mp hψ) j
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hent j).mul (hψj j)
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  convert h using 1
  rw [← Finset.sum_add_distrib]

/-- **LW (17).** -/
theorem eq17 : Eq17 ι := by
  intro A B _ _ ψ hψ t
  have h := hasDerivAt_mulVec (hasDerivAt_expI A t) (hψ t)
  convert h using 1
  set E := NormedSpace.exp ((Complex.I * (t : ℂ)) • A) with hE
  have key : ((Complex.I • A) * E + E * (-(Complex.I • (A + B)))) *ᵥ ψ t =
      (-(Complex.I • interactionH A B t) * E) *ᵥ ψ t := by
    rw [hE, generator_eq]
  rw [Matrix.add_mulVec] at key
  have r2 : E *ᵥ -(Complex.I • (A + B) *ᵥ ψ t) = (E * (-(Complex.I • (A + B)))) *ᵥ ψ t := by
    rw [Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mul_smul, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul]
  have l : -(Complex.I • interactionH A B t *ᵥ (E *ᵥ ψ t)) =
      (-(Complex.I • interactionH A B t) * E) *ᵥ ψ t := by
    rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.smul_mul, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]
  rw [l, r2, key]

/-! ## The norm of `H_I` -/

lemma expI_mem_unitary {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ) :
    NormedSpace.exp ((Complex.I * (s : ℂ)) • A) ∈ _root_.unitary (Matrix ι ι ℂ) := by
  have hstar : star (NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) = schr A s := by
    rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, hA.eq, schr]
    congr 2
    simp [Complex.conj_ofReal]
  rw [Unitary.mem_iff, hstar]
  exact ⟨schr_mul_expI A s, expI_mul_schr A s⟩

lemma schr_mem_unitary {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ) :
    schr A s ∈ _root_.unitary (Matrix ι ι ℂ) := by
  have h := Unitary.star_mem (expI_mem_unitary hA s)
  rwa [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, hA.eq,
    show star (Complex.I * (s : ℂ)) = -(Complex.I * (s : ℂ)) by simp [Complex.conj_ofReal],
    ← schr] at h

/-- **LW, after (17)**: `‖H_I(s)‖ = ‖B‖ ≤ ‖A‖ + ‖B‖`. -/
theorem normHI : NormHI ι := by
  intro A B hA _ s
  have h : ‖interactionH A B s‖ = ‖B‖ := by
    rw [interactionH, Matrix.mul_assoc, DISCADIAB.norm_unitary_mul (expI_mem_unitary hA s),
      DISCADIAB.norm_mul_unitary (schr_mem_unitary hA s)]
  exact ⟨h, by rw [h]; linarith [norm_nonneg A]⟩

end

end QCertBench.INTPIC
