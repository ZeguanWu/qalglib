import QAlgLib.MATCONC.Convex

/-!
# MATCONC: Lieb's concavity theorem (Tropp's note)

`Tro11` (arXiv:1101.1070v1) **Theorem 1** (Lieb), p. 1: "Let `H` be a fixed self-adjoint matrix. The map
`A ↦ tr exp(H + log A)` is concave on the positive-definite cone." It is Theorem 3.2 of `Tro12`
(arXiv:1004.4389v7), which cites it.

The proof is Tropp's (p. 3). By (2), `tr exp(H + log A) = max_{X ≻ 0} [tr(XH) − D(X; A) + tr A]`, with
the maximum at `X = exp(H + log A)`; the bracket is jointly concave in `(X, A)` by the joint convexity
of `D` (Fact 4, `relEnt_jointly_convex`), and a partial maximum of a jointly concave function is concave
(Proposition 5). `lieb_exp` runs this argument once, at the maximizers `X₁` and `X₂` and at
`X = aX₁ + bX₂`, with `A = e^M`. `lieb` is the printed form, with Mathlib's `CFC.log`.
-/

namespace QAlgLib.MATCONC

open Matrix QAlgLib.MMW
open scoped ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The exponential of a Hermitian matrix -/

lemma isHermitian_specFun {P : Matrix n n ℂ} (hP : P.IsHermitian) (f : ℝ → ℝ) :
    (specFun hP f).IsHermitian := by
  rw [IsHermitian, specFun, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
    star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp

/-- `exp(f(P)) = (exp ∘ f)(P)`. -/
lemma exp_specFun {P : Matrix n n ℂ} (hP : P.IsHermitian) (f : ℝ → ℝ) :
    NormedSpace.exp (specFun hP f) = specFun hP (fun x => Real.exp (f x)) := by
  let u : (Matrix n n ℂ)ˣ := ⟨eU hP, star (eU hP), eU_mul_star hP, star_mul_eU hP⟩
  have h := Matrix.exp_units_conj u (diagonal fun i => ((f (hP.eigenvalues i) : ℝ) : ℂ))
  simp only [u, Units.inv_mk, Units.val_mk] at h
  rw [specFun, h, Matrix.exp_diagonal, Pi.exp_def, specFun]
  congr 3
  funext i
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

lemma posDef_exp {P : Matrix n n ℂ} (hP : P.IsHermitian) : (NormedSpace.exp P).PosDef := by
  have hu : IsUnit (eU hP) := ⟨⟨eU hP, star (eU hP), eU_mul_star hP, star_mul_eU hP⟩, rfl⟩
  rw [exp_eq_specFun hP, specFun, hu.posDef_star_right_conjugate_iff, posDef_diagonal_iff]
  exact fun i => Complex.zero_lt_real.2 (Real.exp_pos _)

/-- Every positive definite matrix is `e^P` for a Hermitian `P` (its logarithm). -/
lemma exists_exp_eq {X : Matrix n n ℂ} (hX : X.PosDef) :
    ∃ P : Matrix n n ℂ, P.IsHermitian ∧ NormedSpace.exp P = X := by
  refine ⟨specFun hX.1 Real.log, isHermitian_specFun _ _, ?_⟩
  rw [exp_specFun]
  conv_rhs => rw [← specFun_id hX.1]
  exact specFun_congr hX.1 fun i => Real.exp_log (hX.eigenvalues_pos i)

omit [Fintype n] [DecidableEq n] in
lemma posDef_combo {X₁ X₂ : Matrix n n ℂ} (h₁ : X₁.PosDef) (h₂ : X₂.PosDef) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : ((a : ℂ) • X₁ + (b : ℂ) • X₂).PosDef := by
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    simpa [hb'] using h₂
  · exact (h₁.smul (Complex.zero_lt_real.2 ha')).add_posSemidef
      (h₂.posSemidef.smul (Complex.zero_le_real.2 hb))

/-! ## Lieb's theorem -/

/-- **Lieb's theorem** for `A = e^M = a e^{M₁} + b e^{M₂}` with `a, b ≥ 0`, `a + b = 1`:
`a tr e^{H + M₁} + b tr e^{H + M₂} ≤ tr e^{H + M}`. -/
theorem lieb_exp {H M M₁ M₂ : Matrix n n ℂ} (hH : H.IsHermitian) (hM : M.IsHermitian)
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1)
    (h : NormedSpace.exp M = (a : ℂ) • NormedSpace.exp M₁ + (b : ℂ) • NormedSpace.exp M₂) :
    a * trExp (H + M₁) + b * trExp (H + M₂) ≤ trExp (H + M) := by
  obtain ⟨P, hP, hX⟩ := exists_exp_eq
    (posDef_combo (posDef_exp (hH.add hM₁)) (posDef_exp (hH.add hM₂)) ha hb hab)
  have hconv := relEnt_jointly_convex hP (hH.add hM₁) (hH.add hM₂) hM hM₁ hM₂ ha hb hX h
  have hklein := relEnt_nonneg hP (hH.add hM)
  have e₁ : relEnt (H + M₁) M₁ =
      ip (NormedSpace.exp (H + M₁)) H - trExp (H + M₁) + trExp M₁ := by
    rw [relEnt, add_sub_cancel_right]
  have e₂ : relEnt (H + M₂) M₂ =
      ip (NormedSpace.exp (H + M₂)) H - trExp (H + M₂) + trExp M₂ := by
    rw [relEnt, add_sub_cancel_right]
  have e₃ : ip (NormedSpace.exp P) (P - M) =
      ip (NormedSpace.exp P) (P - (H + M)) + ip (NormedSpace.exp P) H := by
    rw [ip_comm, ip_comm _ (P - (H + M)), ip_comm _ H, ← ip_add]
    congr 1
    abel
  have e₄ : ip (NormedSpace.exp P) H =
      a * ip (NormedSpace.exp (H + M₁)) H + b * ip (NormedSpace.exp (H + M₂)) H := by
    rw [hX, ip_add, ip_real_smul, ip_real_smul]
  have e₅ : trExp M = a * trExp M₁ + b * trExp M₂ := by
    simp only [trExp, h, trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  rw [e₁, e₂, relEnt, e₃, e₄, e₅] at hconv
  rw [relEnt] at hklein
  linarith

section CFC

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- **Lieb's theorem** (`Tro11` Theorem 1 = `Tro12` Theorem 3.2), as printed: for a fixed Hermitian `H`,
`A ↦ tr exp(H + log A)` is concave on the positive definite matrices. -/
theorem lieb {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef} (fun A => trExp (H + CFC.log A)) := by
  have hexp : ∀ A : Matrix n n ℂ, A.PosDef → NormedSpace.exp (CFC.log A) = A := fun A hA =>
    CFC.exp_log A (Matrix.isStrictlyPositive_iff_posDef.2 hA)
  have hlog : ∀ A : Matrix n n ℂ, (CFC.log A).IsHermitian := fun A => IsSelfAdjoint.log
  have hcomb : ∀ {A B : Matrix n n ℂ} {a b : ℝ}, a • A + b • B = (a : ℂ) • A + (b : ℂ) • B := by
    intro A B a b
    ext i j
    simp
  constructor
  · intro A hA B hB a b ha hb hab
    rw [Set.mem_ofPred_eq, hcomb]
    exact posDef_combo hA hB ha hb hab
  · intro A hA B hB a b ha hb hab
    have hAB : (a • A + b • B).PosDef := by
      rw [hcomb]
      exact posDef_combo hA hB ha hb hab
    refine lieb_exp hH (hlog _) (hlog A) (hlog B) ha hb hab ?_
    rw [hexp _ hAB, hexp A hA, hexp B hB, hcomb]

end CFC

end

end QAlgLib.MATCONC
