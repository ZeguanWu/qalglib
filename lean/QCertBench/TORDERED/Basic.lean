import QCertBench.TORDERED.Statement
import QCertBench.TORDERED.Linear

/-!
# TORDERED: the time-ordered exponential

For continuous `H`:
* `texp H s` is a time-ordered evolution from `s` (`isTOE_texp`), and every solution of `U' = HU`,
  `U(s) = I` on an interval `[a, b] ∋ s` equals it there (`eq_texp_of_solvesOn`); this is
  `ExistsUnique` (Knapp Thms 4.1, 4.2, 4.6(a); Teschl Thms 3.9–3.10), proved from `Linear`.
* The **adjoint evolution** `adj H s`, the solution of `Y' = −Y H`, `Y(s) = I`, is a two-sided
  inverse of `texp H s` (`adj_mul_texp`, `texp_mul_adj`): `(Y W)' = −Y H W + Y H W = 0`. Hence
  `texp H τ t = texp H s t · adj H s τ` (`texp_eq`), by uniqueness. This gives CSTWZ (8) and the
  reversed interval (`multiplicative`; Teschl (3.88)–(3.89)) and the continuity of
  `τ ↦ texp H τ t`.
* For constant `H(τ) = A`, `texp (fun _ => A) s t = e^{(t − s)A}` (`constantCase`; Teschl (3.6)).
-/

namespace QCertBench.TORDERED

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℝ → Matrix ι ι ℂ}

/-- Left multiplication by `H t`, as a continuous `ℝ`-linear map. -/
noncomputable def leftMul (H : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) (H t)

/-- Right multiplication by `H t`, as a continuous `ℝ`-linear map. -/
noncomputable def rightMul (H : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip (H t)

theorem leftMul_apply (H : ℝ → Matrix ι ι ℂ) (t : ℝ) (X : Matrix ι ι ℂ) :
    leftMul H t X = H t * X := rfl

theorem rightMul_apply (H : ℝ → Matrix ι ι ℂ) (t : ℝ) (X : Matrix ι ι ℂ) :
    rightMul H t X = X * H t := rfl

theorem continuous_leftMul (hH : Continuous H) : Continuous (leftMul H) :=
  (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).continuous.comp hH

theorem continuous_rightMul (hH : Continuous H) : Continuous (rightMul H) :=
  (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip.continuous.comp hH

/-! ### Existence and uniqueness -/

theorem exists_isTOE (hH : Continuous H) (s : ℝ) : ∃ U, IsTOE H s U := by
  obtain ⟨U, hU0, hU⟩ := Linear.exists_global (continuous_leftMul hH) s 1
  exact ⟨U, hU0, hU⟩

theorem isTOE_texp (hH : Continuous H) (s : ℝ) : IsTOE H s (texp H s) :=
  Classical.epsilon_spec (exists_isTOE hH s)

theorem texp_self (hH : Continuous H) (s : ℝ) : texp H s s = 1 :=
  (isTOE_texp hH s).1

theorem hasDerivAt_texp (hH : Continuous H) (s t : ℝ) :
    HasDerivAt (texp H s) (H t * texp H s t) t :=
  (isTOE_texp hH s).2 t

theorem continuous_texp (hH : Continuous H) (s : ℝ) : Continuous (texp H s) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_texp hH s t).continuousAt

theorem solWithin_of_solvesOn {a b : ℝ} {U : ℝ → Matrix ι ι ℂ} (h : SolvesOn a b H 0 U) :
    Linear.SolWithin (leftMul H) a b U := by
  intro t ht
  simpa [leftMul_apply] using h t ht

theorem solWithin_of_hasDerivAt {a b : ℝ} {U : ℝ → Matrix ι ι ℂ}
    (h : ∀ t, HasDerivAt U (H t * U t) t) : Linear.SolWithin (leftMul H) a b U :=
  fun t _ => (h t).hasDerivWithinAt

/-- **Uniqueness** on an interval `[a, b] ∋ s`. -/
theorem eq_texp_of_solvesOn (hH : Continuous H) {a b s : ℝ} (hs : s ∈ Icc a b)
    {U : ℝ → Matrix ι ι ℂ} (hU0 : U s = 1) (hU : SolvesOn a b H 0 U) :
    ∀ t ∈ Icc a b, U t = texp H s t :=
  fun _ ht => Linear.eqOn_of_solWithin (continuous_leftMul hH) hs (solWithin_of_solvesOn hU)
    (solWithin_of_hasDerivAt (hasDerivAt_texp hH s)) (hU0.trans (texp_self hH s).symm) ht

/-- **Uniqueness** on `ℝ`. -/
theorem eq_texp_of_isTOE (hH : Continuous H) {s : ℝ} {U : ℝ → Matrix ι ι ℂ} (hU : IsTOE H s U)
    (t : ℝ) : U t = texp H s t :=
  Linear.eqOn_of_solWithin (continuous_leftMul hH) (⟨min_le_left s t, le_max_left s t⟩)
    (solWithin_of_hasDerivAt hU.2) (solWithin_of_hasDerivAt (hasDerivAt_texp hH s))
    (hU.1.trans (texp_self hH s).symm) ⟨min_le_right s t, le_max_right s t⟩

theorem existsUnique : ExistsUnique ι :=
  fun _ hH s => ⟨isTOE_texp hH s, fun _ _ _ hs hU0 hU => eq_texp_of_solvesOn hH hs hU0 hU⟩

/-! ### The adjoint evolution and the inverse -/

/-- The adjoint evolution: the solution of `Y' = −Y H`, `Y(s) = I` (chosen; it exists for
continuous `H`, `adj_spec`). -/
noncomputable def adj (H : ℝ → Matrix ι ι ℂ) (s : ℝ) : ℝ → Matrix ι ι ℂ :=
  Classical.epsilon fun Y : ℝ → Matrix ι ι ℂ => Y s = 1 ∧ ∀ t, HasDerivAt Y (-(Y t * H t)) t

theorem adj_spec (hH : Continuous H) (s : ℝ) :
    adj H s s = 1 ∧ ∀ t, HasDerivAt (adj H s) (-(adj H s t * H t)) t := by
  obtain ⟨Y, hY0, hY⟩ := Linear.exists_global (continuous_rightMul hH.neg) s 1
  exact Classical.epsilon_spec
    (p := fun Y : ℝ → Matrix ι ι ℂ => Y s = 1 ∧ ∀ t, HasDerivAt Y (-(Y t * H t)) t)
    ⟨Y, hY0, fun t => by simpa [rightMul_apply, Matrix.mul_neg] using hY t⟩

theorem continuous_adj (hH : Continuous H) (s : ℝ) : Continuous (adj H s) :=
  continuous_iff_continuousAt.2 fun t => ((adj_spec hH s).2 t).continuousAt

/-- A function on `ℝ` with derivative `0` everywhere is constant. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → Matrix ι ι ℂ} (hf : ∀ u, HasDerivAt f 0 u) (x y : ℝ) :
    f x = f y :=
  is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt) (fun u => (hf u).deriv) x y

theorem adj_mul_texp (hH : Continuous H) (s t : ℝ) : adj H s t * texp H s t = 1 := by
  have hd : ∀ u, HasDerivAt (fun u => adj H s u * texp H s u) 0 u := by
    intro u
    have h := ((adj_spec hH s).2 u).fun_mul (hasDerivAt_texp hH s u)
    convert h using 1
    rw [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  rw [eq_of_hasDerivAt_zero hd t s, (adj_spec hH s).1, texp_self hH s, Matrix.one_mul]

theorem texp_mul_adj (hH : Continuous H) (s t : ℝ) : texp H s t * adj H s t = 1 :=
  mul_eq_one_comm.1 (adj_mul_texp hH s t)

theorem isUnit_texp (hH : Continuous H) (s t : ℝ) : IsUnit (texp H s t) :=
  ⟨⟨texp H s t, adj H s t, texp_mul_adj hH s t, adj_mul_texp hH s t⟩, rfl⟩

/-- `exp_T(∫_τ^t H) = exp_T(∫_s^t H) · Y_s(τ)`, by uniqueness from `τ`. -/
theorem texp_eq (hH : Continuous H) (s τ t : ℝ) : texp H τ t = texp H s t * adj H s τ := by
  have hU : IsTOE H τ (fun t => texp H s t * adj H s τ) := by
    refine ⟨texp_mul_adj hH s τ, fun t => ?_⟩
    simpa [Matrix.mul_assoc] using (hasDerivAt_texp hH s t).mul_const (adj H s τ)
  exact (eq_texp_of_isTOE hH hU t).symm

/-- **CSTWZ (8) and the reversed interval** (Teschl (3.88)–(3.89)). -/
theorem multiplicative : Multiplicative ι := by
  intro H hH t₁ t₂ t₃
  rw [texp_eq hH 0 t₁ t₃, texp_eq hH 0 t₂ t₃, texp_eq hH 0 t₁ t₂, texp_eq hH 0 t₂ t₁]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adj H 0 t₂), adj_mul_texp hH, Matrix.one_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adj H 0 t₂), adj_mul_texp hH, Matrix.one_mul,
      texp_mul_adj hH]

/-- **The constant case** (Teschl (3.6) and the example after Thm 3.10). -/
theorem constantCase : ConstantCase ι := by
  intro A s t
  have hU : IsTOE (fun _ => A) s (fun t => NormedSpace.exp ((t - s) • A)) := by
    refine ⟨by simp, fun t => ?_⟩
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (t - s)).scomp t
      ((hasDerivAt_id t).sub_const s)
    simpa [Function.comp_def] using h
  exact (eq_texp_of_isTOE continuous_const hU t).symm

end QCertBench.TORDERED
