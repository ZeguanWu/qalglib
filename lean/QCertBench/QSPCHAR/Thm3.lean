import QCertBench.QSPCHAR.Basic

/-!
# QSPCHAR: GSLW Theorem 3

GSLW (arXiv:1806.01838v1) Theorem 3, pp. 8–9, by GSLW's induction on `k`.

* (iii) is the polynomial identity `P P* + (1 − x²) Q Q* = 1` (`props_iff_good`), as GSLW's (5).
* Multiplying (3) on the right by `W(x) e^{iφσ_z}` replaces `(P, Q)` by `(stepP φ P Q, stepQ φ P Q)`
  (`qspMat_mul`), GSLW's (4), and keeps `P P* + (1 − x²) Q Q*` (`unitExpr_step`).
* "⟹" (`exists_good`): induction on `k`, adding one factor at a time.
* "⟸" (`exists_phi`): GSLW's (6)–(8) peel one factor off. The phase is chosen with
  `p_{k+1} = e^{2iφ} q_k` at the top possible index (`p = c q` with `|c| = 1` and
  `e^{2iφ} = c` below); when `deg P < k + 1` any `|c| = 1` works, which also covers GSLW's special
  case `deg P = 0` for `k ≥ 1`.
-/

namespace QCertBench.QSPCHAR

open Polynomial Complex Set

/-- `P P* + (1 − x²) Q Q*`, the polynomial in GSLW's (5). -/
noncomputable def unitExpr (P Q : ℂ[X]) : ℂ[X] :=
  P * conjPoly P + (1 - X ^ 2) * (Q * conjPoly Q)

/-- (i)–(ii) as `Sh`, and (iii) as the polynomial identity (5). -/
def Good (k : ℕ) (P Q : ℂ[X]) : Prop :=
  Sh (k : ℤ) P ∧ Sh ((k : ℤ) - 1) Q ∧ unitExpr P Q = 1

theorem eval_unitExpr_ofReal (P Q : ℂ[X]) (x : ℝ) :
    (unitExpr P Q).eval (x : ℂ) =
      ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [unitExpr, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
    mul_conjPoly_eval_ofReal]
  push_cast
  ring

/-- Two complex polynomials that agree on `(−1, 1)` are equal (GSLW's footnote 2). -/
theorem eq_of_eqOn_Ioo {P P' : ℂ[X]} (h : ∀ x ∈ Ioo (-1 : ℝ) 1, P.eval (x : ℂ) = P'.eval (x : ℂ)) :
    P = P' := by
  apply eq_of_infinite_eval_eq
  have hinf : ((fun x : ℝ => (x : ℂ)) '' Ioo (-1 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite (by norm_num)).image (fun a _ b _ hab => Complex.ofReal_injective hab)
  refine hinf.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem props_iff_good (k : ℕ) (P Q : ℂ[X]) : Props k P Q ↔ Good k P Q := by
  unfold Props Good
  rw [sh_iff, sh_sub_one_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    refine ⟨⟨h1, h3⟩, ⟨h2, h4⟩, ?_⟩
    apply eq_of_eqOn_Ioo
    intro x hx
    rw [eval_unitExpr_ofReal, h5 x (Ioo_subset_Icc_self hx), eval_one, Complex.ofReal_one]
  · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩
    refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, fun x _ => ?_⟩
    have := eval_unitExpr_ofReal P Q x
    rw [h5, eval_one] at this
    exact_mod_cast this.symm

/-! ### One factor `W(x) e^{iφσ_z}` -/

theorem exp_mul_exp_neg (φ : ℝ) : exp (φ * I) * exp (-(φ * I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem conj_exp_phase (φ : ℝ) : (starRingEnd ℂ) (exp (φ * I)) = exp (-(φ * I)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem conj_exp_neg_phase (φ : ℝ) : (starRingEnd ℂ) (exp (-(φ * I))) = exp (φ * I) := by
  rw [← conj_exp_phase, Complex.conj_conj]

/-- GSLW (4): the new `P`. -/
noncomputable def stepP (φ : ℝ) (P Q : ℂ[X]) : ℂ[X] :=
  C (exp (φ * I)) * (X * P + (X ^ 2 - 1) * Q)

/-- GSLW (4): the new `Q`. -/
noncomputable def stepQ (φ : ℝ) (P Q : ℂ[X]) : ℂ[X] :=
  C (exp (-(φ * I))) * (X * Q + P)

theorem unitExpr_step (φ : ℝ) (P Q : ℂ[X]) :
    unitExpr (stepP φ P Q) (stepQ φ P Q) = unitExpr P Q := by
  have hc : C (exp (φ * I)) * C (exp (-(φ * I))) = (1 : ℂ[X]) := by
    rw [← C_mul, exp_mul_exp_neg, C_1]
  simp only [unitExpr, stepP, stepQ, conjPoly_mul, conjPoly_add, conjPoly_sub, conjPoly_C,
    conjPoly_X, conjPoly_pow, conjPoly_one, conj_exp_phase, conj_exp_neg_phase]
  linear_combination (P * conjPoly P + (1 - X ^ 2) * (Q * conjPoly Q)) * hc

theorem qspMat_mul (P Q : ℂ[X]) (φ : ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    qspMat P Q x * (W x * phase φ) = qspMat (stepP φ P Q) (stepQ φ P Q) x := by
  have hs : ((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspMat, W, phase, stepP, stepQ, Matrix.mul_apply, Fin.sum_univ_two,
      eval_conjPoly_ofReal, conj_exp_phase, conj_exp_neg_phase] <;>
    first
    | ring1
    | linear_combination (-(Q.eval (x : ℂ) * exp (φ * I))) * hs +
        (Q.eval (x : ℂ) * exp (φ * I) * ((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-((starRingEnd ℂ) (Q.eval (x : ℂ)) * exp (-(φ * I)))) * hs +
        ((starRingEnd ℂ) (Q.eval (x : ℂ)) * exp (-(φ * I)) * ((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2) *
          Complex.I_sq

theorem qspProd_snoc {k : ℕ} (Φ : Fin (k + 1) → ℝ) (φ : ℝ) (x : ℝ) :
    qspProd (Fin.snoc Φ φ : Fin (k + 1 + 1) → ℝ) x = qspProd Φ x * (W x * phase φ) := by
  have h0 : (Fin.snoc Φ φ : Fin (k + 1 + 1) → ℝ) 0 = Φ 0 := by
    simp
  have hj : ∀ j : Fin k, (Fin.snoc Φ φ : Fin (k + 1 + 1) → ℝ) (Fin.castSucc j).succ = Φ j.succ := by
    intro j
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
  have hl : (Fin.snoc Φ φ : Fin (k + 1 + 1) → ℝ) (Fin.last k).succ = φ := by
    rw [Fin.succ_last, Fin.snoc_last]
  rw [qspProd, qspProd, List.ofFn_succ', List.prod_concat, h0, hl]
  simp only [hj]
  rw [mul_assoc]

/-! ### "⟹" -/

theorem exists_good : ∀ (k : ℕ) (Φ : Fin (k + 1) → ℝ),
    ∃ P Q : ℂ[X], Good k P Q ∧ ∀ x ∈ Icc (-1 : ℝ) 1, qspProd Φ x = qspMat P Q x
  | 0, Φ => by
    refine ⟨C (exp (Φ 0 * I)), 0, ⟨(sh_C _).congr (by simp), Sh.zero _, ?_⟩, fun x _ => ?_⟩
    · simp [unitExpr, ← C_mul, conj_exp_phase, exp_mul_exp_neg]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qspProd, phase, qspMat, conj_exp_phase]
  | k + 1, Φ => by
    obtain ⟨P, Q, ⟨hP, hQ, hU⟩, hM⟩ := exists_good k (Fin.init Φ)
    refine ⟨stepP (Φ (Fin.last (k + 1))) P Q, stepQ (Φ (Fin.last (k + 1))) P Q,
      ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
    · have h1 : Sh ((k : ℤ) + 1) (X * P) := hP.X_mul
      have h2 : Sh ((k : ℤ) + 1) ((X ^ 2 - 1) * Q) := (sh_X_sq_sub_one.mul hQ).congr (by ring)
      exact ((h1.add h2).C_mul _).congr (by push_cast; ring)
    · have h1 : Sh (k : ℤ) (X * Q) := hQ.X_mul.congr (by ring)
      exact ((h1.add hP).C_mul _).congr (by push_cast; ring)
    · rw [unitExpr_step, hU]
    · have hΦ : qspProd Φ x = qspProd (Fin.snoc (Fin.init Φ) (Φ (Fin.last (k + 1))) :
          Fin (k + 1 + 1) → ℝ) x := by
        rw [Fin.snoc_init_self]
      rw [hΦ, qspProd_snoc, hM x hx, qspMat_mul P Q _ hx]

/-! ### "⟸" -/

/-- The coefficient of `x^{2k+2}` in (5): `|p_{k+1}|² = |q_k|²`. -/
theorem top_coeff {k : ℕ} {P Q : ℂ[X]} (hP : Sh ((k + 1 : ℕ) : ℤ) P) (hQ : Sh (k : ℤ) Q)
    (hU : unitExpr P Q = 1) :
    P.coeff (k + 1) * (starRingEnd ℂ) (P.coeff (k + 1)) =
      Q.coeff k * (starRingEnd ℂ) (Q.coeff k) := by
  have hPd : P.natDegree ≤ k + 1 := hP.natDegree_le
  have hQd : Q.natDegree ≤ k := hQ.natDegree_le
  have hPd' : (conjPoly P).natDegree ≤ k + 1 := (natDegree_map_le).trans hPd
  have hQd' : (conjPoly Q).natDegree ≤ k := (natDegree_map_le).trans hQd
  have hR : (Q * conjPoly Q).natDegree ≤ k + k := natDegree_mul_le.trans (add_le_add hQd hQd')
  have h := congrArg (fun p => p.coeff (k + 1 + (k + 1))) hU
  have h2 : 2 ≤ k + 1 + (k + 1) := by omega
  have h0 : k + 1 + (k + 1) ≠ 0 := by omega
  simp only [unitExpr, coeff_add, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', coeff_one,
    h2, h0, ↓reduceIte] at h
  rw [coeff_mul_add_eq_of_natDegree_le hPd hPd',
    coeff_eq_zero_of_natDegree_lt (by omega : (Q * conjPoly Q).natDegree < k + 1 + (k + 1)),
    show k + 1 + (k + 1) - 2 = k + k by omega,
    coeff_mul_add_eq_of_natDegree_le hQd hQd'] at h
  simp only [conjPoly, coeff_map] at h
  linear_combination h

theorem exists_phi : ∀ (k : ℕ) (P Q : ℂ[X]), Good k P Q →
    ∃ Φ : Fin (k + 1) → ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, qspProd Φ x = qspMat P Q x
  | 0, P, Q, ⟨hP, hQ, hU⟩ => by
    have hQ0 : Q = 0 := hQ.eq_zero (by norm_num)
    have hP0 : P = C (P.coeff 0) := eq_C_of_natDegree_le_zero (hP.natDegree_le)
    set c := P.coeff 0
    have hc : c * (starRingEnd ℂ) c = 1 := by
      rw [hP0, hQ0] at hU
      simp only [unitExpr, conjPoly_C, conjPoly_zero, mul_zero, add_zero] at hU
      rw [← C_mul, ← C_1] at hU
      exact C_inj.mp hU
    have hn : ‖c‖ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
      have h2 : ‖c‖ ^ 2 = 1 := by exact_mod_cast hc
      nlinarith [norm_nonneg c]
    have hce : exp (arg c * I) = c := by
      have := Complex.norm_mul_exp_arg_mul_I c
      rwa [hn, Complex.ofReal_one, one_mul] at this
    have hce' : exp (-(arg c * I)) = (starRingEnd ℂ) c := by
      rw [← conj_exp_phase, hce]
    refine ⟨fun _ => arg c, fun x _ => ?_⟩
    rw [hP0, hQ0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qspProd, phase, qspMat, hce, hce']
  | k + 1, P, Q, ⟨hP, hQ, hU⟩ => by
    have hQ' : Sh (k : ℤ) Q := hQ.congr (by push_cast; ring)
    set p := P.coeff (k + 1)
    set q := Q.coeff k
    have hpq := top_coeff hP hQ' hU
    have hnorm : ‖p‖ = ‖q‖ := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq] at hpq
      have h2 : ‖p‖ ^ 2 = ‖q‖ ^ 2 := by exact_mod_cast hpq
      nlinarith [norm_nonneg p, norm_nonneg q]
    set c : ℂ := if q = 0 then 1 else p / q
    have hcn : ‖c‖ = 1 := by
      by_cases hq : q = 0
      · simp [c, hq]
      · simp only [c, hq, ↓reduceIte, norm_div, hnorm]
        exact div_self (norm_ne_zero_iff.mpr hq)
    have hcp : p = c * q := by
      by_cases hq : q = 0
      · have : ‖p‖ = 0 := by rw [hnorm, hq, norm_zero]
        simp [c, hq, norm_eq_zero.mp this]
      · simp only [c, hq, ↓reduceIte]
        exact (div_mul_cancel₀ p hq).symm
    set φ : ℝ := arg c / 2
    set e := exp (φ * I)
    set e' := exp (-(φ * I))
    have hee : e * e' = 1 := exp_mul_exp_neg φ
    have he2 : e * e = c := by
      have := Complex.norm_mul_exp_arg_mul_I c
      rw [hcn, Complex.ofReal_one, one_mul] at this
      rw [← Complex.exp_add, ← this]
      congr 1
      simp only [φ]
      push_cast
      ring
    have hC : C e * C e' = (1 : ℂ[X]) := by rw [← C_mul, hee, C_1]
    set Pt := C e' * (X * P) + C e * ((1 - X ^ 2) * Q)
    set Qt := C e * (X * Q) - C e' * P
    have hstepP : stepP φ Pt Qt = P := by
      simp only [stepP, Pt, Qt]
      linear_combination P * hC
    have hstepQ : stepQ φ Pt Qt = Q := by
      simp only [stepQ, Pt, Qt]
      linear_combination Q * hC
    have hQd : Q.natDegree ≤ k := hQ'.natDegree_le
    have hcp' : P.coeff (k + 1) = e * e * Q.coeff k := by rw [he2]; exact hcp
    have h2le : 2 ≤ k + 1 + 1 := by omega
    have hGood : Good k Pt Qt := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 : Sh ((k + 1 + 1 : ℕ) : ℤ) (C e' * (X * P)) :=
          (hP.X_mul.C_mul _).congr (by push_cast; ring)
        have h2 : Sh ((k + 1 + 1 : ℕ) : ℤ) (C e * ((1 - X ^ 2) * Q)) :=
          ((sh_one_sub_X_sq.mul hQ).C_mul _).congr (by push_cast; ring)
        have hc : Pt.coeff (k + 1 + 1) = 0 := by
          simp only [Pt, coeff_add, coeff_C_mul, coeff_X_mul, sub_mul, one_mul, coeff_sub,
            coeff_X_pow_mul', h2le, ↓reduceIte, show k + 1 + 1 - 2 = k by omega,
            coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k + 1 + 1)]
          rw [hcp']
          linear_combination (e * Q.coeff k) * hee
        exact ((h1.add h2).drop hc).congr (by push_cast; ring)
      · have h1 : Sh ((k + 1 : ℕ) : ℤ) (C e * (X * Q)) :=
          (hQ.X_mul.C_mul _).congr (by push_cast; ring)
        have h2 : Sh ((k + 1 : ℕ) : ℤ) (C e' * P) := hP.C_mul _
        have hc : Qt.coeff (k + 1) = 0 := by
          simp only [Qt, coeff_sub, coeff_C_mul, coeff_X_mul]
          rw [hcp']
          linear_combination (-(e * Q.coeff k)) * hee
        exact ((h1.sub h2).drop hc).congr (by push_cast; ring)
      · have := unitExpr_step φ Pt Qt
        rw [hstepP, hstepQ] at this
        rw [← this, hU]
    obtain ⟨Φ, hΦ⟩ := exists_phi k Pt Qt hGood
    refine ⟨Fin.snoc Φ φ, fun x hx => ?_⟩
    rw [qspProd_snoc, hΦ x hx, qspMat_mul _ _ _ hx, hstepP, hstepQ]

/-! ### Theorem 3 -/

theorem theorem3 : Theorem3 := by
  intro k P Q
  rw [props_iff_good]
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨P', Q', hG, hM⟩ := exists_good k Φ
    have hE : ∀ x ∈ Ioo (-1 : ℝ) 1, qspMat P Q x = qspMat P' Q' x := fun x hx =>
      (hΦ x (Ioo_subset_Icc_self hx)).symm.trans (hM x (Ioo_subset_Icc_self hx))
    have hPP : P = P' := eq_of_eqOn_Ioo fun x hx => by
      have := congrFun (congrFun (hE x hx) 0) 0
      simpa [qspMat] using this
    have hQQ : Q = Q' := eq_of_eqOn_Ioo fun x hx => by
      have := congrFun (congrFun (hE x hx) 0) 1
      have hs : ((√(1 - x ^ 2) : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne'
      simp only [qspMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at this
      exact mul_left_cancel₀ I_ne_zero (mul_right_cancel₀ hs this)
    rw [hPP, hQQ]
    exact hG
  · exact exists_phi k P Q

end QCertBench.QSPCHAR
