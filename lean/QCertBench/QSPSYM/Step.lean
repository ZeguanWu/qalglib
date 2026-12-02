import QCertBench.QSPSYM.Statement
import QCertBench.QSPCHAR.Thm3

/-!
# QSPSYM: the two-sided reduction (WDL22 Lemma 13)

WDL22 (arXiv:2110.04993v2) Lemma 13, p. 12: for `P ∈ ℂ[x]`, `Q ∈ ℝ[x]` with GSLW's (i)–(iii) at
degree `d ≥ 2` and `e^{2iφ} = p_d/q_{d−1}` (WDL22's (28), `q_{d−1}/p*_d`),
`W^{−1}e^{−iφZ} [[P, iQ√(1−x²)], [iQ√(1−x²), P*]] e^{−iφZ}W^{−1}` has the same form for a pair
`(symP φ P Q, symQ φ P Q)` of degree `d − 2` with `symQ` real. Derived here (rule 4):

* `phase_W_qspMat`: multiplying on the left by `e^{iφZ}W(x)` is the transpose of QSPCHAR's
  `qspMat_mul`, since `W`, `e^{iφZ}` are symmetric and `(qspMat P Q)ᵀ = qspMat P Q*`.
* `symP`, `symQ` are explicit; `sym_step_mat` is the matrix identity
  `e^{iφZ}W · qspMat(symP, symQ) · We^{iφZ} = qspMat(P, Q)` for real `Q` (`two_step_P`,
  `two_step_Q`: polynomial identities), and `unitExpr_sym` carries GSLW's (iii).
* `reduce`: the degree drop. The coefficients of `symP` at `x^{d+2}`, `x^d` and of `symQ` at
  `x^{d+1}`, `x^{d−1}` vanish by the `x^{2d}` (QSPCHAR's `top_coeff`) and `x^{2d−2}` (`second_coeff`)
  coefficients of `PP* + (1 − x²)QQ* = 1`.
* `top_rel`: `Q = (2x² − 1) symQ + x(symP + symP*)`, used for the leading coefficients.
-/

namespace QCertBench.QSPSYM

open Polynomial Complex Set QCertBench.QSPCHAR

noncomputable section

/-! ## Transposes -/

theorem W_transpose (x : ℝ) : (W x).transpose = W x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W]

theorem phase_transpose (φ : ℝ) : (phase φ).transpose = phase φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase]

theorem qspMat_transpose (P Q : ℂ[X]) (x : ℝ) : (qspMat P Q x).transpose = qspMat P (conjPoly Q) x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qspMat, conjPoly_conjPoly]

/-- Multiplying on the left by `e^{iφσ_z}W(x)`: the transpose of QSPCHAR's `qspMat_mul`. -/
theorem phase_W_qspMat (P Q : ℂ[X]) (φ : ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    phase φ * W x * qspMat P Q x =
      qspMat (stepP φ P (conjPoly Q)) (conjPoly (stepQ φ P (conjPoly Q))) x := by
  have h := congrArg Matrix.transpose (qspMat_mul P (conjPoly Q) φ hx)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, W_transpose, phase_transpose,
    qspMat_transpose, qspMat_transpose, conjPoly_conjPoly] at h
  exact h

/-! ## The reduced pair -/

/-- The reduced `P`: `e^{−2iφ}x²P + e^{2iφ}(x² − 1)P* − 2x(x² − 1)Q`. -/
def symP (φ : ℝ) (P Q : ℂ[X]) : ℂ[X] :=
  C (exp (-(φ * I))) * (C (exp (-(φ * I))) * (X ^ 2 * P)) +
    C (exp (φ * I)) * (C (exp (φ * I)) * ((X ^ 2 - 1) * conjPoly P)) -
    (X * (X ^ 2 - 1) * Q + X * (X ^ 2 - 1) * Q)

/-- The reduced `Q`: `(2x² − 1)Q − x(e^{−2iφ}P + e^{2iφ}P*)`. -/
def symQ (φ : ℝ) (P Q : ℂ[X]) : ℂ[X] :=
  (X ^ 2 + X ^ 2 - 1) * Q -
    X * (C (exp (-(φ * I))) * (C (exp (-(φ * I))) * P) +
      C (exp (φ * I)) * (C (exp (φ * I)) * conjPoly P))

theorem symQ_real (φ : ℝ) (P Q : ℂ[X]) (hQ : conjPoly Q = Q) :
    conjPoly (symQ φ P Q) = symQ φ P Q := by
  simp only [symQ, conjPoly_sub, conjPoly_mul, conjPoly_add, conjPoly_pow, conjPoly_X,
    conjPoly_one, conjPoly_C, conj_exp_phase, conj_exp_neg_phase, conjPoly_conjPoly, hQ]
  ring

theorem two_step_P (φ : ℝ) (P Q : ℂ[X]) (hQ : conjPoly Q = Q) :
    stepP φ (stepP φ (symP φ P Q) (symQ φ P Q)) (conjPoly (stepQ φ (symP φ P Q) (symQ φ P Q))) =
      P := by
  have hC : C (exp (φ * I)) * C (exp (-(φ * I))) = (1 : ℂ[X]) := by
    rw [← C_mul, exp_mul_exp_neg, C_1]
  simp only [stepP, stepQ, symP, symQ, conjPoly_sub, conjPoly_mul, conjPoly_add, conjPoly_pow,
    conjPoly_X, conjPoly_one, conjPoly_C, conj_exp_phase, conj_exp_neg_phase, conjPoly_conjPoly, hQ]
  linear_combination (C (exp (φ * I)) * C (exp (-(φ * I))) + 1) * P * hC

theorem two_step_Q (φ : ℝ) (P Q : ℂ[X]) (hQ : conjPoly Q = Q) :
    conjPoly (stepQ φ (stepP φ (symP φ P Q) (symQ φ P Q))
      (conjPoly (stepQ φ (symP φ P Q) (symQ φ P Q)))) = Q := by
  have hC : C (exp (φ * I)) * C (exp (-(φ * I))) = (1 : ℂ[X]) := by
    rw [← C_mul, exp_mul_exp_neg, C_1]
  simp only [stepP, stepQ, symP, symQ, conjPoly_sub, conjPoly_mul, conjPoly_add, conjPoly_pow,
    conjPoly_X, conjPoly_one, conjPoly_C, conj_exp_phase, conj_exp_neg_phase, conjPoly_conjPoly, hQ]
  linear_combination Q * hC

/-- `Q = (2x² − 1) symQ + x (symP + symP*)`. -/
theorem top_rel (φ : ℝ) (P Q : ℂ[X]) (hQ : conjPoly Q = Q) :
    Q = X ^ 2 * symQ φ P Q + X ^ 2 * symQ φ P Q - symQ φ P Q +
      X * (symP φ P Q + conjPoly (symP φ P Q)) := by
  simp only [symP, symQ, conjPoly_sub, conjPoly_mul, conjPoly_add, conjPoly_pow, conjPoly_X,
    conjPoly_one, conjPoly_C, conj_exp_phase, conj_exp_neg_phase, conjPoly_conjPoly, hQ]
  ring

/-- **WDL22 (29)**: `e^{iφZ}W(x) · qspMat(symP, symQ) · W(x)e^{iφZ} = qspMat(P, Q)` for real `Q`. -/
theorem sym_step_mat (φ : ℝ) (P Q : ℂ[X]) (hQ : conjPoly Q = Q) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    phase φ * W x * qspMat (symP φ P Q) (symQ φ P Q) x * (W x * phase φ) = qspMat P Q x := by
  rw [mul_assoc, qspMat_mul _ _ _ hx, phase_W_qspMat _ _ _ hx, two_step_P φ P Q hQ,
    two_step_Q φ P Q hQ]

theorem unitExpr_conj (P Q : ℂ[X]) : unitExpr P (conjPoly Q) = unitExpr P Q := by
  simp only [unitExpr, conjPoly_conjPoly]
  ring

theorem unitExpr_sym (φ : ℝ) (P Q : ℂ[X]) (hQ : conjPoly Q = Q) :
    unitExpr (symP φ P Q) (symQ φ P Q) = unitExpr P Q := by
  calc unitExpr (symP φ P Q) (symQ φ P Q)
      = unitExpr (stepP φ (symP φ P Q) (symQ φ P Q)) (stepQ φ (symP φ P Q) (symQ φ P Q)) :=
        (unitExpr_step _ _ _).symm
    _ = unitExpr (stepP φ (symP φ P Q) (symQ φ P Q))
          (conjPoly (stepQ φ (symP φ P Q) (symQ φ P Q))) := (unitExpr_conj _ _).symm
    _ = unitExpr (stepP φ (stepP φ (symP φ P Q) (symQ φ P Q))
            (conjPoly (stepQ φ (symP φ P Q) (symQ φ P Q))))
          (stepQ φ (stepP φ (symP φ P Q) (symQ φ P Q))
            (conjPoly (stepQ φ (symP φ P Q) (symQ φ P Q)))) := (unitExpr_step _ _ _).symm
    _ = unitExpr (stepP φ (stepP φ (symP φ P Q) (symQ φ P Q))
            (conjPoly (stepQ φ (symP φ P Q) (symQ φ P Q))))
          (conjPoly (stepQ φ (stepP φ (symP φ P Q) (symQ φ P Q))
            (conjPoly (stepQ φ (symP φ P Q) (symQ φ P Q))))) := (unitExpr_conj _ _).symm
    _ = unitExpr P Q := by rw [two_step_P φ P Q hQ, two_step_Q φ P Q hQ]

/-! ## Coefficients -/

theorem coeff_conjPoly (P : ℂ[X]) (n : ℕ) : (conjPoly P).coeff n = (starRingEnd ℂ) (P.coeff n) := by
  simp [conjPoly, coeff_map]

theorem Sh.coeff_eq_zero_of_lt {d : ℕ} {P : ℂ[X]} (h : Sh (d : ℤ) P) {n : ℕ} (hn : d < n) :
    P.coeff n = 0 := by
  by_contra hne
  have := (h n hne).1
  omega

/-- `(x³Q)` at `x^{d+2}` is `q_{d−1}` (`0` when `d = 0`, by parity). -/
theorem coeff_X3_low {d : ℕ} {Q : ℂ[X]} (hQ : Sh ((d + 1 : ℕ) : ℤ) Q) :
    (X ^ 3 * Q).coeff (d + 2) = Q.coeff (d - 1) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · congr 1 <;> omega
  · have hd : d = 0 := by omega
    subst hd
    show (0 : ℂ) = Q.coeff 0
    by_contra hne
    have := (hQ 0 (fun e => hne e.symm)).2
    simp at this

/-- `(x²Q)` at `x^{d+1}` is `q_{d−1}` (`0` when `d = 0`, by parity). -/
theorem coeff_X2_low {d : ℕ} {Q : ℂ[X]} (hQ : Sh ((d + 1 : ℕ) : ℤ) Q) :
    (X ^ 2 * Q).coeff (d + 1) = Q.coeff (d - 1) := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · congr 1 <;> omega
  · have hd : d = 0 := by omega
    subst hd
    show (0 : ℂ) = Q.coeff 0
    by_contra hne
    have := (hQ 0 (fun e => hne e.symm)).2
    simp at this

/-- The two highest possibly nonzero terms of a product: `(AB)_{a+b+2} = A_{a+2}B_b + A_aB_{b+2}`
for `A, B` of degree and parity `a + 2`, `b + 2`. -/
theorem coeff_mul_two {A B : ℂ[X]} {a b : ℕ} (hA : Sh ((a + 2 : ℕ) : ℤ) A)
    (hB : Sh ((b + 2 : ℕ) : ℤ) B) :
    (A * B).coeff (a + b + 2) = A.coeff (a + 2) * B.coeff b + A.coeff a * B.coeff (b + 2) := by
  rw [coeff_mul]
  rw [Finset.sum_eq_add (a + 2, b) (a, b + 2)]
  · intro h
    have := congrArg Prod.fst h
    simp at this
  · rintro ⟨i, j⟩ hij ⟨h1, h2⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_contra hne
    have hi : A.coeff i ≠ 0 := fun h => hne (by simp [h])
    have hj : B.coeff j ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨hi1, ⟨r, hr⟩⟩ := hA i hi
    obtain ⟨hj1, ⟨s, hs⟩⟩ := hB j hj
    simp only [ne_eq, Prod.mk.injEq] at h1 h2
    push_cast at hi1 hj1 hr hs
    have hij' : (i : ℤ) + j = a + b + 2 := by exact_mod_cast hij
    omega
  · intro h
    exact (h (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega)).elim
  · intro h
    exact (h (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega)).elim

/-- The `x^{2d+2}` coefficient of `PP* + (1 − x²)QQ* = 1` at degree `d + 2`. -/
theorem second_coeff {d : ℕ} {P Q : ℂ[X]} (hP : Sh ((d + 2 : ℕ) : ℤ) P)
    (hQ : Sh ((d + 1 : ℕ) : ℤ) Q) (hU : unitExpr P Q = 1) :
    P.coeff (d + 2) * (starRingEnd ℂ) (P.coeff d) + P.coeff d * (starRingEnd ℂ) (P.coeff (d + 2)) +
      Q.coeff (d + 1) * (starRingEnd ℂ) (Q.coeff (d + 1)) -
      (Q.coeff (d + 1) * (starRingEnd ℂ) (Q.coeff (d - 1)) +
        Q.coeff (d - 1) * (starRingEnd ℂ) (Q.coeff (d + 1))) = 0 := by
  have h := congrArg (fun p => p.coeff (d + d + 2)) hU
  have hQd : Q.natDegree ≤ d + 1 := hQ.natDegree_le
  have hQd' : (conjPoly Q).natDegree ≤ d + 1 := (natDegree_map_le).trans hQd
  have hPP := coeff_mul_two (a := d) (b := d) hP hP.conjPoly
  have hQQ : (Q * conjPoly Q).coeff (d + d + 2) = Q.coeff (d + 1) * (conjPoly Q).coeff (d + 1) := by
    rw [show d + d + 2 = (d + 1) + (d + 1) by omega]
    exact coeff_mul_add_eq_of_natDegree_le hQd hQd'
  have hQQ2 : (Q * conjPoly Q).coeff (d + d) =
      Q.coeff (d + 1) * (conjPoly Q).coeff (d - 1) + Q.coeff (d - 1) * (conjPoly Q).coeff (d + 1) := by
    rcases d with _ | e
    · have h0 : Q.coeff 0 = 0 := by
        by_contra hne
        have := (hQ 0 hne).2
        simp at this
      simp [mul_coeff_zero, h0, coeff_conjPoly]
    · have hQ2 : Sh ((e + 2 : ℕ) : ℤ) Q := hQ.congr (by push_cast; ring)
      have := coeff_mul_two (a := e) (b := e) hQ2 hQ2.conjPoly
      rw [show e + 1 + (e + 1) = e + e + 2 by omega, this, show e + 1 + 1 = e + 2 by omega,
        show e + 1 - 1 = e by omega]
  simp only [unitExpr, coeff_add, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul',
    show 2 ≤ d + d + 2 by omega, ↓reduceIte, show d + d + 2 - 2 = d + d by omega, coeff_one,
    show d + d + 2 ≠ 0 by omega] at h
  rw [hPP, hQQ, hQQ2] at h
  simp only [coeff_conjPoly] at h
  linear_combination h

/-! ## The degree drop -/

theorem symP_eq (φ : ℝ) (P Q : ℂ[X]) :
    symP φ P Q = C (exp (-(φ * I))) * (C (exp (-(φ * I))) * (X ^ 2 * P)) +
      C (exp (φ * I)) * (C (exp (φ * I)) * (X ^ 2 * conjPoly P)) -
      C (exp (φ * I)) * (C (exp (φ * I)) * conjPoly P) - (X ^ 3 * Q + X ^ 3 * Q) +
      (X ^ 1 * Q + X ^ 1 * Q) := by
  unfold symP
  ring

theorem symQ_eq (φ : ℝ) (P Q : ℂ[X]) :
    symQ φ P Q = X ^ 2 * Q + X ^ 2 * Q - Q -
      (X ^ 1 * (C (exp (-(φ * I))) * (C (exp (-(φ * I))) * P)) +
        X ^ 1 * (C (exp (φ * I)) * (C (exp (φ * I)) * conjPoly P))) := by
  unfold symQ
  ring

theorem sh_symP (φ : ℝ) {d : ℕ} {P Q : ℂ[X]} (hP : Sh ((d + 2 : ℕ) : ℤ) P)
    (hQ : Sh ((d + 1 : ℕ) : ℤ) Q) : Sh ((d + 4 : ℕ) : ℤ) (symP φ P Q) := by
  have h1 : Sh ((d + 4 : ℕ) : ℤ) (C (exp (-(φ * I))) * (C (exp (-(φ * I))) * (X ^ 2 * P))) :=
    ((((sh_X_pow 2).mul hP).C_mul _).C_mul _).congr (by push_cast; ring)
  have h2 : Sh ((d + 4 : ℕ) : ℤ)
      (C (exp (φ * I)) * (C (exp (φ * I)) * ((X ^ 2 - 1) * conjPoly P))) :=
    (((sh_X_sq_sub_one.mul hP.conjPoly).C_mul _).C_mul _).congr (by push_cast; ring)
  have h3 : Sh ((d + 4 : ℕ) : ℤ) (X * (X ^ 2 - 1) * Q) :=
    ((sh_X.mul sh_X_sq_sub_one).mul hQ).congr (by push_cast; ring)
  exact (h1.add h2).sub (h3.add h3)

theorem sh_symQ (φ : ℝ) {d : ℕ} {P Q : ℂ[X]} (hP : Sh ((d + 2 : ℕ) : ℤ) P)
    (hQ : Sh ((d + 1 : ℕ) : ℤ) Q) : Sh ((d + 3 : ℕ) : ℤ) (symQ φ P Q) := by
  have h2 : Sh (2 : ℤ) (X ^ 2 + X ^ 2 - 1 : ℂ[X]) :=
    ((sh_X_pow 2).add (sh_X_pow 2)).sub (sh_one.add_two.congr (by norm_num))
  have h1 : Sh ((d + 3 : ℕ) : ℤ) ((X ^ 2 + X ^ 2 - 1) * Q) :=
    (h2.mul hQ).congr (by push_cast; ring)
  have h3 : Sh ((d + 3 : ℕ) : ℤ) (X * (C (exp (-(φ * I))) * (C (exp (-(φ * I))) * P) +
      C (exp (φ * I)) * (C (exp (φ * I)) * conjPoly P))) :=
    (sh_X.mul (((hP.C_mul _).C_mul _).add ((hP.conjPoly.C_mul _).C_mul _))).congr
      (by push_cast; ring)
  exact h1.sub h3

/-- **WDL22 Lemma 13** (degree drop): with `e^{2iφ} = p_{d+2}/q_{d+1}`, the reduced pair satisfies
GSLW's (i)–(iii) at degree `d`. -/
theorem reduce {d : ℕ} {P Q : ℂ[X]} (hG : Good (d + 2) P Q) (hQr : conjPoly Q = Q)
    (hq : Q.coeff (d + 1) ≠ 0) : ∃ φ : ℝ, Good d (symP φ P Q) (symQ φ P Q) := by
  obtain ⟨hP, hQ, hU⟩ := hG
  have hQ' : Sh ((d + 1 : ℕ) : ℤ) Q := hQ.congr (by push_cast; ring)
  have hP' : Sh ((d + 1 + 1 : ℕ) : ℤ) P := hP.congr (by push_cast; ring)
  have hreal : ∀ n, (starRingEnd ℂ) (Q.coeff n) = Q.coeff n := by
    intro n
    have := congrArg (fun R => R.coeff n) hQr
    simpa [coeff_conjPoly] using this
  have htop := top_coeff hP' hQ' hU
  have hsec := second_coeff hP hQ' hU
  -- the phase
  have hnorm : ‖P.coeff (d + 2)‖ = ‖Q.coeff (d + 1)‖ := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq] at htop
    have h2 : ‖P.coeff (d + 2)‖ ^ 2 = ‖Q.coeff (d + 1)‖ ^ 2 := by exact_mod_cast htop
    nlinarith [norm_nonneg (P.coeff (d + 2)), norm_nonneg (Q.coeff (d + 1))]
  have hcn : ‖P.coeff (d + 2) / Q.coeff (d + 1)‖ = 1 := by
    rw [norm_div, hnorm]
    exact div_self (norm_ne_zero_iff.mpr hq)
  set φ : ℝ := arg (P.coeff (d + 2) / Q.coeff (d + 1)) / 2 with hφ
  have hee : exp (φ * I) * exp (-(φ * I)) = 1 := exp_mul_exp_neg φ
  have he2 : exp (φ * I) * exp (φ * I) = P.coeff (d + 2) / Q.coeff (d + 1) := by
    have := Complex.norm_mul_exp_arg_mul_I (P.coeff (d + 2) / Q.coeff (d + 1))
    rw [hcn, Complex.ofReal_one, one_mul] at this
    rw [← Complex.exp_add, ← this]
    congr 1
    rw [hφ]
    push_cast
    ring
  have hpc : P.coeff (d + 2) = exp (φ * I) * exp (φ * I) * Q.coeff (d + 1) := by
    rw [he2, div_mul_cancel₀ _ hq]
  have hcpc : (starRingEnd ℂ) (P.coeff (d + 2)) =
      exp (-(φ * I)) * exp (-(φ * I)) * Q.coeff (d + 1) := by
    rw [hpc, map_mul, map_mul, conj_exp_phase, hreal]
  -- the key scalar identity (from `x^{2d+2}`), divided by `q`
  have hX : exp (-(φ * I)) * exp (-(φ * I)) * P.coeff d +
      exp (φ * I) * exp (φ * I) * (starRingEnd ℂ) (P.coeff d) + Q.coeff (d + 1) -
      2 * Q.coeff (d - 1) = 0 := by
    have h : Q.coeff (d + 1) * (exp (-(φ * I)) * exp (-(φ * I)) * P.coeff d +
        exp (φ * I) * exp (φ * I) * (starRingEnd ℂ) (P.coeff d) + Q.coeff (d + 1) -
        2 * Q.coeff (d - 1)) = 0 := by
      linear_combination hsec - P.coeff d * hcpc - (starRingEnd ℂ) (P.coeff d) * hpc -
        Q.coeff (d + 1) * hreal (d + 1) + Q.coeff (d + 1) * hreal (d - 1) +
        Q.coeff (d - 1) * hreal (d + 1)
    exact (mul_eq_zero.1 h).resolve_left hq
  have hP4 : P.coeff (d + 4) = 0 := Sh.coeff_eq_zero_of_lt hP (by omega)
  have hQ3 : Q.coeff (d + 3) = 0 := Sh.coeff_eq_zero_of_lt hQ' (by omega)
  refine ⟨φ, ?_, ?_, (unitExpr_sym φ P Q hQr).trans hU⟩
  · -- `Sh d (symP φ P Q)`
    have hc4 : (symP φ P Q).coeff (d + 4) = 0 := by
      rw [symP_eq]
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_conjPoly,
        show 2 ≤ d + 4 by omega, show 3 ≤ d + 4 by omega, show 1 ≤ d + 4 by omega,
        ↓reduceIte, show d + 4 - 2 = d + 2 by omega, show d + 4 - 3 = d + 1 by omega,
        show d + 4 - 1 = d + 3 by omega, hP4, hQ3, map_zero]
      linear_combination exp (-(φ * I)) * exp (-(φ * I)) * hpc +
        exp (φ * I) * exp (φ * I) * hcpc +
        (2 * Q.coeff (d + 1) * (exp (φ * I) * exp (-(φ * I)) + 1)) * hee
    have hc2 : (symP φ P Q).coeff (d + 2) = 0 := by
      rw [symP_eq]
      simp only [coeff_add, coeff_sub, coeff_C_mul]
      rw [coeff_X3_low hQ']
      simp only [coeff_X_pow_mul', coeff_conjPoly, show 2 ≤ d + 2 by omega,
        show 1 ≤ d + 2 by omega, ↓reduceIte, show d + 2 - 2 = d by omega,
        show d + 2 - 1 = d + 1 by omega]
      linear_combination hX - exp (φ * I) * exp (φ * I) * hcpc -
        (Q.coeff (d + 1) * (exp (φ * I) * exp (-(φ * I)) + 1)) * hee
    have h4 := sh_symP φ hP hQ'
    have h2 : Sh ((d + 2 : ℕ) : ℤ) (symP φ P Q) := (h4.drop hc4).congr (by push_cast; ring)
    exact (h2.drop hc2).congr (by push_cast; ring)
  · -- `Sh (d − 1) (symQ φ P Q)`
    have hc3 : (symQ φ P Q).coeff (d + 3) = 0 := by
      rw [symQ_eq]
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_conjPoly,
        show 2 ≤ d + 3 by omega, show 1 ≤ d + 3 by omega, ↓reduceIte,
        show d + 3 - 2 = d + 1 by omega, show d + 3 - 1 = d + 2 by omega, hQ3]
      linear_combination -(exp (-(φ * I)) * exp (-(φ * I)) * hpc) -
        exp (φ * I) * exp (φ * I) * hcpc -
        (2 * Q.coeff (d + 1) * (exp (φ * I) * exp (-(φ * I)) + 1)) * hee
    have hc1 : (symQ φ P Q).coeff (d + 1) = 0 := by
      rw [symQ_eq]
      simp only [coeff_add, coeff_sub, coeff_C_mul]
      rw [coeff_X2_low hQ']
      simp only [coeff_X_pow_mul', coeff_conjPoly, show 1 ≤ d + 1 by omega, ↓reduceIte,
        show d + 1 - 1 = d by omega, mul_assoc, coeff_C_mul]
      linear_combination -hX
    have h3 := sh_symQ φ hP hQ'
    have h1 : Sh ((d + 1 : ℕ) : ℤ) (symQ φ P Q) := (h3.drop hc3).congr (by push_cast; ring)
    exact (h1.drop hc1).congr (by push_cast; ring)

end

end QCertBench.QSPSYM
