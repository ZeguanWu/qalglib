import QCertBench.QSPSYM.Step

/-!
# QSPSYM: existence of symmetric phase factors (WDL22 Theorem 1, existence part)

WDL22 (arXiv:2110.04993v2) Theorem 1 (p. 4) and Lemma 14 (p. 13): for `P ∈ ℂ[x]`, `Q ∈ ℝ[x]` with
GSLW's (i)–(iii) at degree `d`, `deg Q = d − 1` and, for odd `d`, a positive leading coefficient of
`Q`, there are symmetric phase factors `(φ₀, …, φ₀) ∈ ℝ^{d+1}` with
`e^{iφ₀Z}∏ W(x)e^{iφⱼZ} = [[P, iQ√(1−x²)], [iQ√(1−x²), P*]]` (`sym_exists`).

* Induction `d → d − 2` (WDL22 Lemma 14): `reduce` (Lemma 13) gives the inner pair, and
  `Φ = (φ, Ψ, φ)` (`qspProd_cons_snoc`, `isSymmetric_cons_snoc`).
* `deg Q₂ = d − 3` and the sign of its leading coefficient (odd `d`) carry over: by `top_rel`,
  `q_{d−1} = 2q₂_{d−3} + 2ℜ p₂_{d−2}` (`reduce_lead`), and `|p₂_{d−2}| = |q₂_{d−3}|`.
* Bases: `d = 0` (QSPCHAR's `exists_phi`; every `Φ ∈ ℝ¹` is symmetric) and `d = 1`
  (`e^{iψZ}W(x)e^{iψZ}` with `e^{2iψ} = p₁`, and `Q = 1` by the sign condition).
-/

namespace QCertBench.QSPSYM

open Polynomial Complex Set QCertBench.QSPCHAR

noncomputable section

/-- The hypotheses of WDL22 Theorem 1 (existence part), with `deg P = d` implied: GSLW's (i)–(iii)
at degree `d`, `Q` real, `q_{d−1} ≠ 0` for `d ≥ 1`, and `q_{d−1} > 0` for odd `d`. -/
def SymGood (d : ℕ) (P Q : ℂ[X]) : Prop :=
  Good d P Q ∧ conjPoly Q = Q ∧ (1 ≤ d → Q.coeff (d - 1) ≠ 0) ∧
    (Odd d → 0 < (Q.coeff (d - 1)).re)

theorem isSymmetric_one (Φ : Fin 1 → ℝ) : IsSymmetric Φ := by
  intro j
  congr 1
  exact Subsingleton.elim _ _

theorem qspProd_cons {k : ℕ} (a : ℝ) (Ψ : Fin (k + 1) → ℝ) (x : ℝ) :
    qspProd (Fin.cons a Ψ : Fin (k + 1 + 1) → ℝ) x = phase a * W x * qspProd Ψ x := by
  simp only [qspProd, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, List.prod_cons]
  simp only [mul_assoc]

theorem qspProd_cons_snoc {d : ℕ} (a : ℝ) (Ψ : Fin (d + 1) → ℝ) (x : ℝ) :
    qspProd (Fin.cons a (Fin.snoc Ψ a) : Fin (d + 1 + 1 + 1) → ℝ) x =
      phase a * W x * qspProd Ψ x * (W x * phase a) := by
  rw [qspProd_cons, qspProd_snoc]
  simp only [mul_assoc]

theorem isSymmetric_cons_snoc {d : ℕ} (a : ℝ) {Ψ : Fin (d + 1) → ℝ} (h : IsSymmetric Ψ) :
    IsSymmetric (Fin.cons a (Fin.snoc Ψ a) : Fin (d + 1 + 1 + 1) → ℝ) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [show Fin.rev (0 : Fin (d + 1 + 1 + 1)) = Fin.succ (Fin.last (d + 1)) from
      Fin.ext (by simp [Fin.val_rev])]
    simp
  · refine Fin.lastCases ?_ (fun t => ?_) i
    · rw [show Fin.rev (Fin.succ (Fin.last (d + 1)) : Fin (d + 1 + 1 + 1)) = 0 from
        Fin.ext (by simp [Fin.val_rev])]
      simp
    · rw [show Fin.rev (Fin.succ (Fin.castSucc t) : Fin (d + 1 + 1 + 1)) =
          Fin.succ (Fin.castSucc (Fin.rev t)) from Fin.ext (by simp [Fin.val_rev]; omega)]
      simp only [Fin.cons_succ, Fin.snoc_castSucc]
      exact h t

/-- `q_{k+2} = 2q₂_k + p₂_{k+1} + p₂*_{k+1}`: the leading coefficients across the reduction. -/
theorem reduce_lead {k : ℕ} (φ : ℝ) {P Q : ℂ[X]} (hQr : conjPoly Q = Q)
    (hG₂ : Good (k + 1) (symP φ P Q) (symQ φ P Q)) :
    Q.coeff (k + 1 + 1) = 2 * (symQ φ P Q).coeff k + (symP φ P Q).coeff (k + 1) +
      (starRingEnd ℂ) ((symP φ P Q).coeff (k + 1)) := by
  have hQ₂ : Sh ((k : ℕ) : ℤ) (symQ φ P Q) := hG₂.2.1.congr (by push_cast; ring)
  have hz : (symQ φ P Q).coeff (k + 1 + 1) = 0 := Sh.coeff_eq_zero_of_lt hQ₂ (by omega)
  have h := congrArg (fun R => R.coeff (k + 1 + 1)) (top_rel φ P Q hQr)
  simp only [coeff_add, coeff_sub, coeff_X_pow_mul', coeff_X_mul, coeff_conjPoly,
    show 2 ≤ k + 1 + 1 by omega, ↓reduceIte, show k + 1 + 1 - 2 = k by omega, hz] at h
  rw [h]
  ring

/-- **Base `d = 1`.** -/
theorem sym_exists_one {P Q : ℂ[X]} (hS : SymGood 1 P Q) :
    ∃ Φ : Fin 2 → ℝ, IsSymmetric Φ ∧ ∀ x ∈ Icc (-1 : ℝ) 1, qspProd Φ x = qspMat P Q x := by
  obtain ⟨⟨hP, hQ, hU⟩, hQr, -, hsg⟩ := hS
  have hQ0 : Sh ((0 : ℕ) : ℤ) Q := hQ.congr (by norm_num)
  have hP1 : Sh ((0 + 1 : ℕ) : ℤ) P := hP.congr (by norm_num)
  have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_le_zero hQ0.natDegree_le
  have hP0 : P.coeff 0 = 0 := by
    by_contra hne
    have := (hP 0 hne).2
    simp at this
  have hPX : P = C (P.coeff 1) * X := by
    ext n
    rw [coeff_C_mul_X]
    split_ifs with h
    · rw [h]
    · by_contra hne
      obtain ⟨h1, ⟨r, hr⟩⟩ := hP n hne
      push_cast at h1 hr
      omega
  -- `|b|² = 1` from the constant coefficient, and `b = 1` by the sign
  have hb2 : Q.coeff 0 * (starRingEnd ℂ) (Q.coeff 0) = 1 := by
    have h := congrArg (fun p => p.coeff 0) hU
    simp only [unitExpr, coeff_add, sub_mul, one_mul, coeff_sub, mul_coeff_zero, coeff_one_zero,
      coeff_conjPoly, hP0, map_zero, mul_zero, zero_add] at h
    simpa [coeff_X_pow_mul'] using h
  have hbre : (starRingEnd ℂ) (Q.coeff 0) = Q.coeff 0 := by
    have := congrArg (fun R => R.coeff 0) hQr
    simpa [coeff_conjPoly] using this
  have hb1 : Q.coeff 0 = 1 := by
    have hpos : 0 < (Q.coeff 0).re := hsg (by decide)
    have him : (Q.coeff 0).im = 0 := by
      have := congrArg Complex.im hbre
      simp at this
      linarith
    rw [hbre] at hb2
    have hre : (Q.coeff 0).re * (Q.coeff 0).re = 1 := by
      have := congrArg Complex.re hb2
      simpa [Complex.mul_re, him] using this
    apply Complex.ext
    · simp only [Complex.one_re]; nlinarith
    · simpa using him
  have htop := top_coeff hP1 hQ0 hU
  rw [hb1] at htop
  simp only [map_one, mul_one] at htop
  have hn : ‖P.coeff 1‖ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at htop
    have h2 : ‖P.coeff 1‖ ^ 2 = 1 := by exact_mod_cast htop
    nlinarith [norm_nonneg (P.coeff 1)]
  set ψ : ℝ := arg (P.coeff 1) / 2 with hψ
  have hee : exp (ψ * I) * exp (-(ψ * I)) = 1 := exp_mul_exp_neg ψ
  have he2 : exp (ψ * I) * exp (ψ * I) = P.coeff 1 := by
    have := Complex.norm_mul_exp_arg_mul_I (P.coeff 1)
    rw [hn, Complex.ofReal_one, one_mul] at this
    rw [← Complex.exp_add, ← this]
    congr 1
    rw [hψ]
    push_cast
    ring
  have he2' : exp (-(ψ * I)) * exp (-(ψ * I)) = (starRingEnd ℂ) (P.coeff 1) := by
    rw [← he2, map_mul, conj_exp_phase]
  refine ⟨fun _ => ψ, fun _ => rfl, fun x _ => ?_⟩
  rw [hPX, hQC, hb1]
  have hprod : qspProd (fun _ : Fin 2 => ψ) x = phase ψ * (W x * phase ψ) := by
    simp [qspProd]
  rw [hprod]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, W, qspMat, Matrix.mul_apply, Fin.sum_univ_two, eval_conjPoly_ofReal] <;>
    first
    | linear_combination (x : ℂ) * he2
    | linear_combination (x : ℂ) * he2'
    | linear_combination (I * ((√(1 - x ^ 2) : ℝ) : ℂ)) * hee
    | linear_combination (((√(1 - x ^ 2) : ℝ) : ℂ) * I) * hee

/-- **WDL22 Theorem 1, existence** (Lemma 14): symmetric phase factors for every `SymGood` pair. -/
theorem sym_exists : ∀ (d : ℕ) (P Q : ℂ[X]), SymGood d P Q →
    ∃ Φ : Fin (d + 1) → ℝ, IsSymmetric Φ ∧ ∀ x ∈ Icc (-1 : ℝ) 1, qspProd Φ x = qspMat P Q x
  | 0, P, Q, hS => by
    obtain ⟨Φ, hΦ⟩ := exists_phi 0 P Q hS.1
    exact ⟨Φ, isSymmetric_one Φ, hΦ⟩
  | 1, P, Q, hS => sym_exists_one hS
  | d + 2, P, Q, ⟨hG, hQr, hex, hsg⟩ => by
    have hq : Q.coeff (d + 1) ≠ 0 := by simpa using hex (by omega)
    obtain ⟨φ, hG₂⟩ := reduce hG hQr hq
    have hQ₂r := symQ_real φ P Q hQr
    have hS₂ : SymGood d (symP φ P Q) (symQ φ P Q) := by
      refine ⟨hG₂, hQ₂r, fun hd => ?_, fun hodd => ?_⟩
      · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        simp only [show k + 1 - 1 = k by omega]
        intro hz
        have hP₂ : Sh ((k + 1 : ℕ) : ℤ) (symP φ P Q) := hG₂.1
        have hQ₂ : Sh ((k : ℕ) : ℤ) (symQ φ P Q) := hG₂.2.1.congr (by push_cast; ring)
        have htop := top_coeff hP₂ hQ₂ hG₂.2.2
        rw [hz, zero_mul, Complex.mul_conj] at htop
        have hp0 : (symP φ P Q).coeff (k + 1) = 0 := by
          have := Complex.normSq_eq_zero.mp (by exact_mod_cast htop)
          exact this
        have hl := reduce_lead φ hQr hG₂
        rw [hz, hp0, map_zero] at hl
        exact hq (by simpa using hl)
      · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by
          rcases hodd with ⟨r, hr⟩; omega⟩
        simp only [show k + 1 - 1 = k by omega]
        have hpos : 0 < (Q.coeff (k + 1 + 1)).re := by
          have := hsg (by rcases hodd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩)
          simpa using this
        have hP₂ : Sh ((k + 1 : ℕ) : ℤ) (symP φ P Q) := hG₂.1
        have hQ₂ : Sh ((k : ℕ) : ℤ) (symQ φ P Q) := hG₂.2.1.congr (by push_cast; ring)
        have htop := top_coeff hP₂ hQ₂ hG₂.2.2
        have hreal : (starRingEnd ℂ) ((symQ φ P Q).coeff k) = (symQ φ P Q).coeff k := by
          have := congrArg (fun R => R.coeff k) hQ₂r
          simpa [coeff_conjPoly] using this
        have him : ((symQ φ P Q).coeff k).im = 0 := by
          have := congrArg Complex.im hreal
          simp at this
          linarith
        have hnorm : ‖(symP φ P Q).coeff (k + 1)‖ = |((symQ φ P Q).coeff k).re| := by
          rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq] at htop
          have h2 : ‖(symP φ P Q).coeff (k + 1)‖ ^ 2 = ‖(symQ φ P Q).coeff k‖ ^ 2 := by
            exact_mod_cast htop
          have hq₂ : ‖(symQ φ P Q).coeff k‖ = |((symQ φ P Q).coeff k).re| := by
            conv_lhs => rw [show (symQ φ P Q).coeff k = (((symQ φ P Q).coeff k).re : ℂ) from
              Complex.ext (by simp) (by simp [him])]
            rw [Complex.norm_real, Real.norm_eq_abs]
          rw [← hq₂]
          nlinarith [norm_nonneg ((symP φ P Q).coeff (k + 1)),
            norm_nonneg ((symQ φ P Q).coeff k)]
        have hre : |((symP φ P Q).coeff (k + 1)).re| ≤ |((symQ φ P Q).coeff k).re| := by
          rw [← hnorm]; exact Complex.abs_re_le_norm _
        have hl := congrArg Complex.re (reduce_lead φ hQr hG₂)
        simp only [Complex.add_re, Complex.mul_re, Complex.conj_re] at hl
        norm_num at hl
        by_contra hneg
        push_neg at hneg
        have h1 := abs_le.1 hre
        have h2 : ((symQ φ P Q).coeff k).re = -|((symQ φ P Q).coeff k).re| := by
          rw [abs_of_nonpos hneg]; ring
        linarith [h1.2, abs_nonneg ((symQ φ P Q).coeff k).re]
    obtain ⟨Ψ, hΨs, hΨ⟩ := sym_exists d _ _ hS₂
    refine ⟨Fin.cons φ (Fin.snoc Ψ φ), isSymmetric_cons_snoc φ hΨs, fun x hx => ?_⟩
    rw [qspProd_cons_snoc, hΨ x hx, sym_step_mat φ P Q hQr hx]

end

end QCertBench.QSPSYM
