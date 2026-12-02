import QCertBench.QSPSYM.SymExists
import QCertBench.QSPCHAR.Lemma6

/-!
# QSPSYM: DLT22 Theorem 15

* QSPCHAR's Lemma 6 (GSLW Lemma 6) for `A = 1 − F²` gives real `G` (degree `≤ d`, parity `d`) and
  `C₀` (degree `< d`, parity `d − 1`) with `1 − F² = G² + (1 − x²)C₀²`.
* For `d ≥ 1`, the `x^{2d}` coefficient gives `c_{d−1}² = f_d² + g_d² > 0` (`deg F = d`), so
  `deg C₀ = d − 1`; `Q = ±C₀` with `q_{d−1} > 0` (WDL22's condition (4)).
* `P = F + iG`, `Q` satisfy WDL22 Theorem 1's hypotheses (`SymGood`), so `sym_exists` gives symmetric
  phases, and `qspMat P Q = symMat F G Q`.
-/

namespace QCertBench.QSPSYM

open Polynomial Complex Set QCertBench.QSPCHAR

noncomputable section

theorem sq_abs_le_one {a : ℝ} (h : |a| ≤ 1) : a ^ 2 ≤ 1 := by
  have := abs_le.1 h
  nlinarith

/-- **DLT22 Theorem 15.** -/
theorem theorem15 : Theorem15 := by
  intro d F hdeg hpar hF
  have hFsh : Sh (d : ℤ) F := (sh_iff F d).2 ⟨hdeg.le, hpar⟩
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  -- Lemma 6 for `1 − F²`
  have hAsh : Sh ((2 * d : ℕ) : ℤ) (1 - F * F) := by
    have h1 : Sh ((2 * d : ℕ) : ℤ) (F * F) := (hFsh.mul hFsh).congr (by push_cast; ring)
    have h0 : Sh ((2 * d : ℕ) : ℤ) (1 : ℝ[X]) :=
      sh_one.mono (by positivity) ⟨d, by push_cast; ring⟩
    exact h0.sub h1
  have hAev : IsEvenPoly (1 - F ^ 2) := by
    rw [sq]; exact isEvenPoly_of_sh ⟨d, by push_cast; ring⟩ hAsh
  have hAdeg : (1 - F ^ 2).degree ≤ ((2 * d : ℕ) : WithBot ℕ) := by
    rw [sq]; exact degree_le_of_natDegree_le hAsh.natDegree_le
  have hAnn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ (1 - F ^ 2).eval x := by
    intro x hx
    simp only [eval_sub, eval_one, eval_pow]
    linarith [sq_abs_le_one (hF x hx)]
  obtain ⟨B, C₀, hBC, hBd, hCd, hBp, hCp⟩ := lemma6 d (1 - F ^ 2) hAev hAdeg hAnn
  have hBsh : Sh (d : ℤ) B := (sh_iff B d).2 ⟨hBd, hBp⟩
  have hCsh : Sh ((d : ℤ) - 1) C₀ := (sh_sub_one_iff C₀ d).2 ⟨hCd, hCp⟩
  -- `deg C₀ = d − 1`
  have hexact : 1 ≤ d → C₀.coeff (d - 1) ≠ 0 := by
    intro hd
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hFn : F.natDegree ≤ e + 1 := hFsh.natDegree_le
    have hBn : B.natDegree ≤ e + 1 := hBsh.natDegree_le
    have hCn : C₀.natDegree ≤ e := (hCsh.congr (by push_cast; ring) : Sh ((e : ℕ) : ℤ) C₀).natDegree_le
    have hf : F.coeff (e + 1) ≠ 0 := by
      have hnd : F.natDegree = e + 1 := natDegree_eq_of_degree_eq_some hdeg
      rw [← hnd]
      exact leadingCoeff_ne_zero.mpr hF0
    have hCC : (C₀ * C₀).natDegree < e + 1 + (e + 1) :=
      (natDegree_mul_le.trans (add_le_add hCn hCn)).trans_lt (by omega)
    rw [sq F, sq B, sq C₀] at hBC
    have h := congrArg (fun p => p.coeff (e + 1 + (e + 1))) hBC
    simp only [coeff_sub, coeff_add, sub_mul, one_mul, coeff_X_pow_mul', coeff_one,
      show e + 1 + (e + 1) ≠ 0 by omega, show 2 ≤ e + 1 + (e + 1) by omega, ↓reduceIte,
      show e + 1 + (e + 1) - 2 = e + e by omega] at h
    rw [coeff_mul_add_eq_of_natDegree_le hFn hFn, coeff_mul_add_eq_of_natDegree_le hBn hBn,
      coeff_mul_add_eq_of_natDegree_le hCn hCn, coeff_eq_zero_of_natDegree_lt hCC] at h
    simp only [show e + 1 - 1 = e by omega]
    intro hc
    rw [hc] at h
    nlinarith [mul_self_pos.2 hf, mul_self_nonneg (B.coeff (e + 1))]
  -- the sign of `Q`
  set s : ℝ := if C₀.coeff (d - 1) < 0 then -1 else 1 with hs
  have hs2 : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
  have hspos : 1 ≤ d → 0 < s * C₀.coeff (d - 1) := by
    intro hd
    have := hexact hd
    rw [hs]
    split_ifs with h
    · nlinarith
    · exact mul_pos one_pos (lt_of_le_of_ne (not_lt.1 h) (Ne.symm this))
  set Q : ℝ[X] := C s * C₀ with hQ
  set Pc : ℂ[X] := F.map ofRealHom + C I * B.map ofRealHom with hPc
  set Qc : ℂ[X] := Q.map ofRealHom with hQc
  have hPeval : ∀ x : ℝ, Pc.eval (x : ℂ) = ((F.eval x : ℝ) : ℂ) + I * ((B.eval x : ℝ) : ℂ) := by
    intro x
    rw [hPc, eval_add, eval_mul, eval_C, eval_map_ofReal, eval_map_ofReal]
  have hQeval : ∀ x : ℝ, Qc.eval (x : ℂ) = ((Q.eval x : ℝ) : ℂ) := fun x => eval_map_ofReal Q x
  have hQr : conjPoly Qc = Qc := conjPoly_map_ofReal Q
  have hProps : Props d Pc Qc := by
    have hPsh : Sh (d : ℤ) Pc := (hFsh.map _).add ((hBsh.map _).C_mul I)
    have hQsh : Sh ((d : ℤ) - 1) Qc := (hCsh.C_mul s).map _
    obtain ⟨hP1, hP2⟩ := (sh_iff Pc d).1 hPsh
    obtain ⟨hQ1, hQ2⟩ := (sh_sub_one_iff Qc d).1 hQsh
    refine ⟨⟨hP1, hQ1⟩, ⟨hP2, hQ2⟩, fun x hx => ?_⟩
    rw [hPeval, hQeval]
    have hx := congrArg (fun p => p.eval x) hBC
    simp only [eval_sub, eval_one, eval_pow, eval_add, eval_mul, eval_X] at hx
    have hn1 : ‖((F.eval x : ℝ) : ℂ) + I * ((B.eval x : ℝ) : ℂ)‖ ^ 2 =
        F.eval x ^ 2 + B.eval x ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hn2 : ‖((Q.eval x : ℝ) : ℂ)‖ ^ 2 = C₀.eval x ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hQ, eval_mul, eval_C]
      linear_combination C₀.eval x ^ 2 * hs2
    rw [hn1, hn2]
    linarith
  have hGood : Good d Pc Qc := (props_iff_good d Pc Qc).1 hProps
  have hSym : SymGood d Pc Qc := by
    refine ⟨hGood, hQr, fun hd => ?_, fun hodd => ?_⟩
    · rw [hQc, coeff_map, hQ, coeff_C_mul]
      simpa using (hspos hd).ne'
    · have hd : 1 ≤ d := by obtain ⟨r, hr⟩ := hodd; omega
      rw [hQc, coeff_map, hQ, coeff_C_mul]
      simpa using hspos hd
  obtain ⟨Φ, hΦs, hΦ⟩ := sym_exists d Pc Qc hSym
  refine ⟨B, Q, Φ, hΦs, fun x hx => ?_⟩
  rw [hΦ x hx]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspMat, symMat, hPeval, hQeval, hQr, eval_conjPoly_ofReal, Complex.conj_ofReal] <;> ring

end

end QCertBench.QSPSYM
