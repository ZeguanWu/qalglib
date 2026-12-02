import QCertBench.QSPREAL.Main

/-!
# QSPREAL: sanity checks for the statement

Everything here is proved; nothing here is part of the statement or used by the proof.

1. **The definitions are GSLW's.**
   * `R x` is a reflection on `[−1, 1]`: Hermitian (`R_conjTranspose`), squares to `1` (`R_mul_self`),
     determinant `−1` (`R_det`).
   * `reflProd` multiplies in GSLW's order (`reflProd_empty`, `reflProd_one`, `reflProd_two`).
2. **Where the print is false.**
   * The printed (16) fails at `x = 1` (`printed_16_false`); the statement's form holds at every `x`
     (`QSPREAL.w_eq`).
   * Corollary 8 fails at `d = 0` (`corollary8_false_at_zero`), for `P = i`. The only `d = 0` case
     that holds is `P = 1` (`achieves_empty`).
3. **The conversion on small cases,** computed directly and not through `conversion`.
   * `d = 1`: (15) and (14) both have top-left entry `e^{i(a+b)}x` (`conv_one`).
   * `d = 2`: (15) and (14) both have top-left entry `e^{i(a+c)}(x²e^{ib} − (1−x²)e^{−ib})`
     (`conv_two_w`, `conv_two_r`).
4. **The hypotheses can hold, for every `d ≥ 1`.**
   * `T_d` meets the requirements of Corollary 8 (`requirements_cheb`), with the completion
     `Q = U_{d−1}` (`props_cheb`). This is footnote 6's claim, proved here directly.
   * `T_d` and `x^d` meet the hypotheses of Corollary 10 (`cor10_hyps_cheb`, `cor10_hyps_X_pow`).
5. **The hypotheses are not trivial.**
   * `2x` fails the requirements (`not_requirements_two`).
   * `x²` meets every requirement but (iv.c) (`X_sq_other_reqs`) and no `Φ` achieves it
     (`X_sq_not_achieved`), so (iv.c) cannot be dropped.
6. **Lemma 9 on small cases,** computed directly: `T₁ = x`, `T₂ = 2x² − 1` (`cheb_one`, `cheb_two`).
-/

namespace QCertBench.QSPREAL

open Polynomial Complex Set
open QCertBench.QSPCHAR
open scoped ComplexOrder

/-! ### 1. The definitions -/

theorem I_ne_one : (I : ℂ) ≠ 1 := fun h => by
  simpa using congrArg Complex.re h

theorem sqrt_sq_cast {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ((√(1 - x ^ 2) : ℝ) : ℂ) * ((√(1 - x ^ 2) : ℝ) : ℂ) = 1 - (x : ℂ) ^ 2 := by
  have h : √(1 - x ^ 2) * √(1 - x ^ 2) = 1 - x ^ 2 :=
    Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])
  exact_mod_cast h

theorem R_conjTranspose (x : ℝ) : (R x).conjTranspose = R x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R]

theorem R_mul_self {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : R x * R x = 1 := by
  have hs := sqrt_sq_cast hx
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hs
  · ring
  · ring
  · linear_combination hs

theorem R_det {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (R x).det = -1 := by
  have hs := sqrt_sq_cast hx
  rw [Matrix.det_fin_two]
  simp only [R, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination -hs

theorem reflProd_empty (Φ : Fin 0 → ℝ) (x : ℝ) : reflProd Φ x = 1 := by
  simp [reflProd]

theorem reflProd_one (a x : ℝ) : reflProd ![a] x = phase a * R x := by
  simp [reflProd]

theorem reflProd_two (a b x : ℝ) : reflProd ![a, b] x = phase a * R x * (phase b * R x) := by
  simp [reflProd, List.ofFn_succ]

/-! ### 2. Where the print is false -/

/-- **The printed (16) is false** (issue QSPR-1): at `x = 1`, `W(1)` has top-left entry `1`, while
`i e^{−iπ/4 σ_z} R(1) e^{iπ/4 σ_z}` has top-left entry `i`. -/
theorem printed_16_false :
    W 1 ≠ I • (phase (-(Real.pi / 4)) * R 1 * phase (Real.pi / 4)) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.smul_apply, smul_eq_mul, mul_phase_apply, phase_mul_apply] at h00
  have hR : R 1 0 0 = 1 := by simp [R]
  have hW : W 1 0 0 = 1 := by simp [W]
  rw [hR, hW, mul_one, ← Complex.exp_add] at h00
  have he : (((-(Real.pi / 4) : ℝ) : ℂ) * I + ((Real.pi / 4 : ℝ) : ℂ) * I) = 0 := by
    push_cast
    ring
  rw [he, Complex.exp_zero, mul_one] at h00
  exact I_ne_one h00.symm

/-- The requirements of Corollary 8 hold for the constant `P = c` with `|c| = 1` at `d = 0`. -/
theorem requirements_zero {c : ℂ} (hc : ‖c‖ = 1) : Requirements 0 (C c) := by
  refine ⟨natDegree_C c, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact degree_C_le
  · exact Or.inl ⟨by simp, fun n hn => by
      rw [coeff_C_of_ne_zero (by rintro rfl; exact absurd hn (by decide))]⟩
  · intro x _
    simp [hc]
  · intro x _
    simp [hc]
  · intro _ x
    simp only [conjPoly_C, eval_C]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num

/-- **Corollary 8 is false at `d = 0`** (issue QSPR-2): `P = i` meets every requirement, and the
empty product has top-left entry `1`. -/
theorem corollary8_false_at_zero :
    Requirements 0 (C I) ∧ ¬ ∃ Φ : Fin 0 → ℝ, Achieves Φ (C I) := by
  refine ⟨requirements_zero (by simp), ?_⟩
  rintro ⟨Φ, hΦ⟩
  have h := hΦ 0 (by norm_num)
  rw [reflProd_empty, eval_C] at h
  simp only [Matrix.one_apply_eq] at h
  exact I_ne_one h.symm

/-- The one case of `d = 0` that holds: `P = 1`. -/
theorem achieves_empty (Φ : Fin 0 → ℝ) : Achieves Φ 1 := by
  intro x _
  rw [reflProd_empty]
  simp

/-! ### 3. The conversion on small cases -/

/-- `d = 1`: (15) with `(a, b)` and (14) with the source's `Φ` have top-left entry `e^{i(a+b)}x`. -/
theorem conv_one (a b x : ℝ) :
    qspProd ![a, b] x 0 0 = exp (((a + b : ℝ) : ℂ) * I) * x ∧
      reflProd (convPhases ![a, b]) x 0 0 = exp (((a + b : ℝ) : ℂ) * I) * x := by
  constructor
  · simp [qspProd, phase, W, Matrix.mul_apply, Fin.sum_univ_two]
    rw [add_mul, Complex.exp_add]
    ring
  · have hphi : (List.ofFn fun j : Fin 1 => phase (convPhases ![a, b] j) * R x) =
        [phase (a + b) * R x] := by
      simp [convPhases]
    rw [reflProd, hphi, List.prod_singleton, phase_mul_apply]
    simp [R]

theorem conv_two_w (a b c : ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    qspProd ![a, b, c] x 0 0 = exp (((a + c : ℝ) : ℂ) * I) *
      ((x : ℂ) ^ 2 * exp ((b : ℂ) * I) - (1 - (x : ℂ) ^ 2) * exp (-((b : ℂ) * I))) := by
  have hs := sqrt_sq_cast hx
  have hq : qspProd ![a, b, c] x = phase a * (W x * phase b * (W x * phase c)) := by
    simp [qspProd, List.ofFn_succ]
  rw [hq, phase_mul_apply]
  have he : exp (((a + c : ℝ) : ℂ) * I) = exp ((a : ℂ) * I) * exp ((c : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  simp only [W, phase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    add_zero, zero_add]
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (exp ((a : ℂ) * I) * exp ((c : ℂ) * I) * exp (-((b : ℂ) * I))) *
    (I * I * hs + (1 - (x : ℂ) ^ 2) * hI)

theorem conv_two_r (a b c : ℝ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    reflProd (convPhases ![a, b, c]) x 0 0 = exp (((a + c : ℝ) : ℂ) * I) *
      ((x : ℂ) ^ 2 * exp ((b : ℂ) * I) - (1 - (x : ℂ) ^ 2) * exp (-((b : ℂ) * I))) := by
  have hs := sqrt_sq_cast hx
  have hq : reflProd (convPhases ![a, b, c]) x =
      phase (a + c + Real.pi / 2) * R x * (phase (b - Real.pi / 2) * R x) := by
    have h0 : convPhases ![a, b, c] 0 = a + c + Real.pi / 2 := by
      simp [convPhases, Fin.last]
      norm_num
    have h1 : convPhases ![a, b, c] 1 = b - Real.pi / 2 := by
      simp [convPhases]
    simp [reflProd, List.ofFn_succ, h0, h1]
  rw [hq, Matrix.mul_assoc, phase_mul_apply]
  have e1 : exp (((a + c + Real.pi / 2 : ℝ) : ℂ) * I) =
      exp (((a + c : ℝ) : ℂ) * I) * I := by
    rw [show ((a + c + Real.pi / 2 : ℝ) : ℂ) * I =
        ((a + c : ℝ) : ℂ) * I + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, exp_half_pi]
  have e2 : exp (((b - Real.pi / 2 : ℝ) : ℂ) * I) = exp ((b : ℂ) * I) * (-I) := by
    rw [show ((b - Real.pi / 2 : ℝ) : ℂ) * I =
        (b : ℂ) * I + -(((Real.pi / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_add, exp_neg_half_pi]
  have e3 : exp (-(((b - Real.pi / 2 : ℝ) : ℂ) * I)) = exp (-((b : ℂ) * I)) * I := by
    rw [show -(((b - Real.pi / 2 : ℝ) : ℂ) * I) =
        -((b : ℂ) * I) + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, exp_half_pi]
  rw [e1]
  simp only [R, phase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
    add_zero, zero_add]
  rw [e2, e3]
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (exp (((a + c : ℝ) : ℂ) * I)) *
    (I * I * exp (-((b : ℂ) * I)) * hs +
      ((1 - (x : ℂ) ^ 2) * exp (-((b : ℂ) * I)) - (x : ℂ) ^ 2 * exp ((b : ℂ) * I)) * hI)

/-! ### 4. The hypotheses can hold -/

theorem sh_T : ∀ n : ℕ, Sh (n : ℤ) (Polynomial.Chebyshev.T ℝ (n : ℤ))
  | 0 => by simpa using sh_one
  | 1 => by simpa using sh_X
  | n + 2 => by
    have h1 := sh_T (n + 1)
    have h0 := (sh_T n).add_two
    have e : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
        X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) +
          X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ (n : ℤ) := by
      push_cast
      rw [Polynomial.Chebyshev.T_add_two]
      ring
    rw [e]
    have hx := h1.X_mul
    refine ((hx.add hx).congr ?_).sub (h0.congr ?_) <;> push_cast <;> ring

theorem sh_U : ∀ n : ℕ, Sh (n : ℤ) (Polynomial.Chebyshev.U ℝ (n : ℤ))
  | 0 => by simpa using sh_one
  | 1 => by
    have e : Polynomial.Chebyshev.U ℝ ((1 : ℕ) : ℤ) = X + X := by
      push_cast
      rw [Polynomial.Chebyshev.U_one]
      ring
    rw [e]
    exact sh_X.add sh_X
  | n + 2 => by
    have h1 := sh_U (n + 1)
    have h0 := (sh_U n).add_two
    have e : Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
        X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) +
          X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.U ℝ (n : ℤ) := by
      push_cast
      rw [Polynomial.Chebyshev.U_add_two]
      ring
    rw [e]
    have hx := h1.X_mul
    refine ((hx.add hx).congr ?_).sub (h0.congr ?_) <;> push_cast <;> ring

/-- `T_d` as a complex polynomial. -/
noncomputable def chebC (d : ℕ) : ℂ[X] := (Polynomial.Chebyshev.T ℝ (d : ℤ)).map ofRealHom

/-- `T_{m+1}` with the completion `Q = U_m` satisfies (i)–(iii) of GSLW Theorem 3. -/
theorem props_cheb (m : ℕ) :
    Props (m + 1) (chebC (m + 1)) ((Polynomial.Chebyshev.U ℝ (m : ℤ)).map ofRealHom) := by
  have hP := (sh_iff _ (m + 1)).mp ((sh_T (m + 1)).map ofRealHom)
  have hQ : Sh (((m + 1 : ℕ) : ℤ) - 1) ((Polynomial.Chebyshev.U ℝ (m : ℤ)).map ofRealHom) :=
    ((sh_U m).map ofRealHom).congr (by push_cast; ring)
  have hQ' := (sh_sub_one_iff _ (m + 1)).mp hQ
  refine ⟨⟨hP.1, hQ'.1⟩, ⟨hP.2, hQ'.2⟩, fun x hx => ?_⟩
  set θ := Real.arccos x
  have hc : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hT := Polynomial.Chebyshev.T_real_cos θ ((m + 1 : ℕ) : ℤ)
  have hU := Polynomial.Chebyshev.U_real_cos θ (m : ℤ)
  rw [hc] at hT hU
  simp only [chebC, eval_map_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hT]
  have hs : 1 - x ^ 2 = Real.sin θ ^ 2 := by
    rw [← hc]
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hs]
  have e : Real.sin θ ^ 2 * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x ^ 2 =
      Real.sin ((((m : ℤ) : ℝ) + 1) * θ) ^ 2 := by
    rw [← hU]
    ring
  rw [e]
  have e2 : (((m + 1 : ℕ) : ℤ) : ℝ) = ((m : ℤ) : ℝ) + 1 := by push_cast; ring
  rw [e2]
  exact Real.cos_sq_add_sin_sq _

/-- **Footnote 6, directly:** `T_d` meets the requirements of Corollary 8 for every `d ≥ 1`. -/
theorem requirements_cheb (d : ℕ) (hd : 1 ≤ d) : Requirements d (chebC d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨?_, (theorem4Fwd (m + 1)).1 _ ⟨_, props_cheb m⟩⟩
  rw [chebC, natDegree_map, Polynomial.Chebyshev.natDegree_T]
  exact Int.natAbs_natCast (m + 1)

/-- `T_d` meets the hypotheses of Corollary 10 for every `d ≥ 1`. -/
theorem cor10_hyps_cheb (d : ℕ) :
    (Polynomial.Chebyshev.T ℝ (d : ℤ)).natDegree = d ∧
      HasParity (Polynomial.Chebyshev.T ℝ (d : ℤ)) (d : ℤ) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x| ≤ 1 := by
  refine ⟨by rw [Polynomial.Chebyshev.natDegree_T]; simp, ((sh_iff _ d).mp (sh_T d)).2, ?_⟩
  intro x hx
  have hc : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  have h := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (d : ℤ)
  rw [hc] at h
  rw [h]
  exact Real.abs_cos_le_one _

/-- `x^d` meets the hypotheses of Corollary 10 for every `d`. -/
theorem cor10_hyps_X_pow (d : ℕ) :
    (X ^ d : ℝ[X]).natDegree = d ∧ HasParity (X ^ d : ℝ[X]) (d : ℤ) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(X ^ d : ℝ[X]).eval x| ≤ 1 := by
  refine ⟨natDegree_X_pow d, ((sh_iff _ d).mp (sh_X_pow d)).2, fun x hx => ?_⟩
  rw [eval_pow, eval_X, abs_pow]
  exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)

/-! ### 5. The hypotheses are not trivial -/

theorem not_requirements_two : ¬ Requirements 1 (C 2 * X) := by
  rintro ⟨-, -, h, -⟩
  have := h 1 (by norm_num)
  norm_num at this

/-- `x²` meets every requirement of Corollary 8 for `d = 2` except (iv.c). -/
theorem X_sq_other_reqs :
    (X ^ 2 : ℂ[X]).natDegree = 2 ∧ (X ^ 2 : ℂ[X]).degree ≤ (2 : ℕ) ∧
      HasParity (X ^ 2 : ℂ[X]) ((2 : ℕ) : ℤ) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ‖(X ^ 2 : ℂ[X]).eval (x : ℂ)‖ ≤ 1) ∧
      (∀ x ∈ Iic (-1 : ℝ) ∪ Ici 1, 1 ≤ ‖(X ^ 2 : ℂ[X]).eval (x : ℂ)‖) := by
  refine ⟨natDegree_X_pow 2, degree_X_pow_le 2, ((sh_iff _ 2).mp (sh_X_pow 2)).2, ?_, ?_⟩
  · intro x hx
    simp only [eval_pow, eval_X, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2]
  · intro x hx
    simp only [eval_pow, eval_X, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rcases hx with hx | hx
    · simp only [mem_Iic] at hx; nlinarith
    · simp only [mem_Ici] at hx; nlinarith

/-- (iv.c) cannot be dropped: no `Φ ∈ ℝ²` achieves `x²`, since `P(0)` is a phase. -/
theorem X_sq_not_achieved : ¬ ∃ Φ : Fin 2 → ℝ, Achieves Φ (X ^ 2) := by
  rintro ⟨Φ, hΦ⟩
  have h := (corollary8Values 2 Φ _ hΦ).2 (by decide)
  simp only [eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  exact Complex.exp_ne_zero _ h.symm

/-! ### 6. Lemma 9 on small cases -/

theorem cheb_one (x : ℝ) : reflProd (chebPhases 1) x 0 0 = x := by
  have h : (List.ofFn fun j : Fin 1 => phase (chebPhases 1 j) * R x) = [phase 0 * R x] := by
    simp [chebPhases]
  rw [reflProd, h, List.prod_singleton, phase_mul_apply]
  simp [R]

theorem cheb_two {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    reflProd (chebPhases 2) x 0 0 = 2 * (x : ℂ) ^ 2 - 1 := by
  have hs := sqrt_sq_cast hx
  have h : reflProd (chebPhases 2) x =
      phase (-(Real.pi / 2)) * R x * (phase (Real.pi / 2) * R x) := by
    have h0 : chebPhases 2 0 = -(Real.pi / 2) := by
      simp only [chebPhases, Fin.val_zero, ↓reduceIte]
      push_cast
      ring
    have h1 : chebPhases 2 1 = Real.pi / 2 := by
      simp [chebPhases]
    simp [reflProd, List.ofFn_succ, h0, h1]
  rw [h, Matrix.mul_assoc, phase_mul_apply]
  have e1 : exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
    rw [← exp_neg_half_pi]
    congr 1
    push_cast
    ring
  rw [e1]
  simp only [R, phase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
    add_zero, zero_add]
  rw [exp_half_pi, exp_neg_half_pi]
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (((√(1 - x ^ 2) : ℝ) : ℂ) * ((√(1 - x ^ 2) : ℝ) : ℂ) - (x : ℂ) ^ 2) * hI - hs

end QCertBench.QSPREAL
