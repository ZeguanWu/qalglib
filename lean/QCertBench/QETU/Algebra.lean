import QCertBench.QETU.Statement
import QCertBench.CIRCUIT.Main

/-!
# QETU: the `2 × 2` algebra on one eigenvector

On the plane of an eigenvector, each call of Fig. 1(c) or Fig. 7 is a diagonal `2 × 2` matrix. This
module computes the circuit's `2 × 2` matrix:

* `prodGen D Φ = e^{iφ₀X} ∏_{j=1}^d [D_j e^{iφ_j X}]`, so `uzProd Φ x = prodGen (uzFactor · x) Φ`;
* scalar factors of the `D_j` come out as their product (`prodGen_smul`), which is `1` for the phases
  of controlled `U`, `U†` when `d` is even (`phase_prod_even`);
* `sMat θ = diag(e^{iθ}, e^{−iθ})` is `W_z(cos θ)` when `sin θ ≥ 0` and `W_z^*(cos θ)` when
  `sin θ ≤ 0` (`sMat_of_sin_nonneg`, `sMat_of_sin_nonpos`);
* conjugation by `X` swaps `W_z` and `W_z^*` and fixes `e^{iφX}` (`prodGen_conjX`);
* hence, given (B4), the first column of `prodGen (S(−θ) for odd j, S(θ) for even j) Φ` is
  `(F(cos θ), Q(cos θ) sin θ + iG(cos θ))` for every `θ` (`col0`): the sign gap of (B11) (QETU-6).
-/

namespace QCertBench.QETU

open Matrix Complex QCertBench.QSPSYM QCertBench.CIRCUIT Polynomial Set

noncomputable section

/-- `2 × 2` complex matrices. -/
abbrev M2 : Type :=
  Matrix (Fin 2) (Fin 2) ℂ

/-- `diag(e^{iθ}, e^{−iθ})`. -/
def sMat (θ : ℝ) : M2 :=
  !![exp ((θ : ℂ) * I), 0; 0, exp (-((θ : ℂ) * I))]

/-- `e^{iφ₀X} ∏_{j=1}^d [D_j e^{iφ_j X}]`, `j = 1` on the left. -/
def prodGen {d : ℕ} (D : ℕ → M2) (Φ : Fin (d + 1) → ℝ) : M2 :=
  xRot (Φ 0) * (List.ofFn fun j : Fin d => D (j.val + 1) * xRot (Φ j.succ)).prod

lemma uzProd_eq_prodGen {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    uzProd Φ x = prodGen (fun j => uzFactor j x) Φ :=
  rfl

/-! ## Scalars -/

lemma ofFn_prod_smul {d : ℕ} (s : Fin d → ℂ) (A : Fin d → M2) :
    (List.ofFn fun j => s j • A j).prod = (∏ j, s j) • (List.ofFn A).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      ih (fun j => s j.succ) (fun j => A j.succ), Fin.prod_univ_succ, smul_mul_assoc, mul_smul_comm,
      smul_smul]

lemma prodGen_smul {d : ℕ} (s : ℕ → ℂ) (E : ℕ → M2) (Φ : Fin (d + 1) → ℝ) :
    prodGen (fun j => s j • E j) Φ = (∏ j : Fin d, s (j.val + 1)) • prodGen E Φ := by
  unfold prodGen
  have h : (List.ofFn fun j : Fin d => s (j.val + 1) • E (j.val + 1) * xRot (Φ j.succ)) =
      List.ofFn fun j : Fin d => s (j.val + 1) • (E (j.val + 1) * xRot (Φ j.succ)) := by
    simp only [smul_mul_assoc]
  rw [h, ofFn_prod_smul, mul_smul_comm]

lemma phase_prod_range (c : ℂ) (hc : c ≠ 0) (m : ℕ) :
    ∏ k ∈ Finset.range (2 * m), (if Odd (k + 1) then c else c⁻¹) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      if_pos ⟨m, rfl⟩, if_neg (Nat.not_odd_iff_even.2 ⟨m + 1, by ring⟩), one_mul, mul_inv_cancel₀ hc]

lemma phase_prod_even (c : ℂ) (hc : c ≠ 0) {d : ℕ} (hd : Even d) :
    ∏ j : Fin d, (if Odd (j.val + 1) then c else c⁻¹) = 1 := by
  obtain ⟨m, rfl⟩ := hd
  rw [Fin.prod_univ_eq_prod_range (fun k => if Odd (k + 1) then c else c⁻¹), ← two_mul]
  exact phase_prod_range c hc m

/-! ## Conjugation by `X` -/

lemma pauliX_mul_self : pauliXMat * pauliXMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma xRot_conjX (φ : ℝ) : pauliXMat * xRot φ * pauliXMat = xRot φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, xRot, Matrix.mul_apply, Fin.sum_univ_two]

lemma WzConj_eq (x : ℝ) :
    WzConj x = !![exp (-((Real.arccos x : ℂ) * I)), 0; 0, exp ((Real.arccos x : ℂ) * I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [WzConj, Wz, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]

lemma Wz_conjX (x : ℝ) : pauliXMat * Wz x * pauliXMat = WzConj x := by
  rw [WzConj_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Wz, Matrix.mul_apply, Fin.sum_univ_two]

lemma WzConj_conjX (x : ℝ) : pauliXMat * WzConj x * pauliXMat = Wz x := by
  rw [← Wz_conjX, ← mul_assoc, ← mul_assoc, pauliX_mul_self, one_mul, mul_assoc, pauliX_mul_self,
    mul_one]

lemma ofFn_prod_conjX {d : ℕ} (B : Fin d → M2) :
    (List.ofFn fun j => pauliXMat * B j * pauliXMat).prod =
      pauliXMat * (List.ofFn B).prod * pauliXMat := by
  induction d with
  | zero => simp [pauliX_mul_self]
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih (fun j => B j.succ)]
    calc pauliXMat * B 0 * pauliXMat * (pauliXMat * (List.ofFn fun j => B j.succ).prod * pauliXMat)
        = pauliXMat * B 0 * (pauliXMat * pauliXMat) * (List.ofFn fun j => B j.succ).prod *
            pauliXMat := by simp only [mul_assoc]
      _ = pauliXMat * (B 0 * (List.ofFn fun j => B j.succ).prod) * pauliXMat := by
          rw [pauliX_mul_self, mul_one]; simp only [mul_assoc]

lemma prodGen_conjX {d : ℕ} (D : ℕ → M2) (Φ : Fin (d + 1) → ℝ) :
    prodGen (fun j => pauliXMat * D j * pauliXMat) Φ = pauliXMat * prodGen D Φ * pauliXMat := by
  unfold prodGen
  have h : (List.ofFn fun j : Fin d => pauliXMat * D (j.val + 1) * pauliXMat * xRot (Φ j.succ)) =
      List.ofFn fun j : Fin d => pauliXMat * (D (j.val + 1) * xRot (Φ j.succ)) * pauliXMat := by
    congr 1
    funext j
    conv_lhs => rw [← xRot_conjX (Φ j.succ)]
    calc pauliXMat * D (j.val + 1) * pauliXMat * (pauliXMat * xRot (Φ j.succ) * pauliXMat)
        = pauliXMat * D (j.val + 1) * (pauliXMat * pauliXMat) * xRot (Φ j.succ) * pauliXMat := by
          simp only [mul_assoc]
      _ = _ := by rw [pauliX_mul_self, mul_one]; simp only [mul_assoc]
  rw [h, ofFn_prod_conjX]
  conv_lhs => rw [← xRot_conjX (Φ 0)]
  calc pauliXMat * xRot (Φ 0) * pauliXMat *
        (pauliXMat * (List.ofFn fun j : Fin d => D (j.val + 1) * xRot (Φ j.succ)).prod * pauliXMat)
      = pauliXMat * xRot (Φ 0) * (pauliXMat * pauliXMat) *
          (List.ofFn fun j : Fin d => D (j.val + 1) * xRot (Φ j.succ)).prod * pauliXMat := by
        simp only [mul_assoc]
    _ = _ := by rw [pauliX_mul_self, mul_one]; simp only [mul_assoc]

/-! ## `diag(e^{iθ}, e^{−iθ})` and `W_z` -/

lemma exp_real_mul_I (t : ℝ) : exp ((t : ℂ) * I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

lemma sqrt_one_sub_cos_sq (θ : ℝ) : Real.sqrt (1 - Real.cos θ ^ 2) = |Real.sin θ| := by
  rw [← Real.sin_sq_add_cos_sq θ, add_sub_cancel_right, Real.sqrt_sq_eq_abs]

lemma cos_mem_Icc (θ : ℝ) : Real.cos θ ∈ Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

lemma exp_arccos_of_sin_nonneg {θ : ℝ} (h : 0 ≤ Real.sin θ) :
    exp ((Real.arccos (Real.cos θ) : ℂ) * I) = exp ((θ : ℂ) * I) := by
  rw [exp_real_mul_I, exp_real_mul_I, Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ),
    Real.sin_arccos, sqrt_one_sub_cos_sq, abs_of_nonneg h]

lemma exp_arccos_of_sin_nonpos {θ : ℝ} (h : Real.sin θ ≤ 0) :
    exp ((Real.arccos (Real.cos θ) : ℂ) * I) = exp (-((θ : ℂ) * I)) := by
  rw [← neg_mul, ← ofReal_neg, exp_real_mul_I, exp_real_mul_I,
    Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ), Real.sin_arccos,
    sqrt_one_sub_cos_sq, abs_of_nonpos h, Real.cos_neg, Real.sin_neg]

lemma sMat_of_sin_nonneg {θ : ℝ} (h : 0 ≤ Real.sin θ) :
    sMat θ = Wz (Real.cos θ) ∧ sMat (-θ) = WzConj (Real.cos θ) := by
  have e := exp_arccos_of_sin_nonneg h
  have e' : exp (-((Real.arccos (Real.cos θ) : ℂ) * I)) = exp (-((θ : ℂ) * I)) := by
    rw [exp_neg, e, ← exp_neg]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sMat, Wz, e, e']
  · rw [WzConj_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sMat, e, e']

lemma sMat_of_sin_nonpos {θ : ℝ} (h : Real.sin θ ≤ 0) :
    sMat θ = WzConj (Real.cos θ) ∧ sMat (-θ) = Wz (Real.cos θ) := by
  have e := exp_arccos_of_sin_nonpos h
  have e' : exp (-((Real.arccos (Real.cos θ) : ℂ) * I)) = exp ((θ : ℂ) * I) := by
    rw [exp_neg, e, ← exp_neg, neg_neg]
  refine ⟨?_, ?_⟩
  · rw [WzConj_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sMat, e, e']
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sMat, Wz, e, e']

/-! ## The first column -/

/-- The signal pattern of Figs. 1(c) and 7 on one eigenvector: `S(−θ)` for odd `j`, `S(θ)` for even. -/
def sPattern (θ : ℝ) (j : ℕ) : M2 :=
  if Odd j then sMat (-θ) else sMat θ

lemma zMat_conjX_apply (F G Q : ℝ[X]) (x : ℝ) (i j : Fin 2) :
    (pauliXMat * zMat F G Q x * pauliXMat) i j = zMat F G Q x (1 - i) (1 - j) := by
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, zMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Given (B4), the first column of the circuit's `2 × 2` matrix is
`(F(cos θ), Q(cos θ) sin θ + iG(cos θ))` for every `θ`**: for `sin θ ≥ 0` it is `U_{Φ_z}(cos θ)`,
for `sin θ ≤ 0` it is `X U_{Φ_z}(cos θ) X`. -/
theorem col0 {d : ℕ} (Φ : Fin (d + 1) → ℝ) (F G Q : ℝ[X])
    (hB4 : ∀ x ∈ Icc (-1 : ℝ) 1, uzProd Φ x = zMat F G Q x) (θ : ℝ) :
    prodGen (sPattern θ) Φ 0 0 = ((F.eval (Real.cos θ) : ℝ) : ℂ) ∧
      prodGen (sPattern θ) Φ 1 0 =
        ((Q.eval (Real.cos θ) * Real.sin θ : ℝ) : ℂ) + I * ((G.eval (Real.cos θ) : ℝ) : ℂ) := by
  have hz := hB4 (Real.cos θ) (cos_mem_Icc θ)
  rcases le_total 0 (Real.sin θ) with hs | hs
  · obtain ⟨h1, h2⟩ := sMat_of_sin_nonneg hs
    have hp : sPattern θ = fun j => uzFactor j (Real.cos θ) := by
      funext j
      simp only [sPattern, uzFactor, h1, h2]
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [sqrt_one_sub_cos_sq, abs_of_nonneg hs]
    rw [hp, ← uzProd_eq_prodGen, hz]
    refine ⟨by simp [zMat], ?_⟩
    simp [zMat, hsq]
  · obtain ⟨h1, h2⟩ := sMat_of_sin_nonpos hs
    have hp : sPattern θ = fun j => pauliXMat * uzFactor j (Real.cos θ) * pauliXMat := by
      funext j
      simp only [sPattern, uzFactor, h1, h2]
      split_ifs
      · exact (WzConj_conjX _).symm
      · exact (Wz_conjX _).symm
    rw [hp, prodGen_conjX, ← uzProd_eq_prodGen, hz, zMat_conjX_apply, zMat_conjX_apply]
    simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl]
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = -Real.sin θ := by
      rw [sqrt_one_sub_cos_sq, abs_of_nonpos hs]
    refine ⟨by simp [zMat], ?_⟩
    simp [zMat, hsq]

end

end QCertBench.QETU
