import QAlgLib.LIUQDRIFT.FlatSplit
import QAlgLib.LIUQDRIFT.SignPatterns
import QAlgLib.MATCONC3.Main

/-!
# LIUQDRIFT, part 2: the diagonal part of Eq. (12), by Fact 1

`Liu26` (arXiv:2610.18589v1), App. B1, p. 15, (B1). The paper: "`K_yy` has the law of
`N⁻¹σᵀ Re(G) σ` …, so Fact 1 gives … `‖diag(K)‖ ≤ C(√(ℓ/N) + ℓ/N)` except with probability `δ/2`."

Here the same sign vector `σ` is used for every `y`: `σᵀ A_y σ = N Re K_yy` (`quad_eq`) for the real
matrix `A_y = (N Re(F_ya G_ab F_by))_{ab}` (`quadMat`), which is `Re(G)` conjugated by the `±1` diagonal
`√N F_{y·}`. Its trace is `Re tr G = Re tr H = 0` (`trace_quadMat`), `‖A_y‖_F² ≤ ‖G‖_F² ≤ N‖H‖²`
(`frobSq_quadMat_le`), and `K_yy` is real because `K` is Hermitian (`norm_kMat_diag`).

**Local step (recorded in `ITEM.md`).** For `‖A_y‖` this file uses `‖A_y‖ ≤ ‖A_y‖_F ≤ √N ‖H‖` where the
paper uses `‖Re G‖ ≤ ‖H‖`, and Fact 1 is applied at `t = √N ‖H‖ u`, `u = 1 + Λ/c`. This gives
`|K_yy| ≤ ‖H‖ u/√N` except with probability `2e^{−Λ}` (`prob_diag_entry_le`): the paper's bound
`2Cℓ/√N` of (B1) in the form it is used, without the intermediate `C(√(ℓ/N) + ℓ/N)`, whose step
`√(ℓ/N) ≤ ℓ/√N` needs `ℓ ≥ 1`.
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory ProbabilityTheory Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator
open QAlgLib.MATCONC (IsRademacherFamily)

noncomputable section

/-! ## The constant of Fact 1 -/

/-- The constant `c` of Fact 1 (item MATCONC3 proves it with `c = 1/64`), fixed once. -/
def cHW : ℝ := Classical.choose MATCONC3.hansonWright.{0, 0}

lemma cHW_pos : 0 < cHW := (Classical.choose_spec MATCONC3.hansonWright.{0, 0}).1

lemma cHW_spec (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ι : Type) [Fintype ι] [DecidableEq ι] (σ : ι → Ω → ℝ) (hσ : IsRademacherFamily P σ)
    (A : Matrix ι ι ℝ) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t < |(fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace|} ≤
      2 * Real.exp (-(cHW * min (t ^ 2 / MATCONC2.frobSq A) (t / ‖A‖))) :=
  (Classical.choose_spec MATCONC3.hansonWright.{0, 0}).2 Ω P ι σ hσ A t ht

variable {n : ℕ}

/-! ## `K` is Hermitian -/

/-- `F` is Hermitian: `F† = F† F F = F`. -/
lemma walsh_conjTranspose (n : ℕ) : (COUNT.walsh n)ᴴ = COUNT.walsh n := by
  have h := (mem_unitaryGroup_iff').1 (BLOCKFLAT.walsh_unitary n)
  rw [star_eq_conjTranspose] at h
  calc (COUNT.walsh n)ᴴ = (COUNT.walsh n)ᴴ * (COUNT.walsh n * COUNT.walsh n) := by
        rw [BLOCKFLAT.walsh_mul_self, Matrix.mul_one]
    _ = COUNT.walsh n := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

lemma signLayer_conjTranspose (s : Qubits n → ℝ) : (signLayer s)ᴴ = signLayer s := by
  rw [signLayer, BOOLORCL.signOracle, diagonal_conjTranspose]
  congr 1
  funext x
  simp

lemma kMat_isHermitian (s : Qubits n → ℝ) {H : Op n} (hH : H.IsHermitian) :
    (kMat s H).IsHermitian := by
  show (kMat s H)ᴴ = kMat s H
  unfold kMat
  simp only [conjTranspose_mul, walsh_conjTranspose, signLayer_conjTranspose, hH.eq,
    Matrix.mul_assoc]

/-- `K_yy` is real, so `|K_yy| = |Re K_yy|`. -/
lemma norm_kMat_diag (s : Qubits n → ℝ) {H : Op n} (hH : H.IsHermitian) (y : Qubits n) :
    ‖kMat s H y y‖ = |(kMat s H y y).re| := by
  have him : (kMat s H y y).im = 0 := Complex.conj_eq_iff_im.1 ((kMat_isHermitian s hH).apply y y)
  have e : kMat s H y y = ((kMat s H y y).re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

/-! ## `K_yy` as a quadratic form in the signs -/

/-- `K_yy = ∑_{a,b} σ_a σ_b F_ya G_ab F_by`. -/
lemma kMat_apply_self (s : Qubits n → ℝ) (H : Op n) (y : Qubits n) :
    kMat s H y y = ∑ a, ∑ b, ((s a * s b : ℝ) : ℂ) *
      (COUNT.walsh n y a * (COUNT.walsh n * H * COUNT.walsh n) a b * COUNT.walsh n b y) := by
  unfold kMat
  generalize COUNT.walsh n * H * COUNT.walsh n = G
  simp only [Matrix.mul_apply, signLayer, BOOLORCL.signOracle, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

/-- `A_y`: entry `(a, b)` is `N Re(F_ya G_ab F_by)`, so that `σᵀ A_y σ = N Re K_yy`. -/
def quadMat (H : Op n) (y : Qubits n) : Matrix (Qubits n) (Qubits n) ℝ :=
  Matrix.of fun a b =>
    2 ^ n * (COUNT.walsh n y a * (COUNT.walsh n * H * COUNT.walsh n) a b * COUNT.walsh n b y).re

lemma quad_eq (H : Op n) (y : Qubits n) (s : Qubits n → ℝ) :
    s ⬝ᵥ (quadMat H y *ᵥ s) = 2 ^ n * (kMat s H y y).re := by
  rw [kMat_apply_self, Complex.re_sum, Finset.mul_sum]
  simp only [dotProduct, mulVec, quadMat, Matrix.of_apply, Complex.re_sum, Complex.re_ofReal_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `F_xy F_yx = 1/N`. -/
lemma walsh_mul_walsh_symm (x y : Qubits n) :
    COUNT.walsh n x y * COUNT.walsh n y x = (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ := by
  have hs : ∑ i, (y i : ℕ) * (x i : ℕ) = ∑ i, (x i : ℕ) * (y i : ℕ) :=
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  rw [BLOCKFLAT.walsh_apply, BLOCKFLAT.walsh_apply, hs]
  generalize ∑ i, (x i : ℕ) * (y i : ℕ) = k
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have h2 : ((√((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * ((√((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ =
      (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  calc ((√((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * (-1) ^ k * (((√((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * (-1) ^ k)
      = (((√((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * ((√((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
          (((-1 : ℂ) ^ k) * (-1) ^ k) := by ring
    _ = (((2 : ℝ) ^ n : ℝ) : ℂ)⁻¹ := by rw [h2, h1, mul_one]

/-- `tr A_y = Re tr G = Re tr H = 0`. -/
lemma trace_quadMat {H : Op n} (htr : H.trace = 0) (y : Qubits n) : (quadMat H y).trace = 0 := by
  have hG : (COUNT.walsh n * H * COUNT.walsh n).trace = H.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, BLOCKFLAT.walsh_mul_self, Matrix.one_mul]
  have hN : (2 : ℝ) ^ n ≠ 0 := by positivity
  have e : ∀ a, quadMat H y a a = ((COUNT.walsh n * H * COUNT.walsh n) a a).re := by
    intro a
    rw [quadMat, Matrix.of_apply]
    rw [show COUNT.walsh n y a * (COUNT.walsh n * H * COUNT.walsh n) a a * COUNT.walsh n a y =
        (COUNT.walsh n y a * COUNT.walsh n a y) * (COUNT.walsh n * H * COUNT.walsh n) a a by ring,
      walsh_mul_walsh_symm, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← mul_assoc,
      mul_inv_cancel₀ hN, one_mul]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.sum_congr rfl fun a _ => e a, ← Complex.re_sum]
  change (COUNT.walsh n * H * COUNT.walsh n).trace.re = 0
  rw [hG, htr, Complex.zero_re]

lemma norm_walsh_apply (x y : Qubits n) : ‖COUNT.walsh n x y‖ = (√((2 : ℝ) ^ n))⁻¹ := by
  rw [BLOCKFLAT.walsh_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, norm_neg, norm_one, one_pow, mul_one]

lemma norm_G_le (H : Op n) : ‖COUNT.walsh n * H * COUNT.walsh n‖ ≤ ‖H‖ := by
  have hF := norm_walsh_le n
  calc ‖COUNT.walsh n * H * COUNT.walsh n‖ ≤ ‖COUNT.walsh n‖ * ‖H‖ * ‖COUNT.walsh n‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖H‖ * 1 := by gcongr
    _ = ‖H‖ := by ring

/-- `‖A_y‖_F² ≤ ‖G‖_F² ≤ N ‖H‖²`. -/
lemma frobSq_quadMat_le (H : Op n) (y : Qubits n) :
    MATCONC2.frobSq (quadMat H y) ≤ 2 ^ n * ‖H‖ ^ 2 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hs : (√((2 : ℝ) ^ n))⁻¹ * (√((2 : ℝ) ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hN.le]
  have hterm : ∀ a b, quadMat H y a b ^ 2 ≤ ‖(COUNT.walsh n * H * COUNT.walsh n) a b‖ ^ 2 := by
    intro a b
    rw [quadMat, Matrix.of_apply]
    set g := ‖(COUNT.walsh n * H * COUNT.walsh n) a b‖
    have h1 : |(COUNT.walsh n y a * (COUNT.walsh n * H * COUNT.walsh n) a b *
        COUNT.walsh n b y).re| ≤ g / 2 ^ n := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_walsh_apply, norm_walsh_apply]
      calc (√((2 : ℝ) ^ n))⁻¹ * g * (√((2 : ℝ) ^ n))⁻¹
          = ((√((2 : ℝ) ^ n))⁻¹ * (√((2 : ℝ) ^ n))⁻¹) * g := by ring
        _ = g / 2 ^ n := by rw [hs, inv_mul_eq_div]
    have h2 : |2 ^ n * (COUNT.walsh n y a * (COUNT.walsh n * H * COUNT.walsh n) a b *
        COUNT.walsh n b y).re| ≤ g := by
      rw [abs_mul, abs_of_pos hN]
      calc 2 ^ n * |(COUNT.walsh n y a * (COUNT.walsh n * H * COUNT.walsh n) a b *
            COUNT.walsh n b y).re| ≤ 2 ^ n * (g / 2 ^ n) := by gcongr
        _ = g := by field_simp
    calc (2 ^ n * (COUNT.walsh n y a * (COUNT.walsh n * H * COUNT.walsh n) a b *
          COUNT.walsh n b y).re) ^ 2
        = |2 ^ n * (COUNT.walsh n y a * (COUNT.walsh n * H * COUNT.walsh n) a b *
            COUNT.walsh n b y).re| ^ 2 := (sq_abs _).symm
      _ ≤ g ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  calc MATCONC2.frobSq (quadMat H y) = ∑ a, ∑ b, quadMat H y a b ^ 2 := rfl
    _ ≤ ∑ a, ∑ b, ‖(COUNT.walsh n * H * COUNT.walsh n) a b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ ≤ Fintype.card (Qubits n) * ‖COUNT.walsh n * H * COUNT.walsh n‖ ^ 2 := sum_sum_norm_sq_le _
    _ ≤ 2 ^ n * ‖H‖ ^ 2 := by
        rw [DENSITY.card_qubits]
        push_cast
        gcongr
        exact norm_G_le H

/-! ## Fact 1 for one diagonal entry, and the union over `y` -/

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **One diagonal entry** (`Liu26` (B1), by Fact 1): `|K_yy| ≤ h u/√N`, `u = 1 + Λ/c`, except with
probability `2e^{−Λ}`. -/
lemma prob_diag_entry_le {σ : Qubits n → Ω → ℝ} (hσ : IsRademacherFamily μ σ) {H : Op n}
    (hH : H.IsHermitian) (htr : H.trace = 0) {h : ℝ} (hh : ‖H‖ ≤ h) (h0 : 0 < h) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (y : Qubits n) :
    μ.real {ω | h * (1 + Λ / cHW) / √((2 : ℝ) ^ n) < ‖kMat (fun x => σ x ω) H y y‖} ≤
      2 * Real.exp (-Λ) := by
  set Q := quadMat H y with hQdef
  set u := 1 + Λ / cHW with hu
  have hc := cHW_pos
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hsN : 0 < √((2 : ℝ) ^ n) := Real.sqrt_pos.2 hN
  have hu1 : 1 ≤ u := by
    have := div_nonneg hΛ hc.le
    linarith
  set t := √((2 : ℝ) ^ n) * h * u with ht
  have ht0 : 0 ≤ t := by positivity
  have hsub : {ω | h * u / √((2 : ℝ) ^ n) < ‖kMat (fun x => σ x ω) H y y‖} ⊆
      {ω | t < |(fun i => σ i ω) ⬝ᵥ (Q *ᵥ fun i => σ i ω) - Q.trace|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hQdef, trace_quadMat htr, sub_zero, quad_eq, abs_mul, abs_of_pos hN,
      ← norm_kMat_diag _ hH]
    have e : (2 : ℝ) ^ n = √((2 : ℝ) ^ n) * √((2 : ℝ) ^ n) := (Real.mul_self_sqrt hN.le).symm
    calc t = √((2 : ℝ) ^ n) * √((2 : ℝ) ^ n) * (h * u / √((2 : ℝ) ^ n)) := by
          rw [ht]
          field_simp
      _ < √((2 : ℝ) ^ n) * √((2 : ℝ) ^ n) * ‖kMat (fun x => σ x ω) H y y‖ := by gcongr
      _ = 2 ^ n * ‖kMat (fun x => σ x ω) H y y‖ := by rw [← e]
  refine (measureReal_mono hsub).trans ?_
  by_cases hF : MATCONC2.frobSq Q = 0
  · have hQ : Q = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg (Q a b)).1 hF
      ext a b
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (Q a b)).1
        (h1 a (Finset.mem_univ a)) b (Finset.mem_univ b)
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    have hempty : {ω | t < |(fun i => σ i ω) ⬝ᵥ (Q *ᵥ fun i => σ i ω) - Q.trace|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hQ, zero_mulVec, dotProduct_zero, trace_zero, sub_zero, abs_zero]
      exact ht0
    rw [hempty, measureReal_empty]
    positivity
  · have hFpos : 0 < MATCONC2.frobSq Q := lt_of_le_of_ne (MATCONC3.frobSq_nonneg Q) (Ne.symm hF)
    have hQpos : 0 < ‖Q‖ := norm_pos_iff.2 fun hQ => hF (by
      rw [hQ]
      simp [MATCONC2.frobSq])
    have hFle : MATCONC2.frobSq Q ≤ 2 ^ n * h ^ 2 :=
      (frobSq_quadMat_le H y).trans (by gcongr)
    have hQle : ‖Q‖ ≤ √((2 : ℝ) ^ n) * h := by
      refine normR_le_of_frob Q (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt hN.le]
      exact hFle
    have ht2 : t ^ 2 = 2 ^ n * h ^ 2 * u ^ 2 := by
      rw [ht, mul_pow, mul_pow, Real.sq_sqrt hN.le]
    have hm1 : u ^ 2 ≤ t ^ 2 / MATCONC2.frobSq Q := by
      rw [le_div_iff₀ hFpos, ht2]
      have : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith
    have hm2 : u ≤ t / ‖Q‖ := by
      rw [le_div_iff₀ hQpos, ht]
      have : 0 ≤ u := by linarith
      nlinarith
    have hmin : u ≤ min (t ^ 2 / MATCONC2.frobSq Q) (t / ‖Q‖) :=
      le_min ((by nlinarith : u ≤ u ^ 2).trans hm1) hm2
    have key : Λ ≤ cHW * min (t ^ 2 / MATCONC2.frobSq Q) (t / ‖Q‖) := by
      have h1 : cHW * u = cHW + Λ := by
        rw [hu]
        field_simp
      have h2 := mul_le_mul_of_nonneg_left hmin hc.le
      linarith
    refine (cHW_spec Ω μ (Qubits n) σ hσ Q t ht0).trans ?_
    have := Real.exp_le_exp.2 (neg_le_neg key)
    linarith

/-- **The diagonal part** (`Liu26` (B1)): `max_y |K_yy| ≤ h u/√N`, except with probability
`2N e^{−Λ}`. -/
lemma prob_diag_le {σ : Qubits n → Ω → ℝ} (hσ : IsRademacherFamily μ σ) {H : Op n}
    (hH : H.IsHermitian) (htr : H.trace = 0) {h : ℝ} (hh : ‖H‖ ≤ h) (h0 : 0 < h) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    μ.real {ω | ¬∀ y, ‖kMat (fun x => σ x ω) H y y‖ ≤ h * (1 + Λ / cHW) / √((2 : ℝ) ^ n)} ≤
      2 ^ n * (2 * Real.exp (-Λ)) := by
  have e : {ω | ¬∀ y, ‖kMat (fun x => σ x ω) H y y‖ ≤ h * (1 + Λ / cHW) / √((2 : ℝ) ^ n)} =
      ⋃ y, {ω | h * (1 + Λ / cHW) / √((2 : ℝ) ^ n) < ‖kMat (fun x => σ x ω) H y y‖} := by
    ext ω
    simp [not_le]
  rw [e]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ y, μ.real {ω | h * (1 + Λ / cHW) / √((2 : ℝ) ^ n) < ‖kMat (fun x => σ x ω) H y y‖}
      ≤ ∑ _y : Qubits n, 2 * Real.exp (-Λ) :=
        Finset.sum_le_sum fun y _ => prob_diag_entry_le hσ hH htr hh h0 hΛ y
    _ = 2 ^ n * (2 * Real.exp (-Λ)) := by
        rw [Finset.sum_const, Finset.card_univ, DENSITY.card_qubits, nsmul_eq_mul]
        push_cast
        ring

end

end QAlgLib.LIUQDRIFT
