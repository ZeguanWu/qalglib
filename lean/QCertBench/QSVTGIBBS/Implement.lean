import QCertBench.QSVTGIBBS.Core
import QCertBench.QEVT.Main
import QCertBench.APPROXEXP.Main

/-!
# QSVTGIBBS: the implementation of the map (claim `Implement`)

Corollary 64 (item APPROXEXP) at `β/2` gives `P` with `|e^{−(β/2)(1−y)} − P(y)| ≤ ε` on `[−1, 1]`. Then
`Q(x) = P(−x)/(2(1 + ε))` has the same degree and `|Q| ≤ 1/2` on `[−1, 1]`, as Theorem 56 (item QEVT)
needs. For Hermitian `H` with `‖H‖ ≤ 1` the eigenvalues lie in `[−1, 1]`, so
`‖e^{−β(H+I)/2} − 2(1 + ε) Q(H)‖ ≤ ε`; Theorem 56's `‖Q(H) − block(C)‖ ≤ 4d√ε_U` adds `8(1 + ε) d √ε_U`.
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT Polynomial
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- `Q(x) = P(−x)/(2(1 + ε))`. -/
def qpoly (P : ℝ[X]) (ε : ℝ) : ℝ[X] :=
  C ((2 * (1 + ε))⁻¹) * P.comp (-X)

lemma eval_qpoly (P : ℝ[X]) (ε x : ℝ) : (qpoly P ε).eval x = P.eval (-x) / (2 * (1 + ε)) := by
  simp [qpoly, eval_comp, div_eq_inv_mul]

lemma natDegree_qpoly (P : ℝ[X]) {ε : ℝ} (hε : 0 ≤ ε) : (qpoly P ε).natDegree = P.natDegree := by
  have h : (2 * (1 + ε))⁻¹ ≠ 0 := by positivity
  rw [qpoly, natDegree_C_mul h, natDegree_comp, natDegree_neg, natDegree_X, mul_one]

lemma abs_qpoly_le {P : ℝ[X]} {β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (hP : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Real.exp (-β * (1 - y)) - P.eval y| ≤ ε) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(qpoly P ε).eval x| ≤ 1 / 2 := by
  intro x hx
  have hy : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := hP (-x) hy
  have he : Real.exp (-β * (1 - -x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hx.1]
  have hpos := Real.exp_pos (-β * (1 - -x))
  have habs : |P.eval (-x)| ≤ 1 + ε := by
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  rw [eval_qpoly, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + ε)),
    div_le_iff₀ (by positivity)]
  linarith

variable {s : ℕ} {H : Op s} {u : OrthonormalBasis (Qubits s) ℂ (State s)} {E : Qubits s → ℝ}

lemma fn_sub (f g : Qubits s → ℂ) : fn u (f - g) = fn u f - fn u g := by
  rw [fn, fn, fn, show diagonal (f - g) = diagonal f - diagonal g from (diagonal_sub f g).symm,
    Matrix.mul_sub, Matrix.sub_mul]

/-- A real polynomial of `H` in the eigenbasis. -/
lemma aeval_real_eq_fn (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (p : ℝ[X]) :
    aeval H p = fn u fun a => ((p.eval (E a) : ℝ) : ℂ) := by
  rw [← Polynomial.aeval_map_algebraMap ℂ, aeval_eq_fn hE]
  congr 1
  funext a
  rw [eval_map, ← Complex.coe_algebraMap, eval₂_at_apply]

/-- **The approximation of the map**: `‖e^{−β(H+I)/2} − 2(1 + ε) Q(H)‖ ≤ ε` for `‖H‖ ≤ 1`. -/
lemma norm_gibbsMap_sub_le (hH : H.IsHermitian) (hH1 : ‖H‖ ≤ 1) {P : ℝ[X]} {β ε : ℝ}
    (hε : 0 ≤ ε)
    (hP : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Real.exp (-(β / 2) * (1 - y)) - P.eval y| ≤ ε) :
    ‖gibbsMap H β - ((2 * (1 + ε) : ℝ) : ℂ) • aeval H (qpoly P ε)‖ ≤ ε := by
  obtain ⟨u, E, hE⟩ := exists_eigen hH
  rw [gibbsMap_eq hE, aeval_real_eq_fn hE, ← fn_smul, ← fn_sub]
  refine norm_fn_le _ hε fun a => ?_
  have ha : |E a| ≤ 1 := (abs_eigen_le hE a).trans hH1
  have hy : -E a ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [abs_le] at ha
    exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h := hP (-E a) hy
  have e : ((Real.exp (-(β / 2) * (E a + 1)) : ℝ) : ℂ) -
      ((2 * (1 + ε) : ℝ) : ℂ) * (((qpoly P ε).eval (E a) : ℝ) : ℂ) =
      ((Real.exp (-(β / 2) * (1 - -E a)) - P.eval (-E a) : ℝ) : ℂ) := by
    have h1e : (1 + (ε : ℂ)) ≠ 0 := by exact_mod_cast (show (1 + ε : ℝ) ≠ 0 by positivity)
    rw [eval_qpoly]
    push_cast
    field_simp
    ring_nf
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- **The claim `Implement`.** -/
theorem implement : Implement := by
  obtain ⟨K, hK⟩ := APPROXEXP.corollary64
  refine ⟨K, K + 3, fun a s β ε hβ hε hε2 => ?_⟩
  obtain ⟨P, hdeg, hP⟩ := hK (β / 2) ε (by positivity) hε hε2
  have hQ := abs_qpoly_le (by positivity : 0 < β / 2) hε.le hP
  obtain ⟨C, hU, hCU, -, -, -, -, hC⟩ :=
    QEVT.theorem56 a s (qpoly P ε).natDegree (qpoly P ε) rfl hQ
  have hdq : (qpoly P ε).natDegree = P.natDegree := natDegree_qpoly P hε.le
  -- the logarithm
  set L := Real.log (1 / ε) with hL
  have hL2 : Real.log 2 ≤ L := by
    rw [hL]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hLpos : 0 < L := by linarith
  have hsqrt : 0 < Real.sqrt (max (β / 2) L * L) :=
    Real.sqrt_pos.2 (mul_pos (lt_of_lt_of_le hLpos (le_max_right _ _)) hLpos)
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push_neg at hneg
    have : K * Real.sqrt (max (β / 2) L * L) < 0 := mul_neg_of_neg_of_pos hneg hsqrt
    have h0 : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
    linarith
  refine ⟨(qpoly P ε).natDegree, C, by rw [hdq]; exact hdeg, fun hβ1 => ?_, hU, hCU,
    fun εU H U hBE hH hH1 => ?_⟩
  · -- `max(d, 2) ≤ (K + 3)√β ln(1/ε)` for `β ≥ 1`
    have hmax : max (β / 2) L * L ≤ β * L * L := by
      apply mul_le_mul_of_nonneg_right _ hLpos.le
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith
    have hsq : Real.sqrt (max (β / 2) L * L) ≤ Real.sqrt β * L := by
      calc Real.sqrt (max (β / 2) L * L) ≤ Real.sqrt (β * L * L) := Real.sqrt_le_sqrt hmax
        _ = Real.sqrt β * L := by
          rw [mul_assoc, Real.sqrt_mul (by linarith), Real.sqrt_mul_self hLpos.le]
    have hb : 1 ≤ Real.sqrt β := by rw [Real.one_le_sqrt]; exact hβ1
    have hd : ((qpoly P ε).natDegree : ℝ) ≤ (K + 3) * Real.sqrt β * L := by
      rw [hdq]
      calc (P.natDegree : ℝ) ≤ K * Real.sqrt (max (β / 2) L * L) := hdeg
        _ ≤ K * (Real.sqrt β * L) := mul_le_mul_of_nonneg_left hsq hK0
        _ ≤ (K + 3) * Real.sqrt β * L := by nlinarith [Real.sqrt_nonneg β]
    have h2 : (2 : ℝ) ≤ (K + 3) * Real.sqrt β * L := by nlinarith
    rw [Nat.cast_max]
    exact max_le hd (by exact_mod_cast h2)
  · have h56 := hC 1 εU H U hBE hH (by simpa using hH1) 0 le_rfl
    obtain ⟨hunit, -, -, hnorm⟩ := h56
    simp only [inv_one, one_smul, div_one, add_zero, Complex.ofReal_one] at hnorm
    refine ⟨hunit, by positivity, by positivity, ?_⟩
    have happrox := norm_gibbsMap_sub_le hH hH1 hε.le hP
    set B := BLOCKENC.block (Circuit.eval (QEVT.Sym.mat U) C)
    set Q := aeval H (qpoly P ε)
    have hsplit : gibbsMap H β - ((2 * (1 + ε) : ℝ) : ℂ) • B =
        (gibbsMap H β - ((2 * (1 + ε) : ℝ) : ℂ) • Q) + ((2 * (1 + ε) : ℝ) : ℂ) • (Q - B) := by
      rw [smul_sub]; abel
    calc ‖gibbsMap H β - ((2 * (1 + ε) : ℝ) : ℂ) • B‖
        ≤ ‖gibbsMap H β - ((2 * (1 + ε) : ℝ) : ℂ) • Q‖ + ‖((2 * (1 + ε) : ℝ) : ℂ) • (Q - B)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ε + 2 * (1 + ε) * (4 * (qpoly P ε).natDegree * Real.sqrt εU) := by
          gcongr
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          gcongr
      _ = ε + 8 * (1 + ε) * (qpoly P ε).natDegree * Real.sqrt εU := by ring

end

end QCertBench.QSVTGIBBS
