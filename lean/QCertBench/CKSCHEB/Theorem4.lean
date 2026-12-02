import QCertBench.CKSCHEB.Orders

/-!
# CKSCHEB: Theorem 4, query part, in uses of `𝒫_B`, `U` and `V`

CKS p. 21: Corollary 10 (item QLSFROMAPPROX's `cor10`) with `f = 1/x` on `D_κ` (`|1/x| ≥ 1`, the spectrum in `D_κ`:
`one_le_abs_inv`, `spectrum_subset`), the precision `ε/4` (`combo_close`), the coefficients `α_j > 0`
(`Sanity.coeffs_pos`) and the SELECT unitaries with the blocks `T_j(A)` (`isBlockOf_walkBlocks`). The target
`f(A)|b⟩/‖f(A)|b⟩‖` is `|x⟩` (`invCase`); Corollary 10's bounds `2 qsearchConst c · α/‖A⁻¹|b⟩‖` (and `4 …` for `V`,
`80 qsearchConst c · α` for the worst case) are at most `C qsearchConst c · κL` by `‖A⁻¹|b⟩‖ ≥ 1` and `orders`, with
`C = 80C₀ + C₀² + 1`.
-/

namespace QCertBench.CKSCHEB

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT QCertBench.QLSFROMAPPROX Matrix MeasureTheory
open scoped ENNReal

universe v

noncomputable section

/-- **CKS Theorem 4, query part, in uses of `𝒫_B`, `U`, `V`.** -/
theorem theorem4 : Theorem4.{v} := by
  obtain ⟨C₀, hC₀, hord⟩ := orders
  refine ⟨80 * C₀ + C₀ ^ 2 + 1, by positivity, ?_⟩
  intro c hc1 hc2 s κ ε A hA d ν r hQ hin hε hε2 m t e UT hUT hTI hKm PB U V b hPB hU hV hVk hsel hb
  dsimp only
  have hκ : 1 ≤ κ := hQ.1
  have hd : 0 < d := hin.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hαo, hjo⟩ := hord κ ε d hκ hd hε hε2
  obtain ⟨-, hL⟩ := logL_gt hκ hd hε hε2
  set L := Real.log (d * κ / ε) with hLdef
  set α := normOne (coeffs κ d ε) with hαdef
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hQ0 : 0 < AAUNK.qsearchConst c := AAUNK.Sanity.qsearchConst_pos hc1 hc2
  have hκL : 0 ≤ κ * L := by positivity
  have hsize : 0 < m + (t + s) := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_sum] at hc
    have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rcases Nat.eq_zero_or_pos (t + s) with h0 | h0
    · rw [h0, pow_zero] at hc
      nlinarith
    · omega
  have hblk := isBlockOf_walkBlocks e hA hin hUT hTI κ ε
  have hclose := combo_close (d := d) hκ hd hε hε2
  obtain ⟨hMb, hF1, hxt, hprog, hruns⟩ := cor10.{v} c hc1 hc2 (numTerms κ d ε) m t s (coeffs κ d ε)
    (fun j => chebTerm d j) (fun x => 1 / x) (APPROXINV.domainD κ) (ε / 4) A hA (walkBlocks e UT d A ν r κ ε)
    hsize hKm (Sanity.coeffs_pos hd) (spectrum_subset hQ) (fun x hx => one_le_abs_inv hκ hx) (by positivity)
    (by linarith) hclose (Sanity.walkBlocks_mem_unitaryGroup e hin hUT κ ε) hblk PB U V b hPB hU hV hVk hsel hb
  have hsol := ((invCase κ hκ).2 s A hA hQ).2.2.1 b
  have hxt' : ‖unitOf (act (lcu (coeffs κ d ε) fun j => funOf hA (chebTerm d j)) b) -
      unitOf (act (funOf hA fun x => ((1 / x : ℝ) : ℂ)) b)‖ ≤ 4 * (ε / 4) := hxt
  rw [hsol] at hxt'
  have hF1' : 1 ≤ ‖act (funOf hA fun x => ((1 / x : ℝ) : ℂ)) b‖ := hF1
  set Fb := ‖act (funOf hA fun x => ((1 / x : ℝ) : ℂ)) b‖ with hFb
  have hratio : α / Fb ≤ α := div_le_self hα0 hF1'
  set K := 80 * C₀ + C₀ ^ 2 + 1 with hKdef
  set Q := AAUNK.qsearchConst c with hQdef
  have hsq : 0 ≤ C₀ ^ 2 := sq_nonneg _
  have h1K : C₀ ≤ K := by linarith
  have h2K : 2 * C₀ ≤ K := by linarith
  have h80K : 80 * C₀ ≤ K := by linarith
  have hq : α / Fb ≤ C₀ * (κ * L) := hratio.trans hαo
  have hQκL : 0 ≤ Q * (κ * L) := mul_nonneg hQ0.le hκL
  have hB1 : 2 * Q * (α / Fb) ≤ K * Q * (κ * L) := by
    calc 2 * Q * (α / Fb) ≤ 2 * Q * (C₀ * (κ * L)) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 2 * C₀ * (Q * (κ * L)) := by ring
      _ ≤ K * (Q * (κ * L)) := mul_le_mul_of_nonneg_right h2K hQκL
      _ = K * Q * (κ * L) := by ring
  have hB4 : 4 * Q * (α / Fb) ≤ 2 * (K * Q * (κ * L)) := by
    calc 4 * Q * (α / Fb) ≤ 4 * Q * (C₀ * (κ * L)) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 2 * (2 * C₀ * (Q * (κ * L))) := by ring
      _ ≤ 2 * (K * (Q * (κ * L))) := by
          have := mul_le_mul_of_nonneg_right h2K hQκL
          linarith
      _ = 2 * (K * Q * (κ * L)) := by ring
  have hB2 : 80 * Q * α ≤ K * Q * (κ * L) := by
    calc 80 * Q * α ≤ 80 * Q * (C₀ * (κ * L)) := mul_le_mul_of_nonneg_left hαo (by positivity)
      _ = 80 * C₀ * (Q * (κ * L)) := by ring
      _ ≤ K * (Q * (κ * L)) := mul_le_mul_of_nonneg_right h80K hQκL
      _ = K * Q * (κ * L) := by ring
  refine ⟨hblk, hclose, normOne_coeffs_le hd, ?_, ?_, ?_, hMb, by linarith, hprog, ?_⟩
  · exact hαo.trans (mul_le_mul_of_nonneg_right h1K hκL)
  · have h0 : 0 ≤ (d : ℝ) * κ * L := by positivity
    exact hjo.trans (mul_le_mul_of_nonneg_right h1K h0)
  · have hj0 : 0 ≤ 2 * (jPar κ d ε : ℝ) + 1 := by positivity
    have h0 : 0 ≤ (d : ℝ) * κ * L := by positivity
    calc α * (2 * (jPar κ d ε : ℝ) + 1) ≤ (C₀ * (κ * L)) * (C₀ * (d * κ * L)) :=
          mul_le_mul hαo hjo hj0 (by positivity)
      _ = C₀ ^ 2 * (d * κ ^ 2 * L ^ 2) := by ring
      _ ≤ K * (d * κ ^ 2 * L ^ 2) := by
          gcongr
          linarith
  intro Ω _ P _ rounds hrun
  obtain ⟨hae, hPBe, hUe, hVe, hwc⟩ := hruns Ω P rounds hrun
  refine ⟨hae, hPBe.trans (ENNReal.ofReal_le_ofReal hB1), hUe.trans (ENNReal.ofReal_le_ofReal hB1),
    hVe.trans (ENNReal.ofReal_le_ofReal hB4), hwc.trans (measure_mono ?_)⟩
  rintro ω ⟨h1, h2, h3, h4⟩
  have hB := ENNReal.ofReal_le_ofReal hB2
  exact ⟨h1.trans hB, h2.trans hB, h3.trans hB, h4⟩

end

end QCertBench.CKSCHEB
