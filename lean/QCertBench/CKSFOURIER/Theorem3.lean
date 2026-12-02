import QCertBench.CKSFOURIER.Terms
import QCertBench.FOURIER1X.Lemma11
import QCertBench.AAUNK.Sanity

/-!
# CKSFOURIER: Theorem 3 from Corollary 10 and Lemma 11

CKS p. 12: "We implement `h(A)` using Corollary 10." Item FOURIER1X's `Lemma11Terms` at `ε/4` gives `J, K, Δ_y, Δ_z`
with `h` `ε/4`-close to `1/x` on `D_κ`, evolution times `O(κ log(κ/ε))` and `α = O(κ√log(κ/ε))`. The terms of
`Terms.lean` write `h` as `Σ_i α_iT_i` with `α_i > 0`. Item QLSFROMAPPROX's `Cor10` (Lemma 7's QSearch and
Proposition 9) and `InvCase` (`f(x) = 1/x` on `D_κ`, `‖A⁻¹|b⟩‖ ≥ 1`, the target is QLSP's `solState`) then give the
claims, with Proposition 9's `4 · ε/4 = ε`, and `log(4κ/ε) ≤ 3 log(κ/ε)` absorbed into the constant.

`theorem3_of` takes `Cor10` and `InvCase` as arguments, item QLSFROMAPPROX's claims (accepted 2026-11-14);
`Main.lean` applies it to that item's `statement`.
-/

namespace QCertBench.CKSFOURIER

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT QCertBench.FOURIER1X Matrix MeasureTheory
open scoped ENNReal

noncomputable section

/-- `log(4κ/ε) ≤ 3 log(κ/ε)` for `κ ≥ 1` and `0 < ε < 1/2` (then `κ/ε ≥ 2`). -/
lemma log_four_le {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Real.log (κ / (ε / 4)) ≤ 3 * Real.log (κ / ε) := by
  have h2 : 2 ≤ κ / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog2 : Real.log 2 ≤ Real.log (κ / ε) := Real.log_le_log (by norm_num) h2
  have he : κ / (ε / 4) = 4 * (κ / ε) := by field_simp
  rw [he, Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith

lemma log_ratio_pos {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : 0 < Real.log (κ / ε) := by
  apply Real.log_pos
  rw [lt_div_iff₀ hε0]
  linarith

lemma sqrt_three_le : Real.sqrt 3 ≤ 3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-- **CKS Theorem 3**, from Corollary 10 and the case `f(x) = 1/x` (item QLSFROMAPPROX) and Lemma 11 (item
FOURIER1X). -/
theorem theorem3_of.{v} (hCor : QLSFROMAPPROX.Cor10.{v}) (hInv : QLSFROMAPPROX.InvCase) : Theorem3.{v} := by
  obtain ⟨CF, hCF, hF⟩ := FOURIER1X.lemma11Terms
  refine ⟨3 * CF, by positivity, fun c hc1 hc2 κ ε hκ hε0 hε1 => ?_⟩
  obtain ⟨J, K, Δy, Δz, hJ, hK, hy, hz, -, hclose, htimes, hsum⟩ :=
    hF κ (ε / 4) hκ (by positivity) (by linarith)
  have hL4 := log_four_le hκ hε0 hε1
  have hlog := log_ratio_pos hκ hε0 hε1
  have hκ0 : 0 < κ := by linarith
  -- the coefficient sum
  have hαL : ∑ i : Fin (nTerms J K), lcuCoeff K Δy Δz i ≤
      3 * CF * (κ * Real.sqrt (Real.log (κ / ε))) := by
    rw [sum_lcuCoeff]
    calc coeffSum J K Δy Δz ≤ CF * (κ * Real.sqrt (Real.log (κ / (ε / 4)))) := hsum
      _ ≤ CF * (κ * Real.sqrt (3 * Real.log (κ / ε))) := by gcongr
      _ = CF * (κ * (Real.sqrt 3 * Real.sqrt (Real.log (κ / ε)))) := by
          rw [Real.sqrt_mul (by norm_num)]
      _ ≤ CF * (κ * (3 * Real.sqrt (Real.log (κ / ε)))) := by
          gcongr
          exact sqrt_three_le
      _ = 3 * CF * (κ * Real.sqrt (Real.log (κ / ε))) := by ring
  refine ⟨J, K, Δy, Δz, hJ, hK, hy, hz, fun i hi => ?_, hαL, ?_⟩
  · -- the evolution times
    have h := htimes (termJ K i) (Finset.mem_range.2 (termJ_lt hK hi)) (termK K i) (termK_mem hK i)
    calc |simTime K Δy Δz i| = |gridY Δy (termJ K i) * gridZ Δz (termK K i)| := rfl
      _ ≤ CF * (κ * Real.log (κ / (ε / 4))) := h
      _ ≤ CF * (κ * (3 * Real.log (κ / ε))) := by gcongr
      _ = 3 * CF * (κ * Real.log (κ / ε)) := by ring
  · intro m t s A hA Us PB U V b hQ _ hsz hKm hUs hblk hPB hU hV hVk hsel hPBk
    have hαpos : ∀ i : Fin (nTerms J K), 0 < lcuCoeff K Δy Δz i := fun i => lcuCoeff_pos hy hz i
    obtain ⟨hDom, hInvA⟩ := hInv κ hκ
    obtain ⟨hspec, -, hsol, -⟩ := hInvA s A hA hQ
    have hclose' : ∀ x ∈ APPROXINV.domainD κ,
        ‖(((fun x : ℝ => 1 / x) x : ℝ) : ℂ) -
          ∑ i : Fin (nTerms J K), (lcuCoeff K Δy Δz i : ℂ) * (fun i : Fin (nTerms J K) => lcuTerm K Δy Δz i) i x‖ ≤
          ε / 4 := by
      intro x hx
      simp only []
      rw [sum_coeff_term J K Δy Δz hz x, norm_sub_rev, one_div]
      exact hclose x hx
    have hcor := hCor c hc1 hc2 (nTerms J K) m t s (fun i => lcuCoeff K Δy Δz i)
      (fun i => lcuTerm K Δy Δz i) (fun x => 1 / x) (APPROXINV.domainD κ) (ε / 4) A hA Us hsz hKm hαpos
      hspec hDom (by positivity) (by linarith) hclose' hUs hblk PB U V b hPB hU hV hVk hsel hPBk
    dsimp only at hcor
    obtain ⟨-, hF1, hxt, -, hrun⟩ := hcor
    have hq := AAUNK.Sanity.qsearchConst_pos hc1 hc2
    -- `normOne α ≤ L`
    have hnorm : normOne (fun i : Fin (nTerms J K) => lcuCoeff K Δy Δz i) ≤
        3 * CF * (κ * Real.sqrt (Real.log (κ / ε))) := by
      unfold normOne
      simp_rw [abs_of_pos (hαpos _)]
      exact hαL
    have hnorm0 : 0 ≤ normOne (fun i : Fin (nTerms J K) => lcuCoeff K Δy Δz i) :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    set F : Op s := QLSFROMAPPROX.funOf hA fun x => (((fun x : ℝ => 1 / x) x : ℝ) : ℂ) with hFdef
    have hratio : normOne (fun i : Fin (nTerms J K) => lcuCoeff K Δy Δz i) / ‖act F b‖ ≤
        3 * CF * (κ * Real.sqrt (Real.log (κ / ε))) :=
      (div_le_self hnorm0 hF1).trans hnorm
    dsimp only
    refine ⟨?_, fun Ω _ P _ rounds hR => ?_⟩
    · -- the precision
      have h := hxt
      rw [hFdef, hsol b] at h
      linarith
    · obtain ⟨has, hPBu, hUu, hVu, hprob⟩ := hrun Ω P rounds hR
      have hmono : ∀ x : ℝ, 0 ≤ x → x * (normOne (fun i : Fin (nTerms J K) => lcuCoeff K Δy Δz i) /
          ‖act F b‖) ≤ x * (3 * CF * (κ * Real.sqrt (Real.log (κ / ε)))) :=
        fun x hx => mul_le_mul_of_nonneg_left hratio hx
      refine ⟨has, ?_, ?_, ?_, ?_⟩
      · exact hUu.trans (ENNReal.ofReal_le_ofReal (by
          have := hmono (2 * AAUNK.qsearchConst c) (by positivity); linarith))
      · exact hPBu.trans (ENNReal.ofReal_le_ofReal (by
          have := hmono (2 * AAUNK.qsearchConst c) (by positivity); linarith))
      · exact hVu.trans (ENNReal.ofReal_le_ofReal (by
          have := hmono (4 * AAUNK.qsearchConst c) (by positivity); linarith))
      · refine hprob.trans (measure_mono fun ω hω => ?_)
        have hB : ENNReal.ofReal (80 * AAUNK.qsearchConst c *
            normOne (fun i : Fin (nTerms J K) => lcuCoeff K Δy Δz i)) ≤
            ENNReal.ofReal (80 * AAUNK.qsearchConst c * (3 * CF * (κ * Real.sqrt (Real.log (κ / ε))))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm (by positivity))
        obtain ⟨h1, h2, h3, h4⟩ := hω
        exact ⟨h1.trans hB, h2.trans hB, h3.trans hB, h4⟩

end

end QCertBench.CKSFOURIER
