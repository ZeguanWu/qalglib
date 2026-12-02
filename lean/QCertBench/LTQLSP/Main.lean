import QCertBench.LTQLSP.Filter

/-!
# LTQLSP: the main theorem

`statement : Statement` proves the frozen statement of item `LTQLSP` (`part` of LT20 Theorem 8):
* `h1Spectral`, `pathSpectral` (`Spectral.lean`): the null spaces and the gaps `1/κ` and (6);
* `aqc` (`AQC.lean`): the AQC(3/2) bound with `C = 38`, through item `ADIABATIC`'s JRS07 Theorem 3;
* `qbEnc`, `h1Enc` (`Encode.lean`): Appendix A's encodings, with exact call counts;
* `filterStage` (`Filter.lean`): §4.3's filtering stage on item `EIGFILTER`'s Theorem 3 circuit, compiled by
  `Compile.lean`;
* `compose` (here): the AQC state at time `T ≥ 76κ`, then the filtering stage with `γ = 1/2`.
-/

namespace QCertBench.LTQLSP

open Matrix Set QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC QCertBench.StatePrep
open QCertBench.QLSP (IsQLSPMatrix solState)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-- `log(4/ε) ≤ 3 log(1/ε)` for `ε ∈ (0, 1/2]`. -/
theorem log_four_div_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Real.log (2 / ((1 / 2) * ε)) ≤ 3 * Real.log (1 / ε) := by
  have h1 : 2 / ((1 / 2) * ε) = 4 * (1 / ε) := by
    field_simp
    ring
  have h2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) h2
  rw [h1, Real.log_mul (by norm_num) (by positivity), h4]
  linarith

/-- **`Compose`**, with `C = 2C_AQC = 76`, `K = 3K_filter`, `c = 1/16`. -/
theorem compose : Compose := by
  obtain ⟨C₀, hC₀, haqc⟩ := aqc
  obtain ⟨K₀, hK₀, hfilt⟩ := filterStage
  refine ⟨2 * C₀, 3 * K₀, 1 / 16, by positivity, by positivity, by norm_num, ?_⟩
  intro m n α κ ε hα hκ hε hε2
  obtain ⟨k, hk, P, hPq, hP⟩ :=
    hfilt m n α κ (1 / 2) ε hα hκ.le (by norm_num) (by norm_num) hε (by linarith)
  refine ⟨k, hk, P, ?_, ?_⟩
  · have hlog := log_four_div_le hε hε2
    have hnn : 0 ≤ K₀ * (α * κ) := by positivity
    calc (P.queries : ℝ) ≤ K₀ * (α * κ) * Real.log (2 / ((1 / 2) * ε)) := hPq
      _ ≤ K₀ * (α * κ) * (3 * Real.log (1 / ε)) := mul_le_mul_of_nonneg_left hlog hnn
      _ = 3 * K₀ * (α * κ) * Real.log (1 / ε) := by ring
  · intro A UA b OB hA hb hUA hOB T U hT hU
    have hκ0 : 0 < κ := by linarith
    have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
    obtain ⟨hunit, hbound⟩ := haqc n κ T A b hκ hT0 hA hb U hU
    have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hψ1 := (hunit 1 h1mem).1
    have hratio : C₀ * κ / T ≤ 1 / 2 := by
      rw [div_le_iff₀ hT0]
      linarith
    have hratio0 : 0 ≤ C₀ * κ / T := by positivity
    have hsq : (C₀ * κ / T) ^ 2 ≤ 1 / 4 := by nlinarith
    have hov : (1 / 2 : ℝ) ≤ ‖inner ℂ (tensor (ket 0) (solState A b)) (act (U 1) (tensor (ket 0) b))‖ := by
      by_contra hlt
      rw [not_le] at hlt
      have hn := norm_nonneg (inner ℂ (tensor (ket (0 : Qubits 1)) (solState A b)) (act (U 1) (tensor (ket 0) b)))
      nlinarith
    have h := hP A UA b OB hA.1 hb hUA hOB _ hψ1 hov
    rwa [show ((1 : ℝ) / 2) ^ 2 / 4 = 1 / 16 by norm_num] at h

/-- **Item `LTQLSP`**: `part` of LT20 (arXiv:1910.14596v4) Theorem 8, as frozen in `Statement.lean`. -/
theorem statement : Statement :=
  ⟨h1Spectral, pathSpectral, aqc, qbEnc, h1Enc, filterStage, compose⟩

end

end QCertBench.LTQLSP
