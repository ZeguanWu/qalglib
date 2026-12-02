import QCertBench.DMELOWER.Hellinger
import QCertBench.DMELOWER.Phase
import QCertBench.DMELOWER.Channels

/-!
# DMELOWER: the distinguishing procedure and (31)

KLLR17 (arXiv:1608.00281v1), proof of Theorem 5 (p. 7): "we can distinguish between `ρ = ρ₁` or
`ρ = ρ₂` with probability at least 2/3 using no more than `f(t_ε, 1/3)` copies of `ρ` by
implementing a map that differs from `U(ρ, t_ε)` by trace norm 1/3. However Lemma 4 tells us that
`C_η/ε²` samples of `ρ` are required", (31).

* `exists_measurement_of_channel`: a channel `Ψ` into a qubit followed by the `X`-basis measurement
  is a measurement on the input, `μ(a) = ∑_k K_k*Π_aK_k` for Kraus operators `K_k` of `Ψ`.
* `distinguish`: with `Ψ(ω) = Φ(|+⟩⟨+| ⊗ ω)`, the outputs are within `1/3` of `|+⟩⟨+|` and `|−⟩⟨−|`
  (`conj_plus_half`, `conj_plus_eps`); HELSTROM's bound applied to `{|+⟩⟨+|, |−⟩⟨−|}` gives
  `⟨Π, τ⟩ − ⟨Π, ω⟩ ≤ D(τ, ω)`, so each outcome is right with probability at least `2/3`.
* `eq31`: with the bound behind Lemma 4 at `x = ½` (`successProb_lt` with `η = ½`), `Nε² ≥ 1/36`,
  that is `N ≥ t_ε²/(9π²)`.
-/

namespace QCertBench.DMELOWER

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY QCertBench.DIAMOND
  QCertBench.HELSTROM QCertBench.QDRIFT
open scoped Kronecker ComplexOrder

noncomputable section

/-- **A channel into a qubit followed by the `X`-basis measurement is a measurement.** -/
theorem exists_measurement_of_channel {ι : Type} [Fintype ι] [DecidableEq ι]
    {Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ} (hΨ : IsChannel.{0} Ψ) :
    ∃ μ : Fin 2 → Matrix ι ι ℂ, IsMeasurement μ ∧
      ∀ ω a, outcomeProb μ ω a = outcomeProb xMeasurement (Ψ ω) a := by
  have ht : (channelConditions.{0, 0, 0} Ψ).TFAE := tfae_channel Ψ
  obtain ⟨S, _, K, hs, hr⟩ := (ht.out 1 3).1 hΨ
  refine ⟨fun a => ∑ s, (K s)ᴴ * xMeasurement a * K s, ⟨fun a => ?_, ?_⟩, fun ω a => ?_⟩
  · exact posSemidef_sum _ fun s _ =>
      (isProjective_xMeasurement.1.1 a).conjTranspose_mul_mul_same (K s)
  · calc ∑ a, ∑ s, (K s)ᴴ * xMeasurement a * K s
        = ∑ s, (K s)ᴴ * (∑ a, xMeasurement a) * K s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = 1 := by rw [isProjective_xMeasurement.1.2]; simpa using hs
  · simp only [outcomeProb, hsInner]
    congr 1
    rw [hr ω]
    simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Finset.sum_mul,
      Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (K s)ᴴ]
    simp only [Matrix.mul_assoc]

/-- **The claim `Distinguish`.** -/
theorem distinguish : Distinguish := by
  intro ε hε hε2 N ⟨Φ, hΦ, himp⟩
  let Ψ := Φ ∘ₗ prependMap (X := Fin N → Fin 2) plus
  have hΨ : IsChannel.{0} Ψ := isChannel_comp' (isChannel_prependMap isDensity_plus) hΦ
  obtain ⟨μ, hμ, hout⟩ := exists_measurement_of_channel hΨ
  refine ⟨μ, hμ, ?_⟩
  have hρ1 : IsDensity (rhoX (1 / 2)) := isDensity_rhoX (by norm_num) (by norm_num)
  have hρ2 : IsDensity (rhoX (1 / 2 + ε)) := isDensity_rhoX (by linarith) (by linarith)
  have hω1 : IsDensity (Ψ (tensorPower (rhoX (1 / 2)) N)) :=
    hΨ.isDensity (isDensity_tensorPower hρ1 N)
  have hω2 : IsDensity (Ψ (tensorPower (rhoX (1 / 2 + ε)) N)) :=
    hΨ.isDensity (isDensity_tensorPower hρ2 N)
  have hd1 : traceDist plus (Ψ (tensorPower (rhoX (1 / 2)) N)) ≤ 1 / 3 := by
    have h := himp (rhoX (1 / 2)) plus hρ1 isDensity_plus
    rw [conj_plus_half] at h
    exact h
  have hd2 : traceDist minus (Ψ (tensorPower (rhoX (1 / 2 + ε)) N)) ≤ 1 / 3 := by
    have h := himp (rhoX (1 / 2 + ε)) plus hρ2 isDensity_plus
    rw [conj_plus_eps hε.ne'] at h
    exact h
  have hsum1 := sum_outcomeProb isProjective_xMeasurement.1 hω1
  have hsum2 := sum_outcomeProb isProjective_xMeasurement.1 hω2
  rw [Fin.sum_univ_two] at hsum1 hsum2
  have hh1 := successProb_half_le isProjective_xMeasurement.1 isDensity_plus hω1
  have hh2 := successProb_half_le isProjective_xMeasurement.1 hω2 isDensity_minus
  rw [successProb, outcomeProb_plus] at hh1
  rw [successProb, outcomeProb_minus] at hh2
  rw [traceDist] at hd1 hd2
  rw [traceNorm_sub_comm] at hd2
  rw [successProb, hout, hout]
  linarith

theorem tEps_ge_pi {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : Real.pi ≤ tEps ε := by
  have hp := Real.pi_pos
  rw [tEps, mul_one_div, le_div_iff₀ hε]
  nlinarith

/-- If `N` copies suffice for `(t_ε, 1/3)` on a qubit, `Nε² ≥ 1/36`. -/
theorem sq_le_of_achieves {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {N : ℕ}
    (h : Achieves (Fin 2) N (tEps ε) (1 / 3)) : 1 / 36 ≤ (N : ℝ) * ε ^ 2 := by
  obtain ⟨μ, hμ, hs⟩ := distinguish ε hε hε2 N h
  by_contra hlt
  rw [not_le] at hlt
  have h2 := successProb_lt (η := 1 / 2) (x := 1 / 2) (y := 1 / 2 + ε) (by norm_num) le_rfl
    (by linarith) (by linarith) (by norm_num)
    (by rw [add_sub_cancel_left]; linarith) hμ
  linarith

/-- **The claim `Eq31`**, with `C = 1/(9π²)`. -/
theorem eq31 : Eq31 := by
  refine ⟨1 / (9 * Real.pi ^ 2), by positivity, fun ε hε hε2 =>
    ⟨tEps_ge_pi hε hε2, fun N h => ?_⟩⟩
  have h1 := sq_le_of_achieves hε hε2 h
  have e : 1 / (9 * Real.pi ^ 2) * tEps ε ^ 2 = 1 / (36 * ε ^ 2) := by
    have := Real.pi_pos
    unfold tEps
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  linarith

end

end QCertBench.DMELOWER
