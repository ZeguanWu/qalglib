import QCertBench.CASQLSP.Final
import QCertBench.CIRCUIT.Runs

/-!
# CASQLSP: CAS22 Theorem 19 (proof)

`statement : Statement`, with `C = 2³²`, the program `progF` of one round (`1 + 6T + 12ℓ` oracle calls,
`T = 2⌈8·2²⁴κ⌉`, `ℓ = ⌈3κ log(6/ε)⌉`), its flag wires `wF` and outcome `aM`:
* the query bound (`queries_le`);
* `SolvesGen` and `QLSP.Solves` (`round_guarantee`; for a Hermitian `A`, item `QLSP`'s
  `conditionNorm` gives `IsCondMatrix`);
* `RepeatCost` (`repeatCost`): item `CIRCUIT`'s `repeat_until_success` with success probability
  `p ∈ [1/2, 1]` gives `E[runs] = 1/p ≤ 2`, and the expected number of calls is the round's count
  times `E[runs]`.
-/

namespace QCertBench.CASQLSP

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.Query QCertBench.QLSP
  QCertBench.StatePrep QCertBench.BLOCKENC
open scoped ENNReal

noncomputable section

variable {s n : ℕ}

lemma prob_le_one_run {κ ε : ℝ} {B : Op (n + 0)} {UA : Unit → Op (s + n)}
    (hBu : (B : Op n) ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) :
    prob (measProj (wF s n)) ((progF s n κ ε).run (QLSP.boxes B UA) (ket 0)) (aM s) ≤ 1 := by
  rw [prob]
  have h := QSVT.norm_proj_le (measProj_isStarProjection (wF s n) (aM s))
    ((progF s n κ ε).run (QLSP.boxes B UA) (ket 0))
  have hn : ‖(progF s n κ ε).run (QLSP.boxes B UA) (ket 0)‖ = 1 := norm_run (n := n) B UA hBu hUA κ ε
  rw [hn] at h
  have := norm_nonneg (measProj (wF s n) (aM s) ((progF s n κ ε).run (QLSP.boxes B UA) (ket 0)))
  nlinarith

/-- **Repeating the round until success.** -/
theorem repeatCost {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    RepeatCost κ (progF s n κ ε) (wF s n) (aM s) (2 * Cq * κ * Real.log (1 / ε)) := by
  intro A b B UA hA hb hB hBE Ω _ μ _ S hS hind hP
  obtain ⟨hp, -⟩ := round_guarantee hκ hε hε1 hA hb hB hBE
  have hp1 := prob_le_one_run (κ := κ) (ε := ε) (B := B) (UA := UA) hB.1 hBE.1
  obtain ⟨-, hint⟩ := CIRCUIT.repeat_until_success _ (by linarith) hp1 Ω μ S hS hind hP
  have h2 : (ENNReal.ofReal (prob (measProj (wF s n)) ((progF s n κ ε).run (QLSP.boxes B UA) (ket 0))
      (aM s)))⁻¹ ≤ 2 := by
    have h12 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h3 : (2 : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (prob (measProj (wF s n))
        ((progF s n κ ε).run (QLSP.boxes B UA) (ket 0)) (aM s)) := h12 ▸ ENNReal.ofReal_le_ofReal hp
    calc _ ≤ (2⁻¹ : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 h3
      _ = 2 := inv_inv 2
  refine ⟨hint ▸ h2, ?_⟩
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), hint]
  have hq := queries_le (s := s) (n := n) hκ hε hε1
  calc ((progF s n κ ε).queries : ℝ≥0∞) * (ENNReal.ofReal (prob (measProj (wF s n))
        ((progF s n κ ε).run (QLSP.boxes B UA) (ket 0)) (aM s)))⁻¹
      ≤ ((progF s n κ ε).queries : ℝ≥0∞) * 2 := by gcongr
    _ = ENNReal.ofReal (2 * ((progF s n κ ε).queries : ℝ)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_comm]
    _ ≤ ENNReal.ofReal (2 * Cq * κ * Real.log (1 / ε)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith

/-- **CAS22 Theorem 19.** -/
theorem theorem19 : Theorem19 := by
  refine ⟨Cq, fun n s κ ε hκ hε hε1 => ⟨Mf s, 1 + (1 + Ma s), progF s n κ ε, wF s n, aM s,
    queries_le hκ hε hε1, ?_, repeatCost hκ hε hε1, ?_⟩⟩
  · intro A b B UA hA hb hB _ hBE
    exact round_guarantee hκ hε hε1 hA hb hB hBE
  · intro A b B UA hQ hb hB _ hBE
    have hc := (QLSP.conditionNorm n κ A hκ hQ.2.1).1 hQ
    exact round_guarantee hκ hε hε1 ⟨hκ, hc.1, hc.2.1, hc.2.2⟩ hb hB hBE

/-- **The statement of item `CASQLSP`.** -/
theorem statement : Statement :=
  theorem19

end

end QCertBench.CASQLSP
