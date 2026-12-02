import QCertBench.KITAEVPE.Interference
import QCertBench.KITAEVPE.Prob

/-!
# KITAEVPE: the main theorem

`statement : Statement`: Kit (16)–(17), Lemma 8 for the program, the counts, the reconciliation,
Lemma 9 and Lemma 10. The constants: `η = (cos πδ − cos 2πδ)/8` (the margin of the grid
localization), `K = 1/(2η²)` (so that `exp(−2η²s) ≤ ϵ/(4l)` for `s = ⌈K log(4l/ϵ)⌉`), and
`C = 21K + 14`; Lemma 10 uses `δ = 1/8`.
-/

namespace QCertBench.KITAEVPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE

noncomputable section

/-- **Claim `Product`.** -/
theorem product : Product := fun _ _ s U W ξ φ h =>
  ⟨run_kitaev (s := s) U W ξ φ h, fun k => norm_sq_roundAmp_one_eq s φ k,
    fun hξ1 z => outcomeProb_eq U W ξ φ h hξ1 z⟩

/-- Lemma 9's device `Λ(U)` is Lemma 10's `U^{[0,1]}`. -/
lemma setup_of_setup9 {q : ℕ} {U : Op q} {W : Unit → Op (1 + q)} {ξ : State q} {φ : ℝ}
    (h : Setup9 q U W ξ φ) : Setup 1 q U W ξ φ := by
  obtain ⟨hU, hW, hξ⟩ := h
  refine ⟨hU, ?_, hξ⟩
  rw [hW, powerOp]
  have : (fun a : Qubits 1 => U ^ toNat a) = fun a => U ^ (a 0 : ℕ) := by
    funext a
    simp [CIRCUIT.toNat]
  rw [this, KICKBACK.condOp_pow_eq_controlled]

/-- `exp(−2η²s) ≤ ϵ/(4l)` for `s = ⌈K log(4l/ϵ)⌉` and `2η²K = 1`. -/
lemma exp_le_of_reps (η K : ℝ) (hK : 2 * η ^ 2 * K = 1) {l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-2 * η ^ 2 * reps K l ε) ≤ ε / (4 * l) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hs : K * Real.log (4 * l / ε) ≤ reps K l ε := Nat.le_ceil _
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * η ^ 2)
  rw [← mul_assoc, hK, one_mul] at h2
  calc Real.exp (-2 * η ^ 2 * reps K l ε) ≤ Real.exp (-Real.log (4 * l / ε)) := by
        apply Real.exp_le_exp.2
        linarith
    _ = ε / (4 * l) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- The localization margin `η = (cos πδ − cos 2πδ)/8` is positive for `0 < δ < 1/2`. -/
lemma margin_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    0 < (Real.cos (Real.pi * δ) - Real.cos (2 * Real.pi * δ)) / 8 := by
  have : Real.cos (2 * Real.pi * δ) < Real.cos (Real.pi * δ) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  linarith

/-- The counts for `ϵ ≤ 1/2`, as both the calls and the size. -/
lemma cost_bounds (K : ℝ) (hK : 0 ≤ K) {l : ℕ} (q : ℕ) {ε : ℝ} (hl : 1 ≤ l) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) :
    ((kitaevProgram l q (reps K l ε)).calls () Call.fwd : ℝ) ≤ (21 * K + 14) * l * Real.log (l / ε) ∧
      (Circuit.size (kitaevProgram l q (reps K l ε)) : ℝ) ≤ (21 * K + 14) * l * Real.log (l / ε) := by
  obtain ⟨hc, -, -, hsz, -⟩ := cost l q (reps K l ε)
  have hb := cost_le K hK hl hε hε2
  have hnn : (0 : ℝ) ≤ l * reps K l ε := by positivity
  constructor
  · rw [hc]
    push_cast
    linarith
  · rw [hsz]
    push_cast
    linarith

/-- **Kit Lemma 10** (claim `Lemma10`). -/
theorem lemma10 : Lemma10 := by
  set η : ℝ := (Real.cos (Real.pi * (1 / 8)) - Real.cos (2 * Real.pi * (1 / 8))) / 8 with hηdef
  have hη0 : 0 < η := margin_pos (by norm_num) (by norm_num)
  have hη8 : 8 * η ≤ Real.cos (Real.pi * (1 / 8)) - Real.cos (2 * Real.pi * (1 / 8)) := by
    rw [hηdef]
    linarith
  set K : ℝ := 1 / (2 * η ^ 2) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK : 2 * η ^ 2 * K = 1 := by
    rw [hKdef]
    field_simp
  refine ⟨K, 21 * K + 14, fun l q ε hl hε => ⟨fun hε2 => cost_bounds K hK0 q hl hε hε2,
    fun U W ξ φ h hξ1 => ?_⟩⟩
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hexp := exp_le_of_reps η K hK hl hε
  refine ⟨fun j hj => ?_, ?_⟩
  · have := loc_fail (s := reps K l ε) U W ξ φ h hξ1 8 (by norm_num) (1 / 8) η (by norm_num)
      (by norm_num) (by norm_num) hη0.le hη8 j hj
    calc _ ≤ 4 * Real.exp (-2 * η ^ 2 * reps K l ε) := this
      _ ≤ 4 * (ε / (4 * l)) := by linarith
      _ = ε / l := by field_simp
  · have := success_bound (s := reps K l ε) U W ξ φ h hξ1 hl η hη0.le hη8
    have hle : (l : ℝ) * (4 * Real.exp (-2 * η ^ 2 * reps K l ε)) ≤ ε := by
      calc (l : ℝ) * (4 * Real.exp (-2 * η ^ 2 * reps K l ε)) ≤ l * (4 * (ε / (4 * l))) := by
            gcongr
        _ = ε := by field_simp
    linarith

/-- **Kit Lemma 9** (claim `Lemma9`). -/
theorem lemma9 : Lemma9 := by
  intro δ hδ0
  by_cases hδ2 : 1 / 2 ≤ δ
  · -- every output is within `1/2 ≤ δ` of `φ` on the circle
    refine ⟨1, 21 * 1 + 14, fun q ε hε => ⟨fun hε2 => ?_, fun U W ξ φ h9 hξ1 => ?_⟩⟩
    · have := cost_bounds 1 (by norm_num) q (le_refl 1) hε hε2
      simpa using this
    · have h := setup_of_setup9 h9
      rw [Finset.filter_true_of_mem fun z _ => (circDist_le_half _).trans hδ2,
        sum_outcomeProb U W ξ φ h hξ1]
      linarith
  · push Not at hδ2
    set G := grid δ with hGdef
    have hG : 0 < G := Nat.ceil_pos.2 (by positivity)
    have hGδ : 1 / (G : ℝ) ≤ δ := by
      have h1 : 1 / δ ≤ G := Nat.le_ceil _
      have hG' : (0 : ℝ) < G := by exact_mod_cast hG
      rw [div_le_iff₀ hG']
      rw [div_le_iff₀ hδ0] at h1
      linarith
    set η : ℝ := (Real.cos (Real.pi * δ) - Real.cos (2 * Real.pi * δ)) / 8 with hηdef
    have hη0 : 0 < η := margin_pos hδ0 hδ2
    have hη8 : 8 * η ≤ Real.cos (Real.pi * δ) - Real.cos (2 * Real.pi * δ) := by
      rw [hηdef]
      linarith
    set K : ℝ := 1 / (2 * η ^ 2) with hKdef
    have hK0 : 0 ≤ K := by positivity
    have hK : 2 * η ^ 2 * K = 1 := by
      rw [hKdef]
      field_simp
    refine ⟨K, 21 * K + 14, fun q ε hε => ⟨fun hε2 => ?_, fun U W ξ φ h9 hξ1 => ?_⟩⟩
    · have := cost_bounds K hK0 q (le_refl 1) hε hε2
      simpa using this
    · have h := setup_of_setup9 h9
      have hexp := exp_le_of_reps η K hK (le_refl 1) hε
      have hfail := loc_fail (s := reps K 1 ε) U W ξ φ h hξ1 G hG δ η hδ0 hδ2 hGδ hη0.le hη8 0
        (by norm_num)
      simp only [pow_zero, one_mul] at hfail
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : Qubits (2 * 1 * reps K 1 ε) => circDist (gridEst G (reps K 1 ε) z 0 - φ) ≤ δ)
        (outcomeProb 1 q (reps K 1 ε) W ξ)
      rw [sum_outcomeProb U W ξ φ h hξ1] at htot
      have hbad : ∑ z ∈ Finset.univ.filter (fun z : Qubits (2 * 1 * reps K 1 ε) =>
          ¬ circDist (gridEst G (reps K 1 ε) z 0 - φ) ≤ δ), outcomeProb 1 q (reps K 1 ε) W ξ z ≤ ε := by
        simp only [not_le]
        calc _ ≤ 4 * Real.exp (-2 * η ^ 2 * reps K 1 ε) := hfail
          _ ≤ 4 * (ε / (4 * (1 : ℕ))) := by linarith
          _ = ε := by norm_num; ring
      linarith

/-- **The statement of item `KITAEVPE`.** -/
theorem statement : Statement :=
  ⟨interference17, product, cost, reconcile_spec, lemma9, lemma10⟩

end

end QCertBench.KITAEVPE
