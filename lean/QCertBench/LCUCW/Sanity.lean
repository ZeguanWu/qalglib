import QCertBench.LCUCW.Theorem3

/-!
# LCUCW: sanity checks

The hypotheses of the claims of `QCertBench.LCUCW.Statement` hold together, and the definitions are
what the source describes on the cases the brief names:
* both signs, `k = 1`: `C = (1, −1)`, `U = (I, I)` meets every hypothesis of `Theorem3` with
  `Δ = 0` (`hyps_both`), and `κ = 1` (`kappa_both`);
* all `C_q > 0`, `k = 1`: `C = (1, 1)`, `U = (I, I)` meets the hypotheses of `AllPositive`
  (`hyps_pos`); and for every `k = 1` instance the chain of the two terms is item LCU2's two-term
  circuit, `protocol (|C₀|/|C₁|) U₀ U₁` (`chainAbs_two`): Theorem 3 at `k = 1` is Lemma 2;
* all `C_q < 0`: `C = (−1, −1)` meets the hypotheses of `AllNegative` (`hyps_neg`);
* the instance of `ProofSteps` has `κ = 100` (`kappa_ex`);
* `k = 1` with both signs has no additions (`no_additions_k1`): Theorem 3 is then LCU2's single
  subtraction;
* every `n` and every `k ≥ 1`, all three sign cases (`hyps_general`, added after the review).
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCU2
open scoped Matrix.Norms.L2Operator

noncomputable section

theorem hyps_both (n : ℕ) :
    let C : Fin 2 → ℝ := ![1, -1]
    let U : Fin 2 → Op n := ![1, 1]
    1 ≤ 1 ∧ (∀ q, C q ≠ 0) ∧ (∀ q, U q ∈ unitaryGroup (Qubits n) ℂ) ∧
      (∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ 0) ∧ (∃ q, 0 < C q) ∧ (∃ q, C q < 0) := by
  intro C U
  refine ⟨le_rfl, fun q => ?_, fun q => ?_, fun q q' _ => ?_, ⟨0, by simp [C]⟩, ⟨1, by simp [C]⟩⟩
  · fin_cases q <;> simp [C]
  · fin_cases q <;> exact one_mem _
  · fin_cases q <;> fin_cases q' <;> simp [U]

theorem kappa_both : kappa (![1, -1] : Fin 2 → ℝ) = 1 := by
  simp [kappa, Fin.sum_univ_two]
  norm_num

theorem hyps_pos (n : ℕ) :
    let C : Fin 2 → ℝ := ![1, 1]
    let U : Fin 2 → Op n := ![1, 1]
    (∀ q, 0 < C q) ∧ (∀ q, U q ∈ unitaryGroup (Qubits n) ℂ) ∧
      (∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ 0) := by
  intro C U
  refine ⟨fun q => ?_, fun q => ?_, fun q q' _ => ?_⟩
  · fin_cases q <;> simp [C]
  · fin_cases q <;> exact one_mem _
  · fin_cases q <;> fin_cases q' <;> simp [U]

theorem hyps_neg :
    let C : Fin 2 → ℝ := ![-1, -1]
    ∀ q, C q < 0 := by
  intro C q
  fin_cases q <;> simp [C]

/-- `k = 1`: the chain of the two terms is LCU2's circuit `protocol (|C₀|/|C₁|) U₀ U₁`. -/
theorem chainAbs_two {n : ℕ} (C : Fin 2 → ℝ) (U : Fin 2 → Op n) :
    (chainAbs C U : Op (1 + n)) = protocol (|C 0| / |C 1|) (U 0) (U 1) := by
  show protocol (wsum [(|C 0|, U 0)] / |C 1|) (U 0) (U 1) = _
  simp [wsum]

theorem kappa_ex : kappa cEx = 100 := by
  simp [kappa, cEx, Fin.sum_univ_three]
  norm_num

/-- Every `n` and every `k ≥ 1` (added 2026-11-10, after Astra's review note N2): with all
`U_q = I` and `Δ = 0`, `C = (−1, 1, …, 1)` meets the hypotheses of `Theorem3`, `C = (1, …, 1)` those
of `AllPositive` and `C = (−1, …, −1)` those of `AllNegative`. -/
theorem hyps_general (n k : ℕ) (hk : 1 ≤ k) :
    let Cb : Fin (k + 1) → ℝ := fun q => if q = 0 then -1 else 1
    let Cp : Fin (k + 1) → ℝ := fun _ => 1
    let Cn : Fin (k + 1) → ℝ := fun _ => -1
    let U : Fin (k + 1) → Op n := fun _ => 1
    (∀ q, Cb q ≠ 0) ∧ (∃ q, 0 < Cb q) ∧ (∃ q, Cb q < 0) ∧ (∀ q, 0 < Cp q) ∧ (∀ q, Cn q < 0) ∧
      (∀ q, U q ∈ unitaryGroup (Qubits n) ℂ) ∧ (∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ 0) := by
  intro Cb Cp Cn U
  have h1 : (⟨1, by omega⟩ : Fin (k + 1)) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by simp)
  refine ⟨fun q => ?_, ⟨⟨1, by omega⟩, ?_⟩, ⟨0, by simp [Cb]⟩, fun _ => one_pos,
    fun _ => by norm_num [Cn], fun _ => one_mem _, fun q q' _ => by simp [U]⟩
  · simp only [Cb]
    split_ifs <;> norm_num
  · simp only [Cb, if_neg h1]
    norm_num

/-- `k = 1` with both signs: no additions (`aLen = bLen = 0`), so Theorem 3's algorithm is item
LCU2's single subtraction `protocol κ U₊ (−U₋)` (added 2026-11-10, after the freeze). -/
theorem no_additions_k1 {n : ℕ} (C : Fin 2 → ℝ) (U : Fin 2 → Op n) (hC : ∀ q, C q ≠ 0)
    (hU : ∀ q, U q ∈ unitaryGroup (Qubits n) ℂ) (hpos : ∃ q, 0 < C q) (hneg : ∃ q, C q < 0) :
    aLen C U = 0 ∧ bLen C U = 0 := by
  have h := (theorem3_data (k := 1) C U ‖U 0 - U 1‖ hC hU (fun q q' hqq => by
    fin_cases q <;> fin_cases q'
    · exact absurd rfl hqq
    · exact le_rfl
    · exact (norm_sub_rev _ _).le
    · exact absurd rfl hqq) hpos hneg).2.2.2.2.2.2.2.2.2.1
  omega

end

end QCertBench.LCUCW
