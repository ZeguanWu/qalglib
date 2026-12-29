import Mathlib.Probability.HasLawExists
import Mathlib.Probability.UniformOn
import QAlgLib.BLOCKENC.Basic
import QAlgLib.LIUQDRIFT.Statement

/-!
# LIUQDRIFT, part 1: the hypotheses can hold together

`AGENTS.md` §4 (well-formedness). Every hypothesis of `Lemma4`, `Lemma6` and `Lemma8Sampling` holds
together in a concrete instance, so none of the three claims is vacuous.

* Lemma 4: one piece `A_0 = 1` on a one-dimensional space (`λ = 1`), `ε = 1`, `δ = 1/2` and
  `N_q = 200` (`lemma4_hyps`).
* Lemma 6: for every `r, m` and every `s ≥ 1`, the zero operator with `g = 0` and `δ = 1/4`, and a
  probability space carrying an independent uniform assignment of the block pairs to the `s` pieces
  (`exists_uniformAssignment`, built from Mathlib's `exists_iid`).
* Lemma 8: one piece `A_0 = 1` on one qubit (`λ = 1`) with its trivial exact block encoding
  (`α_0 = 1`, no ancilla), `ε = 1`, `p = 1/2` and `N_q = 700` (`lemma8_hyps`).
-/

namespace QAlgLib.LIUQDRIFT.Sanity

open MeasureTheory ProbabilityTheory Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The one-piece Hamiltonian `A_0 = 1` on a one-dimensional space has `λ = 1`. -/
lemma lam_one_fin1 : lam (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
  simp [lam]

/-- **Lemma 4**: the hypotheses hold together for `A_0 = 1` (`d = 1`, `λ = 1`), `ε = 1`, `δ = 1/2`
and `N_q = 200`. -/
theorem lemma4_hyps :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
    (∀ k, (A k).IsHermitian) ∧ (∀ k, A k ≠ 0) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 4 * lam A ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < 200 ∧
      MeetsA1 (lam A) (Fintype.card (Fin 1)) 1 (1 / 2) 200 := by
  intro A
  have hlam : lam A = 1 := lam_one_fin1
  have hlog : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  refine ⟨fun _ => isHermitian_one, fun _ => one_ne_zero, one_pos, by rw [hlam]; norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hlam]; norm_num; linarith
  · rw [hlam]; norm_num

/-- **Lemma 6**: for every number `r` of block-label qubits and every `s ≥ 1`, some probability space
carries an independent uniform assignment of the block pairs to the `s` pieces. -/
theorem exists_uniformAssignment (r s : ℕ) (hs : 1 ≤ s) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (a : Sym2 (Qubits r) → Ω → Fin s),
      IsProbabilityMeasure P ∧ IsUniformAssignment P a := by
  have : NeZero s := ⟨by omega⟩
  obtain ⟨Ω, _, P, X, hX, hlaw, hind, hP⟩ :=
    exists_iid (Sym2 (Qubits r)) (uniformOn (Set.univ : Set (Fin s)))
  refine ⟨Ω, _, P, X, hP, ⟨hX, hind, fun p k => ?_⟩⟩
  have h : P {ω | X p ω = k} = uniformOn (Set.univ : Set (Fin s)) {k} := by
    rw [← (hlaw p).map_eq, Measure.map_apply (hX p) (measurableSet_singleton k)]
    rfl
  rw [measureReal_def, h, uniformOn_univ, Measure.count_singleton]
  simp

/-- **Lemma 6**: the hypotheses hold together for every `r, m` and `s ≥ 1`: the zero operator is
Hermitian with all blocks of norm at most `g = 0`, `δ = 1/4 ∈ (0, 1/2)`, and an independent uniform
assignment exists. -/
theorem lemma6_hyps (r m s : ℕ) (hs : 1 ≤ s) :
    (0 : Op (r + m)).IsHermitian ∧ (∀ I J, ‖blk (0 : Op (r + m)) I J‖ ≤ 0) ∧ 1 ≤ s ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (a : Sym2 (Qubits r) → Ω → Fin s),
        IsProbabilityMeasure P ∧ IsUniformAssignment P a := by
  refine ⟨isHermitian_zero, fun I J => ?_, hs, by norm_num, by norm_num,
    exists_uniformAssignment r s hs⟩
  have h : blk (0 : Op (r + m)) I J = 0 := by
    ext y y'
    simp [blk]
  rw [h, norm_zero]

/-- The one-piece Hamiltonian `A_0 = 1` on one qubit has `λ = 1`. -/
lemma lam_one_qubit : lam (fun _ : Fin 1 => (1 : Op 1)) = 1 := by
  simp [lam]

/-- **Lemma 8**: the hypotheses hold together for `A_0 = 1` on one qubit (`N = 2`, `λ = 1`) with its
trivial exact block encoding (`α_0 = 1`, no ancilla), `ε = 1`, `p = 1/2` and `N_q = 700`, which
satisfies (A1) at error `ε` and failure probability `p/2`. -/
theorem lemma8_hyps :
    let A : Fin 1 → Op 1 := fun _ => 1
    (∀ k, (A k).IsHermitian) ∧ (∀ k, A k ≠ 0) ∧
      (∀ k, BLOCKENC.IsBlockEncoding 1 0 0 (A k) (BLOCKENC.trivialEnc (A k))) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 4 * lam A ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < 700 ∧
      MeetsA1 (lam A) (2 ^ 1) 1 (1 / 2 / 2) 700 := by
  intro A
  have hlam : lam A = 1 := lam_one_qubit
  have hlog : Real.log 16 ≤ 15 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)
    linarith
  refine ⟨fun _ => isHermitian_one, fun _ => one_ne_zero,
    fun _ => BLOCKENC.trivial 1 1 (one_mem _), one_pos, by rw [hlam]; norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hlam]; norm_num; linarith
  · rw [hlam]; norm_num

end

end QAlgLib.LIUQDRIFT.Sanity
