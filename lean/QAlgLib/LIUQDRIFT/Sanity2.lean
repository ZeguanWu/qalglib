import QAlgLib.LIUQDRIFT.Statement2
import QAlgLib.MATCONC.Sanity

/-!
# LIUQDRIFT, part 2: the hypotheses of Lemma 5 can hold together

* `lemma5_hyps`: for every `n`, `H = 0` is Hermitian with trace `0` and the all-ones vector is a sign
  vector; on one qubit, `Z = diag(1, −1)` is a nonzero traceless Hermitian operator.
* `exists_signPair`: for every `n` there are sign vectors `σ, τ` on a probability space whose `2N`
  signs are independent Rademacher variables (independent fair coins, item MATCONC's `coins`), and
  their values are sign vectors at every sample point.
* `lemma5BlockBound_hyps`: all hypotheses of Eq. (12) hold together for every `r, m`, with `δ = 1/4`.
-/

namespace QAlgLib.LIUQDRIFT.Sanity2

open MeasureTheory Matrix QAlgLib.CIRCUIT

noncomputable section

/-- The all-ones vector is a sign vector. -/
lemma isSignVector_one (n : ℕ) : IsSignVector (fun _ : Qubits n => (1 : ℝ)) :=
  fun _ => Or.inl rfl

/-- `Z = diag(1, −1)` on one qubit. -/
def zOp : Op 1 :=
  signLayer fun x : Qubits 1 => if x 0 = 0 then (1 : ℝ) else -1

lemma zOp_isHermitian : zOp.IsHermitian := by
  rw [zOp, signLayer, BOOLORCL.signOracle]
  exact isHermitian_diagonal_of_self_adjoint _ (by ext x; simp)

lemma zOp_trace : zOp.trace = 0 := by
  rw [zOp, signLayer, BOOLORCL.signOracle, trace_diagonal,
    ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp [Fin.sum_univ_two, Equiv.funUnique]

lemma zOp_ne_zero : zOp ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp [zOp, signLayer, BOOLORCL.signOracle] at h1

/-- The hypotheses of `Lemma5Algebra` and `Lemma5Circuits`: for every `n`, `H = 0` and the all-ones
sign vectors; on one qubit, also the nonzero `H = Z`. -/
theorem lemma5_hyps :
    (∀ n : ℕ, (0 : Op n).IsHermitian ∧ (0 : Op n).trace = 0 ∧
      IsSignVector (fun _ : Qubits n => (1 : ℝ))) ∧
    zOp.IsHermitian ∧ zOp.trace = 0 ∧ zOp ≠ 0 :=
  ⟨fun n => ⟨isHermitian_zero, trace_zero _ _, isSignVector_one n⟩,
    zOp_isHermitian, zOp_trace, zOp_ne_zero⟩

/-- Independent uniformly random sign vectors exist for every `n`, and their values at every sample
point are sign vectors. -/
theorem exists_signPair (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (σ τ : Qubits n → Ω → ℝ), MATCONC.IsRademacherFamily μ (Sum.elim σ τ) ∧
        ∀ ω, IsSignVector (fun x => σ x ω) ∧ IsSignVector (fun x => τ x ω) := by
  refine ⟨Qubits n ⊕ Qubits n → Bool, inferInstance, MATCONC.coins _, inferInstance,
    fun x ω => MATCONC.sgn (ω (Sum.inl x)), fun x ω => MATCONC.sgn (ω (Sum.inr x)), ?_, ?_⟩
  · have h : Sum.elim (fun x (ω : Qubits n ⊕ Qubits n → Bool) => MATCONC.sgn (ω (Sum.inl x)))
        (fun x ω => MATCONC.sgn (ω (Sum.inr x))) = fun ℓ ω => MATCONC.sgn (ω ℓ) := by
      funext ℓ
      cases ℓ <;> rfl
    rw [h]
    exact MATCONC.isRademacherFamily_coins _
  · intro ω
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> simp only [MATCONC.sgn] <;> split_ifs <;> simp

/-- All hypotheses of `Lemma5BlockBound` hold together, for every `r` and `m`, with `δ = 1/4`. -/
theorem lemma5BlockBound_hyps (r m : ℕ) :
    (0 : Op (r + m)).IsHermitian ∧ (0 : Op (r + m)).trace = 0 ∧ (0 : ℝ) < 1 / 4 ∧
      (1 / 4 : ℝ) < 1 / 2 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (σ τ : Qubits (r + m) → Ω → ℝ), MATCONC.IsRademacherFamily μ (Sum.elim σ τ) := by
  refine ⟨isHermitian_zero, trace_zero _ _, by norm_num, by norm_num, ?_⟩
  obtain ⟨Ω, hΩ, μ, hμ, σ, τ, h, -⟩ := exists_signPair (r + m)
  exact ⟨Ω, hΩ, μ, hμ, σ, τ, h⟩

end

end QAlgLib.LIUQDRIFT.Sanity2
