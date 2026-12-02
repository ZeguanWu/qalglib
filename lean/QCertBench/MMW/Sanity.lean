import QCertBench.MMW.Statement

/-!
# MMW: sanity checks

Not part of the proof. They check the definitions on small cases and show that the hypotheses of
each claim can hold together:

* **The iterates**: with no loss (`M_τ = 0`) every iterate is `I/n`.
* **Corollary 2's hypotheses**: `A = 0` has all eigenvalues in `[0, 1]` and in `[−1, 0]`.
* **Lemma 3's hypotheses**: the one-constraint SDP `max Tr(2X)` subject to `Tr X ≤ 1` on `ℂ¹`, the
  candidate `X = 1` and the guess `α = 1`: `D_α` is non-empty and `P_0(X)` is empty.
* **Why `D_α` must be non-empty**: with the constraints `Tr X ≤ 1` and `Tr X ≤ 0`, `C = 0` and
  `α = −1`, `D_α` and `P_0(X)` are empty but no positive multiple of `X = 1` is primal feasible.
* **Oracles exist**: for `ε ≥ 0`, answering with some vector of `P_ε(X)` when there is one and
  failing otherwise is an `ε`-approximate Oracle.
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

/-! ## The iterates -/

/-- **With no loss every iterate is `I/n`.** -/
theorem mmwIterate_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ℝ) (t : ℕ) :
    mmwIterate η (fun _ => (0 : Matrix ι ι ℂ)) t = ((Fintype.card ι : ℂ))⁻¹ • (1 : Matrix ι ι ℂ) := by
  simp [mmwIterate, mmwWeight, accLoss, Matrix.trace_one]

/-- The hypotheses of `IterateDensity` hold for the zero losses. -/
theorem iterate_hypotheses {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ τ : ℕ, ((fun _ => (0 : Matrix ι ι ℂ)) τ).IsHermitian :=
  fun _ => isHermitian_zero

/-! ## Corollary 2 -/

/-- **`A = 0` meets both hypotheses of Corollary 2.** -/
theorem expBounds_hypotheses {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ i, (isHermitian_zero : (0 : Matrix ι ι ℂ).IsHermitian).eigenvalues i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, (isHermitian_zero : (0 : Matrix ι ι ℂ).IsHermitian).eigenvalues i ∈
        Set.Icc (-1 : ℝ) 0 := by
  have h : (isHermitian_zero : (0 : Matrix ι ι ℂ).IsHermitian).eigenvalues = 0 :=
    (IsHermitian.eigenvalues_eq_zero_iff _).2 rfl
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp [h]

/-! ## Lemma 3 -/

/-- `max Tr(2X)` subject to `Tr X ≤ 1` on `ℂ¹`. -/
def sdpOne : SDP (Fin 1) (Fin 1) :=
  ⟨(2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ), fun _ => 1, fun _ => 1⟩

theorem isHermitian_two : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).IsHermitian := by
  show ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ = _
  rw [conjTranspose_smul, conjTranspose_one]
  congr 1
  simp

theorem ip_one_one : ip (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = 1 := by
  simp [ip, Matrix.trace_one]

theorem ip_two_one : ip ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 = 2 := by
  simp [ip, Matrix.trace_one]

/-- **The hypotheses of `PrimalFromFailure` hold together**: Hermitian data, `A_0 = I`,
`b_0 = R = 1`, `X = 1 ⪰ 0` with trace `1`, `D_1` non-empty, `P_0(X)` empty. -/
theorem primalFromFailure_hypotheses :
    sdpOne.IsHermitianData ∧ sdpOne.A 0 = 1 ∧ sdpOne.b 0 = 1 ∧ (0 : ℝ) < 1 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef ∧ (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = ((1 : ℝ) : ℂ) ∧
      (sdpOne.dualBox 1).Nonempty ∧ sdpOne.polytope 1 0 1 = ∅ := by
  refine ⟨⟨isHermitian_two, fun _ => isHermitian_one⟩, rfl, rfl, one_pos, PosSemidef.one, by simp,
    ?_, ?_⟩
  · exact ⟨0, fun _ => le_rfl, by simp [SDP.dualValue, sdpOne]⟩
  · ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hy, hb⟩, hg⟩
    simp only [SDP.dualValue, sdpOne, Fin.sum_univ_one, one_mul] at hb
    simp only [SDP.gap, sdpOne, Fin.sum_univ_one, ip_one_one, ip_two_one, mul_one] at hg
    linarith

/-- The SDP with the constraints `Tr X ≤ 1` and `Tr X ≤ 0` and objective `0`, on `ℂ¹`. -/
def sdpTwo : SDP (Fin 1) (Fin 2) :=
  ⟨0, fun _ => 1, ![1, 0]⟩

/-- **Why `D_α` must be non-empty** (reading choice R5): for `sdpTwo`, `X = 1` (trace `R = 1`) and
`α = −1`, the other hypotheses of `PrimalFromFailure` hold, `D_α` and `P_0(X)` are empty, and no
positive multiple of `X` is primal feasible. -/
theorem empty_dualBox_counterexample :
    sdpTwo.IsHermitianData ∧ sdpTwo.A 0 = 1 ∧ sdpTwo.b 0 = 1 ∧
      sdpTwo.dualBox (-1) = ∅ ∧ sdpTwo.polytope (-1) 0 1 = ∅ ∧
      ∀ s : ℝ, 0 < s → ¬ sdpTwo.PrimalFeasible (s • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hbox : sdpTwo.dualBox (-1) = ∅ := by
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hy, hb⟩
    simp only [SDP.dualValue, sdpTwo, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero] at hb
    linarith [hy 0]
  refine ⟨⟨isHermitian_zero, fun _ => isHermitian_one⟩, rfl, rfl, hbox, ?_, ?_⟩
  · ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hy, -⟩
    rw [hbox] at hy
    exact hy
  · rintro s hs ⟨-, hc⟩
    have h1 := hc 1
    simp [sdpTwo, ip, Matrix.trace_one] at h1
    linarith

/-! ## Oracles -/

/-- **Oracles exist**: for `ε ≥ 0`, answering with some vector of `P_ε(X)` when there is one and
failing otherwise is an `ε`-approximate Oracle. -/
theorem exists_oracle {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (P : SDP ι κ)
    (α ε : ℝ) (hε : 0 ≤ ε) : ∃ O, P.IsOracle α ε O := by
  classical
  refine ⟨fun X => if h : (P.polytope α ε X).Nonempty then some h.some else none, fun X => ?_⟩
  by_cases h : (P.polytope α ε X).Nonempty
  · refine ⟨fun y hy => ?_, fun hn => ?_⟩
    · simp only [h, dite_true, Option.some.injEq] at hy
      rw [← hy]
      exact h.some_mem
    · simp [h] at hn
  · refine ⟨fun y hy => ?_, fun _ => ?_⟩
    · simp [h] at hy
    · rw [Set.not_nonempty_iff_eq_empty] at h
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy, hg⟩
      have : y ∈ P.polytope α ε X := ⟨hy, by linarith⟩
      rw [h] at this
      exact this

/-- `‖0‖ ≤ 0` and `I ∈ [0, 1]` in the Loewner forms. -/
theorem normLE_zero_inInterval_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormLE (0 : Matrix ι ι ℂ) 0 ∧ InInterval (1 : Matrix ι ι ℂ) 0 1 := by
  refine ⟨⟨by simpa using PosSemidef.zero, by simpa using PosSemidef.zero⟩,
    by simpa using PosSemidef.one, by simpa using PosSemidef.zero⟩

end

end QCertBench.MMW
