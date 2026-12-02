import QCertBench.LCUNONUNIT.Programs
import QCertBench.LCUEXACT.Sanity
import QCertBench.AAUNK.Sanity

/-!
# LCUNONUNIT: sanity checks

Not part of the proof. They show that the hypotheses of the claims can hold together:

* **`U` exists**: item `LCUEXACT`'s SELECT (the identity on the unused labels) acts as
  `∑_i |i⟩⟨i| ⊗ U_i` on the used labels (`LCUNONUNIT.select_isSelectOn`, in `Lemma6.lean`), and it is
  unitary when every `U_i` is.
* **Blocks** (`isBlockOf_one`, `isBlockOf_hadamard`): `I` is a block of `I` for every `t`, and the
  non-unitary `2^{-1/2} I` is a block of the Hadamard gate on one ancilla qubit (`t = 1`).
* **All hypotheses at once** (`hyps_hold`): for every `K ≥ 1`, `m` with `K ≤ 2^m`, `t`, `s` and
  every `α_i > 0`, with `U_i = T_i = I`, `U` = SELECT, `V` a unitary with `V|0⟩ = prepState m α`
  (item `LCUEXACT`'s `exists_prepare`), `P_B = I` and `|b⟩ = |0⟩`: then `M|b⟩ = α|0⟩ ≠ 0`.
  `Lemma7` also assumes a non-empty register, `0 < m + (t + s)`, which `hyps_hold` does not assert: its
  witnesses serve `Lemma7` for the sizes with `0 < m + (t + s)` (added after the review, Astra's remark
  with note N1).
* **Runs exist** (`exists_run`): `𝒜 = V†UV(I ⊗ P_B)` is unitary for unitary boxes
  (`LCUNONUNIT.progA_mem`, in `Programs.lean`), so item `AAUNK`'s `exists_run` gives a run of QSearch for
  it, for every `c > 1`.
-/

namespace QCertBench.LCUNONUNIT.Sanity

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT Matrix

noncomputable section

variable {K m t s : ℕ}

/-- **`I` is a block of `I`**, for every number `t` of ancilla qubits. -/
theorem isBlockOf_one : IsBlockOf (1 : Op (t + s)) (1 : Op s) := by
  intro φ
  refine ⟨0, ?_, map_zero _⟩
  rw [act_one, act_one, add_zero]
  rfl

/-- `H|0⟩ = 2^{-1/2}(|0⟩ + |1⟩)`. -/
lemma hadamard_ket0 :
    act Gate.H.mat (ket 0) =
      ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket (0 : Qubits 1) +
        ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket ![1] := by
  have hs : ((Real.sqrt (1 / 2) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [one_div, Real.sqrt_inv, Complex.ofReal_inv]
  rw [act_ket, hs]
  ext x
  have hx : x = ![x 0] := funext fun i => by fin_cases i; rfl
  simp only [Gate.mat, op1, hadamardMat, of_apply, PiLp.add_apply, PiLp.smul_apply, ket_apply,
    smul_eq_mul]
  rw [hx]
  generalize x 0 = c
  fin_cases c <;> simp [funext_iff]

/-- **A non-unitary block**: `2^{-1/2} I` is a block of the Hadamard gate on one ancilla qubit. -/
theorem isBlockOf_hadamard :
    IsBlockOf (embed (Fin.castAddEmb s) Gate.H.mat) (((Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Op s)) := by
  intro φ
  refine ⟨tensor (((Real.sqrt (1 / 2) : ℝ) : ℂ) • ket ![1]) φ, ?_, ?_⟩
  · rw [embed_castAddEmb, act_reindex_kronecker, hadamard_ket0, tensor_add_left,
      tensor_smul_left, tensor_smul_left, act_smul, _root_.smul_apply, act_one,
      one_apply_eq_self, tensor_smul_right, tensor_smul_left]
  · refine state_ext_append fun x y => ?_
    rw [measProj_apply]
    have hw : Fin.append x y ∘ Fin.castAddEmb s = x := funext fun i => Fin.append_left x y i
    rw [hw]
    split_ifs with hx
    · subst hx
      have h01 : ¬ (0 : Qubits 1) = ![1] := fun h => absurd (congrFun h 0) (by simp)
      rw [tensor_append, PiLp.smul_apply, ket_apply, ite_eq_right h01, smul_zero, zero_mul]
      rfl
    · rfl

/-- **The hypotheses of `Lemma6`, `Eq10` and `Lemma7` hold together**, for every `K ≥ 1`, `m` with
`K ≤ 2^m`, `t`, `s` and every `α_i > 0` (for `Lemma7`, with its size condition `0 < m + (t + s)`). -/
theorem hyps_hold (hK : 1 ≤ K) (hKm : K ≤ 2 ^ m) {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ (T : Fin K → Op s) (Us : Fin K → Op (t + s)) (PB : Op s) (U : Op (m + (t + s))) (V : Op m)
      (b : State s),
      (∀ i, Us i ∈ unitaryGroup (Qubits (t + s)) ℂ) ∧ (∀ i, IsBlockOf (Us i) (T i)) ∧
      PB ∈ unitaryGroup (Qubits s) ℂ ∧ U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ ∧
      V ∈ unitaryGroup (Qubits m) ℂ ∧ act V (ket 0) = prepState m α ∧ IsSelectOn U Us ∧
      act PB (ket 0) = b ∧ act (lcu α T) b ≠ 0 := by
  have ha0 : α ≠ 0 := fun h => (hα ⟨0, hK⟩).ne' (congrFun h _)
  obtain ⟨V, hV, hVk⟩ := exists_prepare hKm (fun i => (hα i).le) ha0
  refine ⟨fun _ => 1, fun _ => 1, 1, select m (fun _ => 1), V, ket 0, fun _ => one_mem _,
    fun _ => isBlockOf_one, one_mem _, select_mem_unitaryGroup fun _ => one_mem _, hV, hVk,
    select_isSelectOn _, by rw [act_one]; rfl, ?_⟩
  have hsum : lcu α (fun _ => (1 : Op s)) = ((∑ i, α i : ℝ) : ℂ) • 1 := by
    rw [lcu, Complex.ofReal_sum, Finset.sum_smul]
  rw [hsum, act_smul, _root_.smul_apply, act_one, one_apply_eq_self]
  intro h
  have hpos : (0 : ℝ) < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have h2 := congrArg norm h
  rw [norm_smul, norm_ket, mul_one, norm_zero, Complex.norm_real, Real.norm_eq_abs] at h2
  exact hpos.ne' (abs_eq_zero.1 h2)

/-- **Runs exist**: QSearch with `𝒜 = V†UV(I ⊗ P_B)` and the flags has a run, for every `c > 1`
(item `AAUNK`'s `exists_run`). -/
theorem exists_run {PB : Op s} {U : Op (m + (t + s))} {V : Op m}
    (hPB : PB ∈ unitaryGroup (Qubits s) ℂ) (hU : U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ)
    (hV : V ∈ unitaryGroup (Qubits m) ℂ) {c : ℝ} (hc : 1 < c) :
    ∃ (P : MeasureTheory.Measure (ℕ → AAUNK.Round (m + (t + s))))
      (_ : MeasureTheory.IsProbabilityMeasure P),
      AAUNK.IsRun c ((progA m t s).eval (oracles PB U V)) (flagsZero m t s) P (fun l ω => ω l) :=
  AAUNK.Sanity.exists_run (progA_mem hPB hU hV) _ hc

end

end QCertBench.LCUNONUNIT.Sanity
