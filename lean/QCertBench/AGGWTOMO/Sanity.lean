import QCertBench.AGGWTOMO.Statement
import QCertBench.QLSP.Sanity
import QCertBench.BLOCKENC.Sanity

/-!
# AGGWTOMO: the hypotheses can hold (non-vacuity, AGENTS.md §3 step 2.3)

* `one_hyps`, `d_one`: for every `m` and `1 ≤ d ≤ 2^m` the identity is a unitary with
  `U|0⟩ = |0⟩ ∈ ℂ^d`, so the hypotheses of `Proposition22` and `Theorem23` hold together; `d = 1`
  (here `ψ ∝ |0⟩`) is allowed for every `m`, including `m = 0`.
* `basis_hyps`: every basis state `|j⟩` with `j ∈ [d]` is `U|0⟩` for a unitary `U`, with `α = e_j`.
* `trivial_eps`, `zero_estimate_fails`: for `ε ≥ 1` the estimate `0` is always within `ε` of `α` in
  `ℓ_∞` (the trivial case), and for `ε < 1` it is not, already for `U = 1`: the success conditions
  are not trivial.
* `cor9_hyps`: the hypotheses of `Corollary9` (and of `Lemma5`, `Lemma3`) hold together for every
  `d`, `ε`: `W = X ⊗ I` on `1 + d b` qubits is a `1`-block-encoding of `diag(0)`, and `f = 0` is
  near-linear with gradient `g = 0`. Its failure event `ε < ‖k − g‖` is not empty (`k = 4·1`).
* `lemma3_same_prep`: issue AGGWTOMO-3, with `U_y` on both sides the weights are `|⟨x|U_y|0⟩|²`.
* `ranges`: the parameter ranges are not empty.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

lemma toNat_zero' {m : ℕ} : toNat (0 : Qubits m) = 0 :=
  BLOCKENC.toNat_zero

lemma amp_one {m : ℕ} (i : Qubits m) : amp (1 : Op m) i = if i = 0 then 1 else 0 := by
  rw [amp, act_one]
  exact ket_apply 0 i

/-- The identity prepares `|0⟩`, which lies in `ℂ^d` for every `d ≥ 1`. -/
theorem one_hyps (m d : ℕ) (hd : 1 ≤ d) :
    (1 : Op m) ∈ unitaryGroup (Qubits m) ℂ ∧ InDim d (1 : Op m) := by
  refine ⟨one_mem _, fun i hi => ?_⟩
  rw [amp_one, ite_eq_right]
  rintro rfl
  rw [toNat_zero'] at hi
  omega

/-- `d = 1` is allowed for every `m` (`1 ≤ 2^m`), and then `ψ ∝ |0⟩`. -/
theorem d_one (m : ℕ) : 1 ≤ 2 ^ m ∧ ∀ U : Op m, InDim 1 U → ∀ i, i ≠ 0 → amp U i = 0 := by
  refine ⟨Nat.one_le_two_pow, fun U hU i hi => hU i ?_⟩
  by_contra h
  have h0 : toNat i = 0 := by omega
  apply hi
  have hinj := (toNat_bijOn (n := m)).injOn (Set.mem_univ i) (Set.mem_univ 0)
  exact hinj (h0.trans toNat_zero'.symm)

/-- A basis state: for every label `j ∈ [d]` there is a unitary `U` with `U|0⟩ = |j⟩`; its
amplitudes are `α = e_j` and lie in `ℂ^d`. -/
theorem basis_hyps (m d : ℕ) (j : Qubits m) (hj : toNat j < d) :
    ∃ U : Op m, U ∈ unitaryGroup (Qubits m) ℂ ∧ InDim d U ∧
      ∀ i, amp U i = if i = j then 1 else 0 := by
  obtain ⟨U, hU, hUj⟩ := QLSP.exists_unitary_ket_zero (norm_ket j)
  have hamp : ∀ i, amp U i = if i = j then 1 else 0 := fun i => by
    rw [amp, hUj, ket_apply]
  refine ⟨U, hU, fun i hi => ?_, hamp⟩
  rw [hamp, ite_eq_right]
  rintro rfl
  omega

lemma norm_amp_le_one {m : ℕ} {U : Op m} (hU : U ∈ unitaryGroup (Qubits m) ℂ) (i : Qubits m) :
    ‖amp U i‖ ≤ 1 := by
  have hn : ‖act U (ket 0)‖ = 1 := (AA.norm_act_unitary hU _).trans (norm_ket 0)
  have h := EuclideanSpace.norm_sq_eq (act U (ket 0))
  rw [hn, one_pow] at h
  have hle : ‖act U (ket 0) i‖ ^ 2 ≤ 1 := by
    rw [h]
    exact Finset.single_le_sum (f := fun j => ‖act U (ket 0) j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h0 := norm_nonneg (act U (ket 0) i)
  rw [amp]
  nlinarith

/-- **The trivial case `ε ≥ 1`**: the estimate `0` is within `ε` of every amplitude. -/
theorem trivial_eps {m : ℕ} {U : Op m} (hU : U ∈ unitaryGroup (Qubits m) ℂ) {ε : ℝ} (hε : 1 ≤ ε) :
    ∀ i, ‖(0 : ℂ) - amp U i‖ ≤ ε := fun i => by
  rw [zero_sub, norm_neg]
  exact (norm_amp_le_one hU i).trans hε

/-- For `ε < 1` the estimate `0` fails for `U = 1`: the `ℓ_∞` success condition is not trivial. -/
theorem zero_estimate_fails (m : ℕ) {ε : ℝ} (hε : ε < 1) :
    ∃ i, ε < ‖(0 : ℂ) - amp (1 : Op m) i‖ := by
  refine ⟨0, ?_⟩
  rw [amp_one, ite_eq_left rfl, zero_sub, norm_neg, norm_one]
  exact hε

/-- The operator `X ⊗ I` on one ancilla and `s` system qubits. -/
def xAnc (s : ℕ) : Op (1 + s) :=
  embed (Fin.castAddEmb s) Gate.X.mat

lemma xAnc_mem (s : ℕ) : xAnc s ∈ unitaryGroup (Qubits (1 + s)) ℂ :=
  embed_mem_unitaryGroup _ (gates_unitary 1 Gate.X).1

lemma block_xAnc (s : ℕ) : block (xAnc s) = 0 := by
  ext x y
  rw [block_apply, xAnc, embed_apply]
  split_ifs with h
  · simp [Gate.mat, op1, pauliXMat, Function.comp_def]
  · rfl

/-- **The hypotheses of Corollary 9 hold together**: `X ⊗ I` is a `1`-block-encoding of the
diagonal matrix of `f = 0`, which is near-linear with `g = 0`. -/
theorem cor9_hyps (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsBlockEncoding 1 1 0 (Matrix.diagonal fun _ : Qubits (d * gradBits ε) => ((0 : ℝ) : ℂ))
        (xAnc (d * gradBits ε)) ∧
      NearLinear (d := d) (b := gradBits ε) ε (fun _ => 0) 0 := by
  refine ⟨⟨xAnc_mem _, one_pos, le_rfl, ?_⟩, ?_⟩
  · rw [block_xAnc]
    simp
  · unfold NearLinear
    have h : ∀ x : Qubits (d * gradBits ε),
        |(0 : ℝ) - (0 : Fin d → ℝ) ⬝ᵥ JORDANGRAD.gridVec x| ≤ ε * cor9Beta / (6 * Real.pi) := by
      intro x
      simp only [zero_dotProduct, sub_zero, abs_zero, cor9Beta]
      positivity
    have h0 : (Finset.univ.filter fun x : Qubits (d * gradBits ε) =>
        ¬ |(0 : ℝ) - (0 : Fin d → ℝ) ⬝ᵥ JORDANGRAD.gridVec x| ≤ ε * cor9Beta / (6 * Real.pi)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ => not_not.2 (h x)
    rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity

/-- The failure event of Corollary 9 is not empty: `k = 4·1` is more than `ε ≤ 1/6` from `g = 0`
(for `d ≥ 1`). -/
theorem cor9_event_nonempty (d : ℕ) (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≤ 1 / 6) :
    ε < ‖(fun _ : Fin d => (4 : ℝ)) - 0‖ := by
  have h : ‖(fun _ : Fin d => (4 : ℝ)) - 0‖ = 4 := by
    rw [sub_zero]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [pi_norm_const (4 : ℝ), Real.norm_of_nonneg (by norm_num)]
  rw [h]
  linarith

/-- **Issue AGGWTOMO-3 (the printed Lemma 3 with `U_y` on both sides).** If the same state
preparation `P` is used as `U_y` and `U_y†`, the weight of each index is `|⟨x|P|0⟩|²`, real and
non-negative (with BELINCOMB's first equality, the block is `∑_x |⟨x|P|0⟩|² (block of U_x)`). For
`y_j = −1` the printed amplitude `√y_j = i` gives the weight `conj(i)·i = +1 = |y_j|`, not `y_j`. -/
theorem lemma3_same_prep {b : ℕ} (P : Op b) (x : Qubits b) :
    BELINCOMB.pairWeight P P x = ((‖act P (ket 0) x‖ ^ 2 : ℝ) : ℂ) ∧
      star Complex.I * Complex.I = 1 := by
  refine ⟨?_, by simp⟩
  rw [BELINCOMB.pairWeight, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- The parameter ranges of the statement are not empty. -/
theorem ranges :
    (0 : ℝ) < 1 / 6 ∧ (1 : ℝ) / 6 ≤ 1 / 6 ∧ (1 : ℕ) ≤ 2 ^ 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
      (2 : ℝ) ≤ 2 := by
  norm_num

end

end QCertBench.AGGWTOMO
