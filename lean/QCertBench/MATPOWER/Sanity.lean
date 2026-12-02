import QCertBench.MATPOWER.Statement
import QCertBench.BLOCKENC.Main
import QCertBench.DENSITY.Basic
import QCertBench.CIRCUIT.Gates

/-!
# MATPOWER: sanity checks (not part of the proof)

* `hyps_hold`: the hypotheses of Lemmas 9–10 hold together for every `s`, `κ ≥ 2` and `δ ≥ 0`: `H = I` is Hermitian
  with `I/κ ⪯ I ⪯ I`, and BLOCKENC's trivial encoding of `I` is a `(1, 0, 0)`-block-encoding of `I`, so also an
  `(1, 0, δ)`-block-encoding.
* `eval_call`, `uses_call`: one use of the oracle is the oracle and counts once.
* `signedVal_zero`, `signedVal_one`: with `J = 0`, the register `|0⟩` holds `m = 0` and `|1⟩` holds `m = −1`, so
  Definition 51 runs over `m ∈ {−1, 0}` for `M = 1`.
* `ctrlSim_zero`: the controlled simulation for `γ = 0` is the identity.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped ComplexOrder

lemma sandwiched_one (s : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) : Sandwiched κ (1 : Op s) := by
  constructor
  · have h : (1 : Op s) - ((κ⁻¹ : ℝ) : ℂ) • (1 : Op s) = (((1 - κ⁻¹ : ℝ) : ℝ) : ℂ) • (1 : Op s) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [h]
    exact Matrix.PosSemidef.one.smul (by
      have : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
      exact_mod_cast sub_nonneg.2 this)
  · rw [sub_self]
    exact Matrix.PosSemidef.zero

theorem hyps_hold (s : ℕ) {κ δ : ℝ} (hκ : 2 ≤ κ) (hδ : 0 ≤ δ) :
    (1 : Op s).IsHermitian ∧ Sandwiched κ (1 : Op s) ∧
      IsBlockEncoding 1 0 δ (1 : Op s) (trivialEnc (1 : Op s)) := by
  refine ⟨Matrix.isHermitian_one, sandwiched_one s (by linarith), ?_⟩
  obtain ⟨hU, h1, -, hb⟩ := BLOCKENC.statement.2 s 1 (one_mem _)
  exact ⟨hU, h1, hδ, hb.trans hδ⟩

theorem eval_call {k : ℕ} (U : Op k) : (Alg.call : Alg k k).eval U = U :=
  rfl

theorem uses_call {k : ℕ} : (Alg.call : Alg k k).uses = 1 :=
  rfl

theorem signedVal_zero : signedVal (J := 0) ![0] = 0 := by
  unfold signedVal CIRCUIT.toNat
  simp

theorem signedVal_one : signedVal (J := 0) ![1] = -1 := by
  unfold signedVal CIRCUIT.toNat
  norm_num

lemma kron_sum_left {m n : ℕ} {ι : Type*} (t : Finset ι) (A : ι → Op m) (B : Op n) :
    ∑ i ∈ t, DENSITY.kron (A i) B = DENSITY.kron (∑ i ∈ t, A i) B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [DENSITY.kron]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    simp only [DENSITY.kron, Matrix.add_kronecker, Matrix.reindex_apply, Matrix.submatrix_add]
    rfl

theorem ctrlSim_zero (J s : ℕ) (H : Op s) : ctrlSim J 0 H = 1 := by
  have h : ∀ b : Qubits (J + 1), expI ((signedVal b : ℝ) * 0) H = 1 := by
    intro b
    simp [expI]
  simp only [ctrlSim, h]
  rw [kron_sum_left, sum_proj, DENSITY.kron_one_one]

end QCertBench.MATPOWER
