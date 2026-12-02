import QCertBench.SMOOTHHAM.Statement
import QCertBench.BLOCKENC.Main
import QCertBench.DENSITY.Basic
import QCertBench.CIRCUIT.Gates
import QCertBench.SMOOTHHAM.Lemma39

/-!
# SMOOTHHAM: sanity checks (not part of the proof)

* `series_hyps_hold`: the series hypotheses hold for `f = 1` (`a₀ = 1`, all other `a_ℓ = 0`) with `B = 1`, for every
  `x₀`, `r` and `δ`.
* `hyps_hold`: for every `x₀`, `r ≥ |x₀|`, `J`, `γ` and `ε ≥ 0`, the Hamiltonian `H = 0` and BLOCKENC's trivial
  encoding `V` of `W = I` satisfy the hypotheses on `H` and `V` (`a = 0`).
* `ctrlSim_zero_ham`, `ctrlSim_zero`: `W = I` for `H = 0` and for `γ = 0`.
* `signedVal_zero`, `signedVal_one`: with `J = 0`, `|0⟩` holds `m = 0` and `|1⟩` holds `m = −1`, so Definition 35
  runs over `m ∈ {−1, 0}` for `M = 1`.
* Added 2026-11-13 after Astra's review (note N1), for the whole parameter ranges:
  * `series_hyps_hold_zero`: the series hypotheses hold for `f = 0` (all `a_ℓ = 0`) for every `x₀, r, δ` and `B ≥ 0`;
  * `hyps_hold_general`: for every `a, s, J, γ, x₀`, `r ≥ 0` and `ε ≥ 0`, the Hamiltonian `H = x₀I` and
    `V = I_a ⊗ W`, an exact `(1, a, 0)`-block-encoding of `W`, satisfy the hypotheses on `H` and `V`.
-/

namespace QCertBench.SMOOTHHAM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

theorem series_hyps_hold (x₀ r δ : ℝ) :
    (∀ x ∈ Set.Icc (-r) r,
      HasSum (fun ℓ => (if ℓ = 0 then (1 : ℝ) else 0) * x ^ ℓ) ((fun _ : ℝ => (1 : ℝ)) (x₀ + x))) ∧
    Summable (fun ℓ => (r + δ) ^ ℓ * |if ℓ = 0 then (1 : ℝ) else 0|) ∧
    ∑' ℓ, (r + δ) ^ ℓ * |if ℓ = 0 then (1 : ℝ) else 0| ≤ 1 := by
  have h1 : ∀ x : ℝ, (fun ℓ : ℕ => (if ℓ = 0 then (1 : ℝ) else 0) * x ^ ℓ) =
      fun ℓ => if ℓ = 0 then 1 else 0 := by
    intro x
    funext ℓ
    split_ifs with h <;> simp [h]
  have h2 : (fun ℓ : ℕ => (r + δ) ^ ℓ * |if ℓ = 0 then (1 : ℝ) else 0|) =
      fun ℓ => if ℓ = 0 then 1 else 0 := by
    funext ℓ
    split_ifs with h <;> simp [h]
  refine ⟨fun x _ => ?_, ?_, ?_⟩
  · rw [h1]
    exact hasSum_ite_eq 0 1
  · rw [h2]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  · rw [h2, (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq]

lemma kron_sum_left {m n : ℕ} {ι : Type*} (t : Finset ι) (A : ι → Op m) (B : Op n) :
    ∑ i ∈ t, DENSITY.kron (A i) B = DENSITY.kron (∑ i ∈ t, A i) B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [DENSITY.kron]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    simp only [DENSITY.kron, Matrix.add_kronecker, Matrix.reindex_apply, Matrix.submatrix_add]
    rfl

theorem ctrlSim_zero_ham (J : ℕ) (γ : ℝ) (s : ℕ) : ctrlSim J γ (0 : Op s) = 1 := by
  have h : ∀ b : Qubits (J + 1), expI ((signedVal b : ℝ) * γ) (0 : Op s) = 1 := by
    intro b
    simp [expI]
  simp only [ctrlSim, h]
  rw [kron_sum_left, sum_proj, DENSITY.kron_one_one]

theorem ctrlSim_zero (J s : ℕ) (H : Op s) : ctrlSim J 0 H = 1 := by
  have h : ∀ b : Qubits (J + 1), expI ((signedVal b : ℝ) * 0) H = 1 := by
    intro b
    simp [expI]
  simp only [ctrlSim, h]
  rw [kron_sum_left, sum_proj, DENSITY.kron_one_one]

theorem hyps_hold (s J : ℕ) (γ : ℝ) {x₀ r ε : ℝ} (hr : |x₀| ≤ r) (hε : 0 ≤ ε) :
    (0 : Op s).IsHermitian ∧ ‖(0 : Op s) - (x₀ : ℂ) • (1 : Op s)‖ ≤ r ∧
      IsBlockEncoding 1 0 (ε / 2) (ctrlSim J γ (0 : Op s)) (trivialEnc (ctrlSim J γ (0 : Op s))) := by
  refine ⟨Matrix.isHermitian_zero, ?_, ?_⟩
  · rw [zero_sub, norm_neg, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  · rw [ctrlSim_zero_ham]
    obtain ⟨hU, h1, -, hb⟩ := BLOCKENC.statement.2 ((J + 1) + s) 1 (one_mem _)
    exact ⟨hU, h1, by positivity, hb.trans (by positivity)⟩

theorem signedVal_zero : signedVal (J := 0) ![0] = 0 := by
  unfold signedVal CIRCUIT.toNat
  simp

theorem signedVal_one : signedVal (J := 0) ![1] = -1 := by
  unfold signedVal CIRCUIT.toNat
  norm_num

/-- The series hypotheses for `f = 0`, every `x₀, r, δ` and every `B ≥ 0` (added 2026-11-13, Astra's note N1). -/
theorem series_hyps_hold_zero (x₀ r δ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (∀ x ∈ Set.Icc (-r) r,
      HasSum (fun ℓ : ℕ => (0 : ℝ) * x ^ ℓ) ((fun _ : ℝ => (0 : ℝ)) (x₀ + x))) ∧
    Summable (fun ℓ : ℕ => (r + δ) ^ ℓ * |(0 : ℝ)|) ∧
    ∑' ℓ : ℕ, (r + δ) ^ ℓ * |(0 : ℝ)| ≤ B := by
  refine ⟨fun x _ => ?_, ?_, ?_⟩
  · simp
  · simp
  · simpa using hB

/-- The hypotheses on `H` and `V` for every `a, s, J, γ, x₀`, `r ≥ 0`, `ε ≥ 0`: `H = x₀I` and `V = I_a ⊗ W`
(added 2026-11-13, Astra's note N1). -/
theorem hyps_hold_general (a s J : ℕ) (γ x₀ : ℝ) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    ((x₀ : ℂ) • (1 : Op s)).IsHermitian ∧
      ‖(x₀ : ℂ) • (1 : Op s) - (x₀ : ℂ) • (1 : Op s)‖ ≤ r ∧
      IsBlockEncoding 1 a (ε / 2) (ctrlSim J γ ((x₀ : ℂ) • (1 : Op s)))
        (DENSITY.kron (1 : Op a) (ctrlSim J γ ((x₀ : ℂ) • (1 : Op s)))) := by
  have hH : ((x₀ : ℂ) • (1 : Op s)).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_smul]
  have hW : ctrlSim J γ ((x₀ : ℂ) • (1 : Op s)) ∈ unitaryGroup (Qubits ((J + 1) + s)) ℂ := by
    rw [ctrlSim_eq]
    exact bdiag_mem fun _ => expI_mem _ hH _
  have hb : block (a := a) (DENSITY.kron (1 : Op a) (ctrlSim J γ ((x₀ : ℂ) • (1 : Op s)))) =
      ctrlSim J γ ((x₀ : ℂ) • (1 : Op s)) := by
    have h := block_kron_one (a := a) (ctrlSim J γ ((x₀ : ℂ) • (1 : Op s))) 1 1
    simpa only [Matrix.mul_one, DENSITY.kron_one_one, block_one] using h
  refine ⟨hH, by rw [sub_self, norm_zero]; exact hr, kron_mem (one_mem _) hW, one_pos, by positivity, ?_⟩
  rw [hb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  positivity

end QCertBench.SMOOTHHAM
