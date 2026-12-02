import QCertBench.CLUSTERGATES.Statement
import QCertBench.CLUSTER.Main

/-!
# CLUSTERGATES: sanity checks

Not part of the proof. They check the definitions against RBB03:

* **The bases** (Eq. (27)): `ŷ·σ⃗ = σ_y`; `𝓑(0)` is the `σ_x` basis and `𝓑(π/2)` the `σ_y` basis;
  the first state `(|0⟩ + e^{iφ}|1⟩)/√2` of `𝓑(φ)` has the eigenvalue `+1` of `r⃗(φ)·σ⃗`, the outcome
  `0`; the directions are unit vectors.
* **The clusters** (Fig. 2): the chain's lattice edges are `1–2–3–4–5`; the CNOT cluster's are the
  rows `1–…–7` and `9–…–15` and `4–8–12`.
* **The gate clusters** (Procedures 1–3): the bodies are qubits `2, 3, 4` of the chain and the eleven
  qubits `2–6, 8, 10–14` of the CNOT cluster; `sq s k` is the outcome of printed qubit `k`.
-/

namespace QCertBench.CLUSTERGATES.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES

noncomputable section

/-! ## The bases (RBB03 Eq. (27)) -/

lemma blochOp_yDir : blochOp yDir = pauliYMat := by
  simp [blochOp, yDir]

lemma blochOp_xyDir (φ : ℝ) :
    blochOp (xyDir φ) = ((Real.cos φ : ℝ) : ℂ) • pauliXMat + ((Real.sin φ : ℝ) : ℂ) • pauliYMat := by
  simp [blochOp, xyDir]

lemma xyDir_zero : xyDir 0 = xDir := by
  ext i
  fin_cases i <;> simp [xyDir, xDir]

lemma xyDir_pi_div_two : xyDir (Real.pi / 2) = yDir := by
  ext i
  fin_cases i <;> simp [xyDir, yDir]

/-- The first state of `𝓑(φ)` is the eigenvalue `+1` of `r⃗(φ)·σ⃗`. -/
lemma blochOp_xyDir_first (φ : ℝ) :
    blochOp (xyDir φ) *ᵥ ![1, Complex.exp ((φ : ℂ) * Complex.I)] =
      ![1, Complex.exp ((φ : ℂ) * Complex.I)] := by
  have h2 : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  rw [blochOp_xyDir, Complex.exp_mul_I]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliXMat, pauliYMat, Complex.ofReal_cos,
      Complex.ofReal_sin]
    linear_combination h2 - Complex.sin (φ : ℂ) ^ 2 * Complex.I_sq
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliXMat, pauliYMat, Complex.ofReal_cos,
      Complex.ofReal_sin]

lemma norm_xyDir (φ : ℝ) : ‖xyDir φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [xyDir, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]

lemma norm_yDir : ‖yDir‖ = 1 := by
  simp [yDir]

/-! ## The clusters (RBB03 Fig. 2) -/

lemma chain_adj (i j : Fin 5) :
    (clusterGraph chain5).Adj (chainQ i) (chainQ j) ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
  revert i j
  decide

/-- The lattice edges of the CNOT cluster: the two rows and `4 – 8 – 12` (printed labels `k + 1`). -/
def cnotEdge (i j : Fin 15) : Prop :=
  ((i : ℕ) < 7 ∧ (j : ℕ) < 7 ∧ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) ∨
    (8 ≤ (i : ℕ) ∧ 8 ≤ (j : ℕ) ∧ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) ∨
    ((i : ℕ) = 7 ∧ ((j : ℕ) = 3 ∨ (j : ℕ) = 11)) ∨ ((j : ℕ) = 7 ∧ ((i : ℕ) = 3 ∨ (i : ℕ) = 11))

instance (i j : Fin 15) : Decidable (cnotEdge i j) := by
  unfold cnotEdge; infer_instance

lemma cnot_adj (i j : Fin 15) :
    (clusterGraph cnot15).Adj (cnotQ i) (cnotQ j) ↔ cnotEdge i j := by
  revert i j
  decide

/-! ## The gate clusters (RBB03 Procedures 1–3) -/

lemma gChain_CM : gChain.CM = {chainQ 1, chainQ 2, chainQ 3} := by
  decide

lemma gCNOT_CM : gCNOT.CM =
    {cnotQ 1, cnotQ 2, cnotQ 3, cnotQ 4, cnotQ 5, cnotQ 7, cnotQ 9, cnotQ 10, cnotQ 11, cnotQ 12,
      cnotQ 13} := by
  decide

lemma sq_apply (s : cnot15 → Fin 2) (k : Fin 15) : sq s ((k : ℕ) + 1) = s (cnotQ k) := by
  simp [sq]

end

end QCertBench.CLUSTERGATES.Sanity
