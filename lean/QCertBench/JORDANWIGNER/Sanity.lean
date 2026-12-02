import QCertBench.JORDANWIGNER.Statement

/-!
# JORDANWIGNER (with PAULIROT): sanity checks

The hypotheses of the claims can hold together, and the definitions of `Model` mean what its header
says on small cases.

* `TrotterFactors` assumes `w ≠ 0` and `M ≥ 1` (for example `w = M = 1`); `RxxIdentity` and
  `HubbardBasisChange` assume two or three distinct wires (they exist from `n = 2`, `n = 3`). The
  other claims have no hypotheses.
* The strings `str1`, `str2`, `str3` put their letters on the named wires; the Hubbard modes sit on
  distinct wires; on one qubit `c_0† = (σ_x + iσ_y)/2`; for two sites `H_K` is
  `-w X_0 X_1 - (μ/2)(Z_0 + Z_1)`.
-/

namespace QCertBench.JORDANWIGNER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV

noncomputable section

/-- The hypotheses of `TrotterFactors` hold for `w = 1`, `M = 1`. -/
example : (1 : ℝ) ≠ 0 ∧ 1 ≤ (1 : ℕ) := ⟨one_ne_zero, le_rfl⟩

/-- Two and three distinct wires exist (`RxxIdentity`, `HubbardBasisChange`). -/
example : (0 : Fin 2) ≠ 1 ∧ (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide

/-- `σ_z^{(2)}` on four wires. -/
example : str1 (2 : Fin 4) 3 = ![0, 0, 3, 0] := by decide

/-- `σ_x^{(0)} σ_x^{(1)}`. -/
example : str2 (0 : Fin 2) 1 1 1 = ![1, 1] := by decide

/-- `σ_x^{(0)} σ_z^{(1)} σ_x^{(2)}` and `σ_y^{(0)} σ_z^{(1)} σ_y^{(2)}`. -/
example : str3 (0 : Fin 3) 1 2 1 3 1 = ![1, 3, 1] ∧ str3 (0 : Fin 3) 1 2 2 3 2 = ![2, 3, 2] := by
  decide

/-- On a larger register the letters sit on the named wires, in any order of the wires. -/
example : str3 (3 : Fin 5) 1 4 2 3 2 = ![0, 3, 0, 2, 2] := by decide

/-- The modes of the Hubbard chain are on distinct wires: `(j, σ) ↦ 2j + σ` is injective. -/
example (N : ℕ) : Function.Injective fun p : Fin N × Fin 2 => spinWire p.1 p.2 := by
  rintro ⟨j, σ⟩ ⟨j', σ'⟩ h
  have h' : 2 * (j : ℕ) + σ = 2 * (j' : ℕ) + σ' := congrArg Fin.val h
  have := σ.isLt
  have := σ'.isLt
  have h1 : (j : ℕ) = j' := by omega
  have h2 : (σ : ℕ) = σ' := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- On one qubit the string before wire `0` is empty: `c_0† = (σ_x + iσ_y)/2`. -/
example : jwCreate (0 : Fin 1) = (1 / 2 : ℂ) • (pauliString ![1] + Complex.I • pauliString ![2]) := by
  have h1 : str1 (0 : Fin 1) 1 = ![1] := by decide
  have h2 : str1 (0 : Fin 1) 2 = ![2] := by decide
  simp [jwCreate, h1, h2]

/-- For two sites, `H_K = -w X_0 X_1 - (μ/2)(Z_0 + Z_1)`: the bond sum has the one pair `(0, 1)`. -/
example (w μ : ℝ) : kitaevQubit 2 w μ =
    (-(w : ℂ)) • pauliString ![1, 1] -
      ((μ : ℂ) / 2) • (pauliString ![3, 0] + pauliString ![0, 3]) := by
  have h1 : str2 (0 : Fin 2) 1 1 1 = ![1, 1] := by decide
  have h2 : str1 (0 : Fin 2) 3 = ![3, 0] := by decide
  have h3 : str1 (1 : Fin 2) 3 = ![0, 3] := by decide
  simp [kitaevQubit, Fin.sum_univ_two, h1, h2, h3]

end

end QCertBench.JORDANWIGNER
