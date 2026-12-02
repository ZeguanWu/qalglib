import QCertBench.AAEXACT.Method2

/-!
# AAEXACT: main theorem

`statement` is the theorem of item `AAEXACT`: the frozen `Statement` (`Statement.lean`; SHA-256 in
`items/AAEXACT/FROZEN.sha256`). The route is BHMT §2.1's (`items/AAEXACT/ITEM.md`, "Proof route"):
* `Real.lean`: the angles of Method 1 and the count bounds `1/√a ≤ 2m̄ + 1 ≤ 4/√a`;
* `Method1.lean`: Eq. (8) at `θ̄ = π/(4m̄ + 2)` (item `AA`'s `measureAfter_proof`), the program of
  Method 1 as item `AA`'s `Q^{m̄}` for `𝒜 ⊗ ℬ` and the good outcomes `chiB χ`, its counts, and
  Theorem 4;
* `Method2.lean`: Lemma 5 (item `PHASEREFL`) after Eq. (8), Eqs. (11) ⟺ (12), the range of the right
  side of Eq. (12) and the size of its left side (corrected, issue AAEXACT-1), and Method 2.
-/

namespace QCertBench.AAEXACT

theorem statement : Statement :=
  ⟨angles_proof, certainAfter_proof, integerCase_proof, modified_proof, method1_proof,
    countBounds_proof, theorem4_proof, eq11Certain_proof, eq11Iff12_proof, eq12Range_proof,
    eq12Lhs_proof, method2_proof⟩

end QCertBench.AAEXACT
