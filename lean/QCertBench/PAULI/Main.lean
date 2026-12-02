import QCertBench.PAULI.Theorem1

/-!
# PAULI: the main theorem

`statement : Statement`, the frozen statement of `QCertBench.PAULI.Statement`.

For later items (`stabsim`, `rossselinger`, `shadows`, `dfe`):
* `Strings`: `prodOp`, `pauliString_mul`, `pauliString_comm`, `pauliString_trace_mul`, `pauli_expansion`,
  `trace_mul_eq_sum_chi`, `embed_pauliString`.
* `Group`: `mem_pauliGroup_iff`, `card_pauliGroup`, `pU`, `zAt`, `xAt`.
* `Conj`: `conj_embed`, the tables `hI_conj`, `pI_conj`, `cI_conj`, `instr_conj`, `exists_circuit_inverse`.
* `Reduce`: `exists_to_Z`, `exists_to_X`, `Maps`.
* `Generation`: `exists_circuit_of_clifford`, `clifford_conj_string`.
* `Stabilizer`: `avgOp`, `avgOp_eq_ketbra` (`|ψ⟩⟨ψ| = (1/2ⁿ) ∑_{g ∈ S(ψ)} g` for a stabilizer state).
* `Theorem1`: `stab_commute`, `stab_phase`, `measRun_card`, `isCliffordState_of_card`.
-/

namespace QCertBench.PAULI

/-- The theorem of item `PAULI`. -/
theorem statement : Statement :=
  ⟨pauliMatrices, pauliStrings, pauliOrthogonal, pauliBasis, characteristicFunction, pauliGroup_claim,
    gateConjugations, cliffordMembers, cliffordGeneration, stabilizerBasics, groupDeterminesState,
    generatorsDetermineState, stabilizerTheorem⟩

end QCertBench.PAULI
