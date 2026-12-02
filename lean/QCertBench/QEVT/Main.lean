import QCertBench.QEVT.Theorem56

/-!
# QEVT: the main theorem

`statement : Statement` proves the frozen statement of item `QEVT`, GSLW Theorem 56 (with `‖A‖ ≤ α`,
QEVT-1) and the first sentence of its proof. Public lemmas for later items (for example `qsvtgibbs`,
GSLW §5.3):
* `theorem56`, `svFunction` (`svOdd_eq_aeval`, `svEven_eq_aeval`): the two claims;
* `of_parts`: Theorem 56 from any two parts of parity `N` and `N − 1` with `Ph + Pl = 2P`;
* `branch`: one part, Corollary 18 with Lemma 22 for a block-encoding, `‖½(⟨0|U_Φ|0⟩ + ⟨0|U_{−Φ}|0⟩) −
  P_ℜ(A/α)‖ ≤ 4n√(ε/α)`;
* `realPart_robust`: Lemma 22 for `P_ℜ = ℜ[Q]`;
* the circuit: `prog`, `block_prog`, `counts_prog`, `prog_mem_unitaryGroup`, `act_core`, `act_gadget`,
  `crzMat_eq`;
* `compress`, `lift`, `block_aeval_lift`.
-/

namespace QCertBench.QEVT

universe u

/-- **Item `QEVT`**: GSLW Theorem 56 and `P^{(SV)}(A) = P(A)` for self-adjoint `A`. -/
theorem statement : Statement.{u} :=
  ⟨fun E _ _ _ => svFunction E, theorem56⟩

end QCertBench.QEVT
