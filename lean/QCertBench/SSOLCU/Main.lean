import QCertBench.SSOLCU.Eq49

/-!
# SSOLCU: the main theorem

`statement : Statement` proves the frozen statement of item `SSOLCU` (library block `ssolcu`):
* `expPiProj` (`Basic.lean`): `e^{iπQ} = 1 − 2Q` for a projector;
* `swapAction`, `eq40`, `printed40Fails` (`Eq40.lean`): Eq. (39); Eq. (40) with the conjugate outside the root
  in `U_x` and `F_j` padded (issues SSO-15, SSO-16); the printed (40) fails for every `s < 1`;
* `eq48`, `printed48Zero` (`Eq48.lean`): Eq. (48) with `P₀` inside `U_b̄e^{iπ·}U_b̄†`; with the printed `P` the
  right side is `0` (issue SSO-19);
* `eq49`, `vUnitary`, `htilHermitian`, `evolTilde` (`Eq49.lean`): the 32 unitaries with weights `(d+1)/16`,
  `H̃'` Hermitian, `e^{−itH̃'} = e^{−itH'} ⊗ P + 1 ⊗ (1 − P)`.
-/

namespace QCertBench.SSOLCU

/-- **The statement of item `SSOLCU`**. -/
theorem statement : Statement :=
  ⟨expPiProj, swapAction, eq40, printed40Fails, eq48, printed48Zero, eq49, vUnitary, htilHermitian,
    evolTilde⟩

end QCertBench.SSOLCU
