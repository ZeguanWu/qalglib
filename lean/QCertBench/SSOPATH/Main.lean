import QCertBench.SSOPATH.Families

/-!
# SSOPATH: the main theorem

`statement : Statement` proves the frozen statement of item `SSOPATH` (library block `ssopath`):
* `generalPath` (`Families.lean`): `∂_s A(s) = −G`, `G² = 1 + 1 ⊗ A²`, `‖G‖ ≤ √2`, and `PathFacts` for
  `|x(s)⟩ = solState (A(s)) |b̄⟩` by `pathFacts_of` (`Bound.lean`), whose derivative is Eq. (15)
  (`hasDerivAt_xs`, `Deriv.lean`);
* `posPath` (`Families.lean`): the same for `A(s) = (1 − s)1 + sA` and `|b⟩`, with `‖1 − A‖ ≤ 1` (issue SSO-14).
-/

namespace QCertBench.SSOPATH

/-- **The statement of item `SSOPATH`**. -/
theorem statement : Statement :=
  ⟨generalPath, posPath⟩

end QCertBench.SSOPATH
