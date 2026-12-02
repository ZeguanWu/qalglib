import QCertBench.SSOHAM.Pos
import QCertBench.SSOHAM.Schedule

/-!
# SSOHAM: the main theorem

`statement : Statement` proves the frozen statement of item `SSOHAM` (library block `ssoham`):
* `sigmaPM` (`Family.lean`): `σ^± = (X ± iY)/2` are LTQLSP's `σ₊`, `σ₋`;
* `aFacts` (`AMat.lean`): `A(s)` Hermitian, its square, `‖A(s)v‖ ≥ √Δ*(s)‖v‖`, invertible with
  `‖A(s)⁻¹‖ ≤ 1/√Δ*(s)`, its eigenvalues `±√((1 − s)² + (sλ)²)`, `‖A(s)‖ ≤ 1`;
* `generalFamily` (`AMat.lean`, `Family.lean`): `Spectral (A(s)) |b̄⟩ Δ*(s)` by `spectral_of`, with the gap (14) by
  SSO19's `B†B` argument (issue SSO-5); `V` invariant; `|x(0)⟩ = |−⟩|b⟩`, `|x(1)⟩ = |+⟩|x⟩`;
* `posFamily` (`Pos.lean`): the `A > 0` family (issue SSO-14);
* `schedule`, `grid` (`Schedule.lean`): (18), (22), (25), the unimodality of `1/Δ*` (issue SSO-8), and the grid
  with `q = ⌈4(L*)²/ε⌉`, `δ = (v_b − v_a)/q` (issues SSO-4, SSO-9).
-/

namespace QCertBench.SSOHAM

/-- **The statement of item `SSOHAM`**. -/
theorem statement : Statement :=
  ⟨sigmaPM, aFacts, generalFamily, posFamily, schedule, grid⟩

end QCertBench.SSOHAM
