import QCertBench.CTDTWALK.Theorems
import QCertBench.CTDTWALK.Issue

/-!
# CTDTWALK: main theorem

`statement` is the theorem of item `CTDTWALK`: the conjunction of the claims of
`QCertBench.CTDTWALK.Statement`. The proof modules:

* `Walk`: the walk of any isometry `T` with `T†T = 1`, `T†ST = g` (Chi10 (9)–(13)); Theorem 1 as its
  proof gives it (`theorem1_abstract`);
* `Poly`: the restricted walk is a polynomial `p_τ(g)` (`walkSim_eq`);
* `Scalar`: `|arcsin x − x| ≤ (π/2 − 1)|x|³`, the closed form of `p_τ(λ)` and the scalar bound;
* `Spectral`: Theorem 2 for any such isometry, through the continuous functional calculus
  (`theorem2_abstract`);
* `Construct`: Childs's `T` ((4)–(6), (5)), `‖H‖ ≤ ‖abs(H)‖` and the lazy `T_ε` ((24)–(25));
* `Theorems`: `construction`, `theorem1`, `theorem2`, `lazyWalk`, `eq26`;
* `Issue`: `printedEq8`, `printedEq17` (uses the instances of `Sanity`).
-/

namespace QCertBench.CTDTWALK

/-- **The theorem of item `CTDTWALK`.** -/
theorem statement : Statement :=
  ⟨construction, theorem1, theorem2, lazyWalk, eq26, printedEq8, printedEq17⟩

end QCertBench.CTDTWALK
