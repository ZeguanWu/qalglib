import QCertBench.APPROXSIGN.Rect
import QCertBench.APPROXSIGN.Gslw
import QCertBench.APPROXERF.Main

/-!
# APPROXSIGN: main theorem

`statement : Statement`, from the modules:
* `Erf`: `erf` odd, nondecreasing, `|erf| ≤ 1`, and `erfc(y) ≤ e^{−y²}/(y√π)`;
* `Parity`: odd and even polynomials under scaling and `q ↦ q + q(−x)`;
* `Sign`: `LC17a` Lemma 10, (73) and Corollary 6;
* `Rect`: (74) and Corollary 7, corrected;
* `Gslw`: `GSLW` Lemmas 25 and 29.

`LC17a` Corollary 5 and the oddness of `p_{erf}` come from `QCertBench.APPROXERF.statement`.
-/

namespace QCertBench.APPROXSIGN

/-- **The target:** `LC17a` Lemma 10, Corollary 6 with the first inequality of (73), Corollary 7 corrected
with the first inequality of (74), and `GSLW` Lemmas 25 (derived from `LC17a`) and 29. -/
theorem statement : Statement where
  lemma10 := lemma10
  sgnShape := sgnShape APPROXERF.statement.erfShape
  eq73 := eq73
  corollary6 := corollary6 APPROXERF.statement.corollary5
  rectShape := rectShape APPROXERF.statement.erfShape
  eq74 := eq74
  corollary7 := corollary7 APPROXERF.statement.erfShape APPROXERF.statement.corollary5
  lemma25 := lemma25 APPROXERF.statement.erfShape APPROXERF.statement.corollary5
  lemma29 := lemma29 APPROXERF.statement.erfShape APPROXERF.statement.corollary5

end QCertBench.APPROXSIGN
