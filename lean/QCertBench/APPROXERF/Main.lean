import QCertBench.APPROXERF.Erf

/-!
# APPROXERF: main theorem

`statement : Statement`, from the modules:
* `Bessel`: `I_j(β)` converges, its bounds and signs, `BesselIJ`;
* `Regroup`: the Taylor series of `e^{βy}` over sign patterns, regrouped into Bessel coefficients;
* `Expansion`: (61), (62)–(63), (68), Lemmas 13 and 14;
* `Gauss`: (69) and Corollary 3;
* `Erf`: (71), (72), Corollaries 4 and 5.
-/

namespace QCertBench.APPROXERF

/-- **The target:** `LC17a` Appendix A, Eqs. (61)–(63), Lemma 13 (with `e^{−β(x+1)}`), the inequality of
(68), Lemma 14, and Corollaries 3–5 with (69), (71) and (72). -/
theorem statement : Statement where
  besselIJ := besselIJ
  besselINonneg := besselINonneg_proof
  eq61 := eq61
  expDegree := expDegree
  eq63 := eq63
  lemma13 := lemma13
  eq68 := eq68
  lemma14 := lemma14
  lemma14BigO := lemma14BigO
  eq69 := eq69
  gaussShape := gaussShape
  gaussError := gaussError
  corollary3 := corollary3
  erfShape := erfShape
  eq71 := eq71
  corollary4 := corollary4
  eq72 := eq72
  corollary5 := corollary5

end QCertBench.APPROXERF
