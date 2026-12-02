import QCertBench.DLOG.Totals
import QCertBench.DLOG.Recover

/-!
# DLOG: main theorem

`statement` is the theorem of item `DLOG`: the conjunction of the claims of
`QCertBench.DLOG.Statement`. The proof modules:

* `State`: the amplitudes of (6.3) and (6.4) (`amp63`, `gxPow_eq_iff`, `eq64`);
* `Basic`: phases, `{z}_q`, `T = d + rqc'/(p−1)` (`tVal_eq`);
* `Eq67`: (6.5)–(6.9) (`eq67`);
* `Integral`: the sum of (6.15) against its integral `(p − 2)(√3 − 1)/π`, and the explicit
  "`p` large enough" (`p ≥ 400`);
* `Good`: (6.10)–(6.17) (`norm_sum_ge`, `goodProb`);
* `Count`: one `d` per `c`, at least `q/12` values of `c`, at least `q/12` good pairs;
* `Totals`: `1/480` and `1/(40q)` (`totals`);
* `Recover`: (6.18)–(6.19) (`recover`).
-/

namespace QCertBench.DLOG

theorem statement : Statement :=
  ⟨eq64, eq67, goodProb, count_thm, totals, recover⟩

end QCertBench.DLOG
