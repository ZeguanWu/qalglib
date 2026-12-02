import QCertBench.JACOBIANGER.Lemma57

/-!
# JACOBIANGER: main theorem

`statement` is the theorem of item `JACOBIANGER`. Its parts are proved in
* `QCertBench.JACOBIANGER.Bessel` (`besselReal`; the series and the generating function);
* `QCertBench.JACOBIANGER.Expansion` (`jacobiAnger`, `lc16`);
* `QCertBench.JACOBIANGER.Bound` (`eq55`);
* `QCertBench.JACOBIANGER.Tail` (`eq56`, `lc17`);
* `QCertBench.JACOBIANGER.RFun` (`def52`, `lemma59`);
* `QCertBench.JACOBIANGER.Lemma57` (`lemma57`, `blockTruncation`).
-/

namespace QCertBench.JACOBIANGER

theorem statement : Statement :=
  ⟨besselReal, jacobiAnger, lc16, eq55, eq56, lc17, def52, lemma57, lemma59, blockTruncation⟩

end QCertBench.JACOBIANGER
