import QAlgLib.JACOBIANGER.Lemma57

/-!
# JACOBIANGER: main theorem

`statement` is the theorem of item `JACOBIANGER`. Its parts are proved in
* `QAlgLib.JACOBIANGER.Bessel` (`besselReal`; the series and the generating function);
* `QAlgLib.JACOBIANGER.Expansion` (`jacobiAnger`, `lc16`);
* `QAlgLib.JACOBIANGER.Bound` (`eq55`);
* `QAlgLib.JACOBIANGER.Tail` (`eq56`, `lc17`);
* `QAlgLib.JACOBIANGER.RFun` (`def52`, `lemma59`);
* `QAlgLib.JACOBIANGER.Lemma57` (`lemma57`, `blockTruncation`).
-/

namespace QAlgLib.JACOBIANGER

theorem statement : Statement :=
  ⟨besselReal, jacobiAnger, lc16, eq55, eq56, lc17, def52, lemma57, lemma59, blockTruncation⟩

end QAlgLib.JACOBIANGER
