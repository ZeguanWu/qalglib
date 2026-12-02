import QCertBench.PDESPECTRAL.Transforms
import QCertBench.PDESPECTRAL.Fourier
import QCertBench.PDESPECTRAL.Entries
import QCertBench.PDESPECTRAL.Lemma7
import QCertBench.PDESPECTRAL.Lemma8
import QCertBench.PDESPECTRAL.Printed

/-!
# PDESPECTRAL: main theorem

`statement` is the theorem of item `PDESPECTRAL`: the conjunction of the claims of
`QCertBench.PDESPECTRAL.Statement`. They are proved in:
- `QCertBench.PDESPECTRAL.Transforms`: `Eq415`, `QSFTUnitary`, `Eq419`, `Eq425`, `Eq426`;
- `QCertBench.PDESPECTRAL.Fourier`: `Eq447`, `Eq459`;
- `QCertBench.PDESPECTRAL.Entries`: `Eq460`;
- `QCertBench.PDESPECTRAL.Lemma7`: `Lemma7`;
- `QCertBench.PDESPECTRAL.Lemma8`: `Lemma8`.

The evidence against two printed claims is in `QCertBench.PDESPECTRAL.Printed`:
`printed_lemma9_false` and `printed_lemma8_max_false`. It is not part of the statement.
-/

namespace QCertBench.PDESPECTRAL

theorem statement : Statement :=
  ⟨eq415, qsftUnitary, eq419, eq425, eq426, eq447, eq459, eq460, lemma7, lemma8⟩

end QCertBench.PDESPECTRAL
