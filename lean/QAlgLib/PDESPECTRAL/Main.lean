import QAlgLib.PDESPECTRAL.Transforms
import QAlgLib.PDESPECTRAL.Fourier
import QAlgLib.PDESPECTRAL.Entries
import QAlgLib.PDESPECTRAL.Lemma7
import QAlgLib.PDESPECTRAL.Lemma8
import QAlgLib.PDESPECTRAL.Printed

/-!
# PDESPECTRAL: main theorem

`statement` is the theorem of item `PDESPECTRAL`: the conjunction of the claims of
`QAlgLib.PDESPECTRAL.Statement`. They are proved in:
- `QAlgLib.PDESPECTRAL.Transforms`: `Eq415`, `QSFTUnitary`, `Eq419`, `Eq425`, `Eq426`;
- `QAlgLib.PDESPECTRAL.Fourier`: `Eq447`, `Eq459`;
- `QAlgLib.PDESPECTRAL.Entries`: `Eq460`;
- `QAlgLib.PDESPECTRAL.Lemma7`: `Lemma7`;
- `QAlgLib.PDESPECTRAL.Lemma8`: `Lemma8`.

The evidence against two printed claims is in `QAlgLib.PDESPECTRAL.Printed`:
`printed_lemma9_false` and `printed_lemma8_max_false`. It is not part of the statement.
-/

namespace QAlgLib.PDESPECTRAL

theorem statement : Statement :=
  ⟨eq415, qsftUnitary, eq419, eq425, eq426, eq447, eq459, eq460, lemma7, lemma8⟩

end QAlgLib.PDESPECTRAL
