import QCertBench.LATTICEUNIV.Transfer

/-!
# LATTICEUNIV: the main theorem

`statement` proves the frozen `Statement` (`Statement.lean`) with no hypothesis: the three conversions of Fig. 2 and
their composites (`HexTri.lean`, `TriKag.lean`, `KagSq.lean`, `Compose.lean`), the density of the output sites
(`Compose.lean`), and the implications of VMDB06 Theorem 2 and VDMB07 Theorem 11 from the (efficient) universality of
the square lattice, which is their hypothesis and is not asserted (`Transfer.lean`).
-/

namespace QCertBench.LATTICEUNIV

/-- **The statement of item `LATTICEUNIV`**, proved with no hypothesis. -/
theorem statement : Statement :=
  ⟨hexToTri, triToKagome, kagomeToSquare, hexToSquare, triToSquare, density, theorem2FromSquare, theorem11FromSquare⟩

end QCertBench.LATTICEUNIV
