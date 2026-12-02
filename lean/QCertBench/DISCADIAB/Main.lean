import QCertBench.DISCADIAB.Thm3

/-!
# DISCADIAB: the item's main theorem

`statement : Statement ι` — CAS22 Theorem 15 (`theorem15`, `Thm15.lean`), Theorem 3 (`theorem3`,
`Thm3.lean`) and Proposition 4's (30) with unitarity of `U^A` (`proposition4`, `Thm15.lean`).

Proof map (CAS22 arXiv:2111.08152v1):
* `Spectral`, `RayReal`, `RayComplex`, `Arcs`, `RayMatrix`, `Contour`: the sector contours of
  App. B as pairs of rays; (19), (38), (B2) through the eigenprojections; the bounds (B6), (B8).
* `Window`: Lemma 6 ((42), (43), with the decomposition of (B9) that gives (B13)) and Lemma 12
  ((62), (63)) for a window of steps.
* `Series`, `Kato`, `KatoRot`: (55), (56), Lemma 7, Lemma 8, unitarity of `V`, `VP = P'V`.
* `Steps`: Lemmas 6, 8–10 and Proposition 4 under `Hyp15`; Lemma 9 with the local estimate
  `‖S‖ ≤ 1` (DISCADIAB-8).
* `Lemma14`: the summation by parts formula (77)–(79), App. C.
* `Wave`, `WaveSum`: Proposition 5, (86)–(91), the diagonal bound (D1)–(D6), (94).
* `OffDiag`, `OffDiag2`: (95)–(100), App. D2.
* `Thm15`: (87) and the sum of the four bounds, which is (80).
* `Scalar3`, `Thm3Pre`, `Thm3G`, `Thm3`: §III.F and App. D3, (101)–(108).
-/

namespace QCertBench.DISCADIAB

/-- **Item DISCADIAB**: CAS22 Theorems 15 and 3 and Proposition 4 (30). -/
theorem statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Statement ι :=
  ⟨theorem15, theorem3, proposition4⟩

end QCertBench.DISCADIAB
