import QCertBench.SCHROD.Counterexample

/-!
# SCHROD: main theorem

`statement` is the theorem of item `SCHROD`: the conjunction of the claims of
`QCertBench.SCHROD.Statement`. The proofs are in
* `Basic.lean`: matrices on vectors, `e^A v = e^μ v` on eigenvectors, expansions in an eigenbasis;
* `Warped.lean`: Eqs. (3), (4), (11)–(13);
* `Even.lean`: Eq. (14), independence of the eigenbasis, the recovery range (SCHR-3);
* `Fourier.lean`: Eqs. (5), (15);
* `Discrete.lean`: Eq. (6) and Appendix B's first paragraph;
* `Projection.lean`: Eq. (16) with the measurement;
* `Counterexample.lean`: the counterexample of SCHR-3.
-/

namespace QCertBench.SCHROD

theorem statement : Statement :=
  ⟨fun ι _ _ => ⟨warped_holds ι, recover_holds ι, evenExtension_holds ι, basisFree_holds ι,
    coincide_holds ι, recoveryRange_holds ι, psdRecovery_holds ι, fourier_holds ι,
    discrete_holds ι, projection_holds ι⟩, counterexample_holds⟩

end QCertBench.SCHROD
