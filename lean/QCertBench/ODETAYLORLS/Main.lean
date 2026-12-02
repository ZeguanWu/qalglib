import QCertBench.ODETAYLORLS.Theorem7

/-!
# ODETAYLORLS: the statement

`statement2 : Statement2`. The claims are proved in these modules: `Nonsingular` (module `System`),
Lemmas 10–12 (`Taylor`), Lemma 2 (`Lemma2`), Lemma 3 (`Lemma3`), Lemma 4 and Theorem 5 (`Lemma4`),
Theorem 6 (`Theorem6`), and Theorem 7 with `p + 1` final-time blocks plus the remark after it
(`Theorem7`).

The frozen `Statement` differs from `Statement2` only in Theorem 7's first clause. That clause is the
printed `1/√(p + 77mg²)`, which BCOW17's proof does not give (`Statement2.lean`, `ITEM.md`).
`statement_of_theorem7` records that this clause is the only part of `Statement` not proved here.

Helpers for later items:
* `cMat_inv_eq`, `norm_cScalar_inv_le`, `norm_blockDiagonal_le`, `norm_vt_le` (`Lemma3`): the
  eigenbasis form of `C(A)⁻¹`;
* `norm_eig_le` (`Lemma4`);
* `psi`, `exp_eq`, `phiInt_eq`, `odeSol_ofLp`, `sol_blk`, `errC_succ` (`Theorem6`);
* `norm_odeSol_le`, `gRatio_spec` and the rows of the solution, `sol_taylor`, `sol_step`, `sol_idle`
  (`Theorem7`).
-/

namespace QCertBench.ODETAYLORLS

/-- **The statement of item `ODETAYLORLS`** (second reading, `Statement2.lean`). -/
theorem statement2 : Statement2 :=
  ⟨nonsingular, lemma10, lemma11, lemma12, lemma2, lemma3, lemma4, theorem5, theorem6, theorem7'⟩

/-- The frozen `Statement` follows from its printed Theorem 7, which is the one claim not proved here. -/
theorem statement_of_theorem7 (h7 : Theorem7) : Statement :=
  ⟨nonsingular, lemma10, lemma11, lemma12, lemma2, lemma3, lemma4, theorem5, theorem6, h7⟩

end QCertBench.ODETAYLORLS
