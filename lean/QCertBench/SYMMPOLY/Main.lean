import QCertBench.SYMMPOLY.Expand
import QCertBench.SYMMPOLY.Binom

/-!
# SYMMPOLY: Lemma 3.2 and the main theorem

`Lemma32` as printed in `BBCMW01` p. 3: with `p^{sym} = ∑_{j ≤ d} a_jV_j` (`symExpansion`),
`q = ∑_{j ≤ d} a_j · chooseP j` has degree at most `d ≤ deg p` (`choosePoly`, `symDegree`), and
`p^{sym}(X) = ∑ a_j (|X| choose j) = q(|X|)` (`esymmValue`, `choosePoly`).

`statement` is the theorem of item `SYMMPOLY`: the conjunction of the claims of
`QCertBench.SYMMPOLY.Statement`, proved in `QCertBench.SYMMPOLY.Sym` (`SymValue`, `SymDegree`,
`SymSymmetric`), `QCertBench.SYMMPOLY.Expand` (`SymExpansion`), `QCertBench.SYMMPOLY.Binom`
(`EsymmValue`, `ChoosePoly`) and here (`Lemma32`).
-/

namespace QCertBench.SYMMPOLY

open MvPolynomial QCertBench.QUERYPOLY Finset

noncomputable section

/-- **`BBCMW01` Lemma 3.2 (Minsky, Papert).** -/
theorem lemma32 : Lemma32 := by
  intro N p hp
  obtain ⟨a, ha⟩ := symExpansion N p hp
  refine ⟨∑ j ∈ range ((sym p).totalDegree + 1), Polynomial.C (a j) * chooseP j, ?_, fun x => ?_⟩
  · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_).trans (symDegree N p)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [(choosePoly j).1]
    exact Nat.lt_succ_iff.mp (mem_range.mp hj)
  · conv_lhs => rw [ha]
    rw [map_sum, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_C, esymmValue, Polynomial.eval_mul, Polynomial.eval_C, (choosePoly j).2]

end

/-- **The theorem of item `SYMMPOLY`.** -/
theorem statement : Statement :=
  ⟨symValue, symDegree, symSymmetric, symExpansion, esymmValue, choosePoly, lemma32⟩

end QCertBench.SYMMPOLY
