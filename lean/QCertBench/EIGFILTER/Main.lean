import QCertBench.EIGFILTER.Lemma12
import QCertBench.EIGFILTER.Theorem3

/-!
# EIGFILTER: the main theorem

`statement : Statement` proves the frozen statement of item `EIGFILTER`: LT20 (arXiv:1910.14596v4) Lemma 2,
Lemmas 12 and 13, the filter bound of §3 and Theorem 3. Public results for later items (`ltqlsp`, `casqlsp`):
* the polynomial: `shape`, `lemma2i`, `lemma2ii`, `lemma2iii`, `lemma12`, `lemma13`, `Rpoly_eval_zero`,
  `abs_Rpoly_eval`, `abs_Qpoly_le_one`, `natDegree_Qpoly`; Chebyshev facts `T_eval_of_one_le`, `one_le_T`,
  `T_mono`, `abs_T_le`;
* the filter bound `filterBound`, with `aeval_hermFun` (`p(g(H)) = (p ∘ g)(H)`), `shifted_eq`,
  `abs_le_norm_of_mem`;
* Theorem 3 `theorem3`, with the circuit: `filterCirc`, `block_filterCirc`, `queries_filterCirc` (`n` queries
  for `n` phases), `size_filterCirc` (`7n + 2`), `filterCirc_mem_unitaryGroup`; Figure A1: `figA1`, `encV`,
  `encV_isBlockEncoding`, `eval_figA1inv`; circuits inside circuits: `subst`, `eval_subst`, `count_subst`,
  `size_subst`; `aeval_neg_of_even`.
-/

namespace QCertBench.EIGFILTER

/-- **Item `EIGFILTER`**: LT20 Lemma 2 (i)–(iii) with the shape of `R_ℓ`, Lemmas 12 and 13, the filter bound
of §3, and Theorem 3. -/
theorem statement : Statement :=
  ⟨shape, lemma2i, lemma2ii, lemma2iii, lemma12, lemma13, filterBound, theorem3⟩

end QCertBench.EIGFILTER
