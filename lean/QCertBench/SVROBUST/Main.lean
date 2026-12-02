import QCertBench.SVROBUST.Lemma22

/-!
# SVROBUST: the main theorem

`statement : Statement` proves the frozen statement of item `SVROBUST`, GSLW Lemma 22. Public lemmas for
later items (for example `qevt`, GSLW Theorem 56):
* `lemma22_of_condP`: the same bound for `deg P ≤ n` (`QSPCHAR.CondP n P`);
* `lemma22_of_achieves`: for `Φ`, `P` related by (14);
* `half`: one half of the proof, `‖P^{(SV)}(T₀) − P^{(SV)}(c²T₀ + s²T₁)‖ ≤ 2n√ε`;
* the tools: `dil` (a unitary with two contractions as blocks), `rot` (GSLW's `W`), `lift`, `isSVD_lift`,
  `isSVD_smul`, `isSVD_compress`, `norm_Uphi_sub_le`.
-/

namespace QCertBench.SVROBUST

universe u

/-- **Item `SVROBUST`**: GSLW Lemma 22, `‖P^{(SV)}(A) − P^{(SV)}(Ã)‖ ≤ 4n√‖A − Ã‖`, on every
finite-dimensional complex inner product space. -/
theorem statement : Statement.{u} :=
  fun _ _ _ _ => lemma22

end QCertBench.SVROBUST
