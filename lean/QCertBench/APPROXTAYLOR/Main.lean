import QCertBench.APPROXTAYLOR.Thm68

/-!
# APPROXTAYLOR: main theorem

`statement : Statement`, from the modules:
* `Series`: power series with a weight bound (the sum, the tail, the rescaling `x ↦ s x`);
* `ExpPoly`: bounded polynomials for `e^{itx}` from `GSLW` Lemmas 57 and 59 (`JACOBIANGER`);
* `Window`: the window of Lemma 29 centred at `x₀`, and Lemmas 25 and 29 (`APPROXSIGN`);
* `Core66`: Corollary 66's construction inside `[−1, 1]`, with Lemma 65 (`FOURIERLOW`);
* `Cor66`: Corollary 66 (the case `ε ≥ B`, and the rescaling `x ↦ x/5`);
* `Comb`: the induction of Theorem 68's proof, with the corrected switching points;
* `Thm68`: Theorem 68 (inside `[−1, 1]`, the final rescaling, the case `ε ≥ B`, and `x ↦ x/5`).
-/

namespace QCertBench.APPROXTAYLOR

/-- **The target:** `GSLW` (arXiv:1806.01838v1) Corollary 66 and Theorem 68. -/
theorem statement : Statement := ⟨corollary66, theorem68⟩

end QCertBench.APPROXTAYLOR
