import QCertBench.SK.Depth
import QCertBench.SK.Net
import QCertBench.SK.GC

/-!
# SK: main theorem

`statement : Statement` is the theorem of item `SK` (DN05 = Dawson–Nielsen,
arXiv:quant-ph/0505030v2): Lemma 1 (`lemma1`), Lemma 2 (`lemma2`), Lemma 3 (`lemma3`), the balanced
commutators of §5.2 (`gcApproxDecompose`), the basic approximation (`basicApproximation`), the
recursion (`recursion`), Eq. (4) (`eq4`), the algorithm's guarantee at depth (7)
(`theorem1Algorithm`), and Theorem 1 (`theorem1`).

`theorem1` runs the algorithm with the routine of `gcApproxDecompose`, `ϵ₀ = 1/(2c²_approx)` (so
`ϵ₀ c²_approx = 1/2 < 1`, DN05: "we must have `ϵ₀ < 1/c²_approx`") and the table length `l₀` of
`basicApproximation`.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **DN05 Theorem 1**, with `c = ln 5 / ln(3/2)`. -/
theorem theorem1 : Theorem1 := by
  intro d 𝒢 h𝒢
  obtain ⟨c', c'', gc, hgc⟩ := gcApproxDecompose d
  obtain ⟨hc', hc''⟩ := hgc.pos
  have hc := cApprox_ge hc' hc''
  have hc0 : 0 < cApprox c' c'' := by linarith
  have h0 : 0 < 1 / (2 * cApprox c' c'' ^ 2) := by positivity
  have h1 : 1 / (2 * cApprox c' c'' ^ 2) * cApprox c' c'' ^ 2 < 1 := by
    have hp : 0 < cApprox c' c'' ^ 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  obtain ⟨l₀, hnet⟩ := basicApproximation d 𝒢 h𝒢 _ h0
  obtain ⟨C, hC⟩ := theorem1Algorithm d 𝒢 h𝒢 c' c'' gc hgc _ l₀ h0 h1 hnet
  refine ⟨C, fun ε hε hε2 U hU => ?_⟩
  obtain ⟨hs, hd, hl⟩ := hC ε hε U hU
  exact ⟨_, hs, hl hε2, hd⟩

/-- **The statement of item `SK`.** -/
theorem statement : Statement :=
  ⟨lemma1, lemma2, lemma3, gcApproxDecompose, basicApproximation, recursion, eq4,
    theorem1Algorithm, theorem1⟩

end

end QCertBench.SK
