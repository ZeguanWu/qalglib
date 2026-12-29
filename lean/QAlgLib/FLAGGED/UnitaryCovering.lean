import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A lower bound on the covering numbers of the unitary group — flagged: proof not found yet

**Flag: proof not found yet** (owner decision of 2026-12-14 on issue USYN-19, option 2 of item
GKWPACK's R2; `items/FLAGGED_RESULTS.md`, `items/GKWPACK2/ITEM.md`).

* As published: H. Zhao, L. Lewis, I. Kannan, Y. Quek, H.-Y. Huang and M. C. Caro, *Learning
  quantum states and unitaries of bounded gate complexity*, arXiv:2310.19882v2, Appendix A.2,
  Lemma 9, "Covering number of the unitary group, [157, Proposition 7], [156, Lemma 1] and [152,
  Lemma C.1]" (read on the public HTML page of v2 on 2026-12-14, formulas from the page's LaTeX
  source): "Let `‖·‖′` be any unitarily invariant norm. there exist universal constants
  `c₁, c₂ > 0` such that for any `ε ∈ (0, 2]`, the covering number of the `d`-dimensional unitary
  group `U(d)` with respect to the norm `‖·‖′` satisfies:
  `(c₁/ε)^{d²} ≤ 𝒩(U(d), ‖·‖′, ‖I‖′ε) ≤ (c₂/ε)^{d²}`. (A.32) In particular, for the spectral norm
  `‖·‖`, we have the upper bound `𝒩(U(d), ‖·‖, ε) ≤ (6/ε)^{2d²}`. For the Frobenius norm `‖·‖_F`,
  we have `(c₁/ε)^{d²} ≤ 𝒩(U(d), ‖·‖_F, √d ε) ≤ (c₂/ε)^{d²}`." No proof follows the lemma.
  Their Definition 2: "`N ⊆ K` is an `ε`-covering net of `K` if for any `x ∈ K`, there exists a
  `y ∈ N` such that `d(x, y) ≤ ε`. The covering number `𝒩(K, d, ε)` of `K` is the smallest
  possible cardinality of an `ε`-covering net of `K`."
* The sources Lemma 9 cites: [157] S. J. Szarek, *Nets of Grassmann manifold and orthogonal
  group*, Proceedings of research workshop on Banach space theory (Iowa City, 1981), University of
  Iowa, 1982, p. 169 (not available online); [156] T. Barthel and J. Lu, arXiv:1802.04378, Lemma 1
  (the operator norm only, for `0 < ε ≤ 1/10`); [152] M. C. Caro et al., arXiv:2111.05292,
  Lemma C.1 (an upper bound only, for 2-qubit unitaries).
* Related: S. J. Szarek, *Metric entropy of homogeneous spaces*, arXiv:math/9701213, Theorem 7
  proves `(c/ε)^d ≤ N(G, ε) ≤ (C/ε)^d` for `G = SO(n)` or `U(n)` with the operator norm or the
  intrinsic metric, `ε ∈ (0, 2]`, `d` the real dimension. The last paragraph of its Section 5 says
  that the scheme can be adapted to other unitarily invariant norms, with `diam U(n) ≈ ‖I‖`, and
  that "these cases have been worked out in" the 1982 paper above.
* Why the flag: the bound in the Frobenius norm, the case needed here, is stated in Zhao et al.
  without proof. Of the three sources they cite, the two readable ones cover the operator norm
  (Barthel–Lu) or an upper bound only (Caro et al.); the third, the 1982 paper, is not available
  online. Szarek's 1997 paper attributes the other unitarily invariant norms to that paper (its
  reference [14]: "Nets of Grassmann manifold and orthogonal groups", University of Iowa Press,
  1982, pp. 169–185). Zhao et al. use the bound again in their Appendix A.2
  and in later appendices, for `U(2^n)` with the normalized Frobenius distance. By the owner's
  decision it is taken as true with the flag above, **never as an axiom**: this module only defines
  the proposition `UnitaryCoveringLowerBound` and proves nothing. Every theorem that uses it takes it
  as an explicit hypothesis `(hcov : UnitaryCoveringLowerBound)`.

## Reading (the choices are listed in `items/GKWPACK2/ITEM.md`, F1–F6)

* **The part stated** (F1): the lower bound of the sentence on the Frobenius norm,
  `(c₁/ε)^{d²} ≤ 𝒩(U(d), ‖·‖_F, √d ε)`. Left out: the upper bounds (`c₂`, and `(6/ε)^{2d²}` for the
  spectral norm) and the other unitarily invariant norms of (A.32); item GKWPACK2 uses none of them.
* **`U(d)`** (F2) is `Matrix.unitaryGroup (Fin d) ℂ`, the `d × d` complex unitary matrices, for
  every `d ≥ 1`.
* **The covering number** (F3): by Definition 2 a net lies inside `U(d)` and the balls are closed
  (`≤`). "`(c₁/ε)^{d²} ≤ 𝒩`", with `𝒩` the smallest cardinality of a net, is read as: every finite
  `(√d ε)`-covering net of `U(d)` in the Frobenius norm has at least `(c₁/ε)^{d²}` elements. An
  infinite net is never smaller than this bound, so the two readings say the same.
* **The Frobenius norm** (F4) `‖A‖_F = (∑_{i,j} |A_ij|²)^{1/2}` is Mathlib's
  (`open scoped Matrix.Norms.Frobenius`); the radius is `√d · ε`, as printed (`‖I‖_F = √d`).
* **The constant** (F5): `c₁ > 0` is chosen before `d` and `ε` ("universal constants").
* **The range** (F6): `0 < ε ≤ 2`, as printed.
-/

namespace QAlgLib.FLAGGED

open Matrix
open scoped Matrix.Norms.Frobenius

/-- **A lower bound on the covering numbers of the unitary group** (Zhao et al., arXiv:2310.19882v2,
Lemma 9, the sentence on the Frobenius norm, lower bound; cited there to Szarek 1982, Proposition 7,
Barthel–Lu Lemma 1 and Caro et al. Lemma C.1): there is a universal constant `c₁ > 0` such that for
every `d ≥ 1` and every `ε ∈ (0, 2]`, every finite set `S` of `d × d` unitaries such that every
`d × d` unitary is within Frobenius distance `√d · ε` of a member of `S` has at least
`(c₁/ε)^{d²}` elements; that is, `(c₁/ε)^{d²} ≤ 𝒩(U(d), ‖·‖_F, √d ε)`.

**Flag: proof not found yet** (owner decision 2026-12-14, `items/FLAGGED_RESULTS.md`). This is a
proposition, not an axiom: theorems that use it take it as an explicit hypothesis. -/
def UnitaryCoveringLowerBound : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
    ∀ S : Finset (Matrix (Fin d) (Fin d) ℂ), (∀ V ∈ S, V ∈ unitaryGroup (Fin d) ℂ) →
      (∀ U ∈ unitaryGroup (Fin d) ℂ, ∃ V ∈ S, ‖U - V‖ ≤ √(d : ℝ) * ε) →
        (c₁ / ε) ^ (d ^ 2) ≤ (S.card : ℝ)

end QAlgLib.FLAGGED
