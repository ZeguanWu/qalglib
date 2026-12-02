import QCertBench.JORDANROT.Statement

/-!
# EFFGAP: the effective spectral gap lemma (statement)

Item `EFFGAP` (`items/EFFGAP/ITEM.md`), library block `effgap`. This file states; it proves nothing.
`QCertBench.EFFGAP.Main` states `statement : Statement E`, which step 3 proves.

## The block

"Let `Π_A`, `Π_B` be orthogonal projectors, `R_A = 2Π_A − I`, `R_B = 2Π_B − I`, and let `P_Θ` project
onto the span of eigenvectors of `R_B R_A` with eigenvalues `e^{iθ}`, `|θ| ≤ Θ`. Then for every `w` in
the kernel of `Π_A`, `‖P_Θ Π_B w‖ ≤ (Θ/2)‖w‖`."

## Sources (reading choice R1 and issue EFFGAP-1 in `ITEM.md`)

The library's locators quote the lemma: A. Belovs, arXiv:1302.3143v1 (`Bel13`), Lemma 2, pp. 2–3, and
A. Montanaro, arXiv:1509.02374v2 (`Mon18`), Lemma 3, p. 6. Both cite T. Lee, R. Mittal,
B. W. Reichardt, R. Špalek, M. Szegedy, *Quantum query complexity of state conversion*,
arXiv:1011.3020v2 (`LMRSS11`), which states and proves it as **Lemma 4.2**, pp. 5–6. Dictionary:
`Π_B = Π`, `Π_A = Λ`, so `R_B R_A = R = (2Π − 1)(2Λ − 1)`.

## Model (each point is a reading choice in `ITEM.md`)

* `E`, the orthogonal projectors (`IsStarProjection`) and `reflProd` are items `JORDAN`'s and
  `JORDANROT`'s. `E` is any finite-dimensional complex inner product space (R2). In the Lean text
  `A` is `Π_A` and `B` is `Π_B`, because `Π` is a reserved token.
* `R_B R_A` is `reflProd B A`: `R_A` acts first, as in all three sources (R3).
* `Θ ≥ 0`, as `LMRSS11` and `Bel13` print; there is no upper bound (R4). For `Θ < 0` the bound is
  false for every `w ≠ 0` (`Sanity.lean`).
* `P_Θ` is the orthogonal projection onto the span of *all* eigenvectors with eigenvalue `e^{iθ}`,
  `|θ| ≤ Θ`, for real `θ` (`smallPhaseSpace`, `smallPhaseProj`), as in `Bel13`. Repeated eigenvalues,
  and the eigenvalues `±1`, need no special case (R5).
* `LMRSS11`'s own form is a sum over a complete orthonormal set of eigenvectors with phases in
  `(−π, π]` (`lmrProj`, `IsPhaseEigenbasis`), for every such set (R6).
* `Mon18`'s form has eigenvalues `e^{2iθ}`, `|θ| ≤ χ`, and the bound `χ‖ψ‖` (`mon18Space`,
  `mon18Proj`), with `χ ≥ 0` made explicit, because `Mon18` prints no range (R7).

Mathlib's inner product `⟪v, x⟫_ℂ` is conjugate-linear in `v`, so `⟪v, x⟫_ℂ • v` is `|v⟩⟨v|x⟩`.
-/

namespace QCertBench.EFFGAP

open scoped InnerProductSpace
open QCertBench.JORDANROT

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The span of the eigenvectors of `U` with eigenvalues `e^{iθ}`, `|θ| ≤ Θ` (`Bel13` Lemma 2). The
set also holds `0`, which does not change the span. -/
def smallPhaseSpace (U : E →L[ℂ] E) (Θ : ℝ) : Submodule ℂ E :=
  Submodule.span ℂ {v | ∃ θ : ℝ, |θ| ≤ Θ ∧ U v = Complex.exp ((θ : ℂ) * Complex.I) • v}

/-- The span of the eigenvectors of `U` with eigenvalues `e^{2iθ}`, `|θ| ≤ χ` (`Mon18` Lemma 3). -/
def mon18Space (U : E →L[ℂ] E) (χ : ℝ) : Submodule ℂ E :=
  Submodule.span ℂ {v | ∃ θ : ℝ, |θ| ≤ χ ∧ U v = Complex.exp (2 * (θ : ℂ) * Complex.I) • v}

/-- **`b` is a complete orthonormal set of eigenvectors of `U`, with eigenvalues `e^{iθ(β)}`,
`θ(β) ∈ (−π, π]`** (`LMRSS11` Lemma 4.2). -/
def IsPhaseEigenbasis {n : ℕ} (U : E →L[ℂ] E) (b : OrthonormalBasis (Fin n) ℂ E)
    (θ : Fin n → ℝ) : Prop :=
  ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi ∧
    U (b i) = Complex.exp ((θ i : ℂ) * Complex.I) • b i

/-- `LMRSS11`'s `P_Θ = ∑_{β : |θ(β)| ≤ Θ} |β⟩⟨β|`, applied to `x`. -/
def lmrProj {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) (θ : Fin n → ℝ) (Θ : ℝ) (x : E) : E :=
  ∑ i ∈ Finset.univ.filter (fun i => |θ i| ≤ Θ), ⟪b i, x⟫_ℂ • b i

variable [FiniteDimensional ℂ E]

/-- `P_Θ`, the orthogonal projection onto `smallPhaseSpace U Θ`. -/
def smallPhaseProj (U : E →L[ℂ] E) (Θ : ℝ) : E →L[ℂ] E :=
  (smallPhaseSpace U Θ).starProjection

/-- `Mon18`'s `P_χ`, the orthogonal projection onto `mon18Space U χ`. -/
def mon18Proj (U : E →L[ℂ] E) (χ : ℝ) : E →L[ℂ] E :=
  (mon18Space U χ).starProjection

variable (E)

/-- **The effective spectral gap lemma** (library block `effgap`; `LMRSS11` Lemma 4.2): for orthogonal
projectors `Π_A`, `Π_B` on a finite-dimensional complex inner product space, every `Θ ≥ 0` and every
`w` with `Π_A w = 0`:
1. `‖P_Θ Π_B w‖ ≤ (Θ/2)‖w‖`, for `P_Θ` the projection onto the span of the eigenvectors of `R_B R_A`
   with eigenvalues `e^{iθ}`, `|θ| ≤ Θ` (the block; `Bel13` Lemma 2);
2. the same bound for `∑_{β : |θ(β)| ≤ Θ} |β⟩⟨β|`, for every complete orthonormal set of eigenvectors
   of `R_B R_A` with eigenvalues `e^{iθ(β)}`, `θ(β) ∈ (−π, π]` (`LMRSS11` Lemma 4.2);
3. `‖P_χ Π_B w‖ ≤ χ‖w‖` at `χ = Θ`, for `P_χ` the projection onto the span of the eigenvectors with
   eigenvalues `e^{2iθ}`, `|θ| ≤ χ` (`Mon18` Lemma 3). -/
def Statement : Prop :=
  ∀ A B : E →L[ℂ] E, IsStarProjection A → IsStarProjection B →
    ∀ Θ : ℝ, 0 ≤ Θ → ∀ w : E, A w = 0 →
      ‖smallPhaseProj (reflProd B A) Θ (B w)‖ ≤ Θ / 2 * ‖w‖ ∧
      (∀ (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ E) (θ : Fin n → ℝ),
        IsPhaseEigenbasis (reflProd B A) b θ → ‖lmrProj b θ Θ (B w)‖ ≤ Θ / 2 * ‖w‖) ∧
      ‖mon18Proj (reflProd B A) Θ (B w)‖ ≤ Θ * ‖w‖

end

end QCertBench.EFFGAP
