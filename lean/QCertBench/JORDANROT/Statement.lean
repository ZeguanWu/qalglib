import QCertBench.JORDAN.Statement

/-!
# JORDANROT: products of two reflections, block by block (statement)

Item `JORDANROT` (`items/JORDANROT/ITEM.md`), library block `jordanrot`. This file states; it proves
nothing. `QCertBench.JORDANROT.Main` states `statement : Statement E`, which step 3 proves.

## The block

"Combining Jordan's lemma with the two-reflection rotation: `R_P R_Q` acts as `±1` on the
one-dimensional blocks and as a rotation by `2θ_j` on each two-dimensional block, so its eigenvalues
are `±1` and `e^{±2iθ_j}`."

## Sources (reading choice R1 and issue JROT-1 in `ITEM.md`)

The block's first locator asserts the sentence without proof: A. Gilyén, Y. Su, G. H. Low, N. Wiebe,
arXiv:1806.01838v1 (`GSLW`), §3.2, p. 14, citing C. Jordan (1875), with "rotation" and no angle.
Lin Lin, arXiv:2201.08309v1 (`LL`), Remark 7.2, only names Jordan's lemma. Each clause has its own
proof in a source read for this item:
* the blocks: item `JORDAN` (GSLW Lemma 14 at `U = I`);
* `±1`: GSLW Lemma 14, Eqs. (25) and (27), at `U = I`, with step 2 of JOR-1 on `H_⊥`; M. Szegedy,
  arXiv:quant-ph/0401053v1 (`Sze04`), Definition 3, Lemma 8 and the table for `λ = 0` in §12;
* the rotation: `LL` §7.1, Eqs. (7.14), (7.16)–(7.18), p. 93 (for `O = U_A Z_Π`), and
  Nielsen–Chuang, 10th Anniversary Edition (`NC`), §6.1.3, Eqs. (6.10)–(6.13), p. 252; in this
  project, item `ROT2`;
* the eigenvalues: `Sze04` Theorem 1 with §12, Eqs. (36)–(41) and Lemmas 4–9.

## Model (each point is a reading choice in `ITEM.md`)

* `E`, the orthogonal projectors and the blocks are item `JORDAN`'s (`IsStarProjection`,
  `IsJordanDecomposition`, `IsAngleBlock`).
* `R_P = 2P − I` (`refl`), as in GSLW Eq. (25), LL `Z_Π = 2Π − 1`, Szegedy's `ref_A = 2C − I` and
  NC's `2|ψ⟩⟨ψ| − I`. The other sign `I − 2P` (ROT2's `reflSub`) gives the same product, because
  the two signs cancel (`Sanity.lean`) (R2).
* `R_P R_Q` is composition: `R_Q` acts first (`reflProd`) (R3).
* `±1`: on a one-dimensional block the product is multiplication by `1` or by `−1` (R4).
* "A rotation by `2θ`" is a specific matrix in a basis tied to `P` and `Q` (`IsRotationBlock`): an
  orthonormal basis `e₀, e₁` of the block, with `Q`'s line along `e₀`, `P`'s line along
  `cos θ e₀ + sin θ e₁`, and the matrix `[[cos 2θ, −sin 2θ], [sin 2θ, cos 2θ]]`. This is NC's picture
  with `|α⟩ = e₀`, `|β⟩ = e₁`, `|ψ⟩ = cos θ e₀ + sin θ e₁` and NC's angle `2θ` (R5, R6).
* "So its eigenvalues are": the set of eigenvalues of the product, with no multiplicities. A number
  is an eigenvalue exactly when some block contributes it (`IsBlockEigenvalue`) (R7).
* The block claims hold for every Jordan decomposition, and one exists (`JORDAN`) (R8).
-/

namespace QCertBench.JORDANROT

open scoped InnerProductSpace
open QCertBench.JORDAN

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The reflection `R_P = 2P − I` of an orthogonal projector `P`: GSLW's `2Π − I` (Eq. (25)), LL's
`Z_Π = 2Π − 1` (Eq. (7.16)), Szegedy's `ref_A = 2C − I` (Eq. (23)). -/
def refl (P : E →L[ℂ] E) : E →L[ℂ] E :=
  (2 : ℂ) • P - 1

/-- The product `R_P R_Q`; `R_Q` acts first. -/
def reflProd (P Q : E →L[ℂ] E) : E →L[ℂ] E :=
  refl P * refl Q

/-- **On `V`, `R_P R_Q` is the rotation by `2θ`, with `P` and `Q` at angle `θ`**: an orthonormal
basis `e₀, e₁` of `V` such that on `V`, `Q` projects onto `e₀` and `P` onto
`cos θ e₀ + sin θ e₁`, and the matrix of `R_P R_Q` is
`[[cos 2θ, −sin 2θ], [sin 2θ, cos 2θ]]` (LL Eq. (7.18) for the other order, NC Eq. (6.13) with NC's
angle `2θ`). -/
def IsRotationBlock (P Q : E →L[ℂ] E) (V : Submodule ℂ E) (θ : ℝ) : Prop :=
  ∃ e₀ e₁ : E, ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℂ = 0 ∧ Submodule.span ℂ {e₀, e₁} = V ∧
    (∀ x ∈ V, Q x = ⟪e₀, x⟫_ℂ • e₀ ∧
      P x = ⟪(Real.cos θ : ℂ) • e₀ + (Real.sin θ : ℂ) • e₁, x⟫_ℂ •
        ((Real.cos θ : ℂ) • e₀ + (Real.sin θ : ℂ) • e₁)) ∧
    reflProd P Q e₀ = (Real.cos (2 * θ) : ℂ) • e₀ + (Real.sin (2 * θ) : ℂ) • e₁ ∧
    reflProd P Q e₁ = (-(Real.sin (2 * θ) : ℂ)) • e₀ + (Real.cos (2 * θ) : ℂ) • e₁

/-- **The number `μ` is an eigenvalue contributed by the block `V`**: `V` is one-dimensional and
`R_P R_Q` is multiplication by `μ = ±1` on it, or `V` is two-dimensional with lines at an angle
`θ ∈ (0, π/2)` and `μ = e^{±2iθ}`. -/
def IsBlockEigenvalue (P Q : E →L[ℂ] E) (V : Submodule ℂ E) (μ : ℂ) : Prop :=
  (Module.finrank ℂ V = 1 ∧ (μ = 1 ∨ μ = -1) ∧ ∀ x ∈ V, reflProd P Q x = μ • x) ∨
    (Module.finrank ℂ V = 2 ∧ ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), IsAngleBlock P Q V θ ∧
      (μ = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) ∨
        μ = Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I))))

variable (E) [FiniteDimensional ℂ E]

/-- **Products of two reflections, block by block** (library block `jordanrot`): for orthogonal
projectors `P, Q` on a finite-dimensional complex inner product space, a Jordan decomposition
exists, and for every Jordan decomposition:
1. on each one-dimensional block, `R_P R_Q` is multiplication by `1` or by `−1`;
2. on each two-dimensional block at angle `θ ∈ (0, π/2)`, `R_P R_Q` is the rotation by `2θ`;
3. the eigenvalues of `R_P R_Q` are exactly those the blocks contribute: `±1` on the
   one-dimensional blocks and `e^{±2iθ}` on the two-dimensional ones. -/
def Statement : Prop :=
  ∀ P Q : E →L[ℂ] E, IsStarProjection P → IsStarProjection Q →
    (∃ (n : ℕ) (V : Fin n → Submodule ℂ E), IsJordanDecomposition P Q V) ∧
    ∀ (n : ℕ) (V : Fin n → Submodule ℂ E), IsJordanDecomposition P Q V →
      (∀ i, Module.finrank ℂ (V i) = 1 →
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ V i, reflProd P Q x = ε • x) ∧
      (∀ i, Module.finrank ℂ (V i) = 2 → ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
        IsAngleBlock P Q (V i) θ → IsRotationBlock P Q (V i) θ) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (reflProd P Q : E →ₗ[ℂ] E) μ ↔
        ∃ i, IsBlockEigenvalue P Q (V i) μ)

end

end QCertBench.JORDANROT
