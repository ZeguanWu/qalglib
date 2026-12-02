import Mathlib

/-!
# ROT2: two reflections make a rotation (statement)

Item `ROT2` (`items/ROT2/ITEM.md`), library block `rot2`, with block `refl` for the two
reflections. This file states; it proves nothing. `QCertBench.ROT2.Main` states
`statement : Statement 𝕜 E`, which step 3 proves.

## Source

G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
Contemp. Math. 305 (2002), arXiv:quant-ph/0005055v1 (library source `BHMT`, registry key
`arxiv:quant-ph/0005055`), §2, pp. 5–7:
* Eq. (1): `Q = Q(𝒜, χ) = −𝒜 S₀ 𝒜⁻¹ S_χ`;
* **Lemma 1**: `Q|Ψ₁⟩ = (1 − 2a)|Ψ₁⟩ − 2a|Ψ₀⟩` and `Q|Ψ₀⟩ = 2(1 − a)|Ψ₁⟩ + (1 − 2a)|Ψ₀⟩`,
  where `a = ⟨Ψ₁|Ψ₁⟩`;
* Eq. (5): `θ_a` is defined so that `sin²(θ_a) = a` and `0 ≤ θ_a ≤ π/2`;
* Eq. (8), for `0 < a < 1`:
  `Q^j|Ψ⟩ = (1/√a) sin((2j+1)θ_a)|Ψ₁⟩ + (1/√(1−a)) cos((2j+1)θ_a)|Ψ₀⟩`.

The library block `rot2` states the same in normalized form (as in de Wolf, arXiv:1907.09415v6,
§7.3): `|ψ⟩ = sin θ|g⟩ + cos θ|b⟩` with `|g⟩ ⊥ |b⟩`; on `span{|g⟩, |b⟩}` the product `−R_ψ R_g`
is a rotation by `2θ`, so `(−R_ψ R_g)^k|ψ⟩ = sin((2k+1)θ)|g⟩ + cos((2k+1)θ)|b⟩`.

Formulas checked against the rendered PDF pages on 2026-10-28.

## Model (each point is a reading choice listed in `ITEM.md`)

* `E` is any inner product space over `𝕜` (`RCLike`; the quantum case is `𝕜 = ℂ`).
* `K` is the good subspace. BHMT's is spanned by the basis states `|x⟩` with `χ(x) = 1`; here it
  is any subspace with an orthogonal projection (every subspace has one in finite dimension).
  The bad subspace is `Kᗮ`.
* `reflSub K = I − 2P_K` is BHMT's `S_χ`.
* `reflState ψ = I − 2|ψ⟩⟨ψ|` is BHMT's `U_Ψ`. For `ψ = 𝒜|0⟩` it equals `𝒜 S₀ 𝒜⁻¹` (block
  `refl`: conjugation moves the reflection); that identity is left to the item that uses it (AA).
* `iter K ψ = −R_ψ R_K` is BHMT's `Q` (Eq. (1)). The product is composition: `R_K` acts first.
* `good K ψ = P_K ψ` is `|Ψ₁⟩`, `bad K ψ = P_{Kᗮ} ψ` is `|Ψ₀⟩`, and
  `succProb K ψ = ‖P_K ψ‖²` is `a = ⟨Ψ₁|Ψ₁⟩`.
* `‖ψ‖ = 1` is an explicit hypothesis (BHMT's `|Ψ⟩ = 𝒜|0⟩` is a unit vector).
* Mathlib's `Submodule.reflection L` is `2P_L − I`, the other sign convention, so it is not used
  in the statement. `Sanity.lean` checks `reflSub K = Kᗮ.reflection`.
-/

namespace QCertBench.ROT2

open scoped InnerProductSpace

noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- `R_K = I − 2P_K`: negates the subspace `K` and fixes `Kᗮ` (block `refl`). With `K` the good
subspace this is BHMT's `S_χ`, which changes the sign of the amplitudes of the good states. -/
def reflSub (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] : E →L[𝕜] E :=
  1 - (2 : 𝕜) • K.starProjection

/-- `R_ψ = I − 2|ψ⟩⟨ψ|`, that is `x ↦ x − 2⟨ψ|x⟩ψ` (block `refl`); BHMT's `U_Ψ`. -/
def reflState (ψ : E) : E →L[𝕜] E :=
  1 - (2 : 𝕜) • (innerSL 𝕜 ψ).smulRight ψ

/-- The iterate `Q = −R_ψ R_K` (BHMT Eq. (1), with `𝒜S₀𝒜⁻¹ = R_ψ` and `S_χ = R_K`).
`Q ^ j` below is the `j`-fold composition. -/
def iter (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) : E →L[𝕜] E :=
  -(reflState ψ * reflSub K)

/-- `|Ψ₁⟩`: the projection of `ψ` onto the good subspace `K`. -/
def good (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) : E :=
  K.starProjection ψ

/-- `|Ψ₀⟩`: the projection of `ψ` onto the bad subspace `Kᗮ`. -/
def bad (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) : E :=
  Kᗮ.starProjection ψ

/-- `a = ⟨Ψ₁|Ψ₁⟩ = ‖Ψ₁‖²`, the probability that measuring `ψ` gives a good state. -/
def succProb (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) : ℝ :=
  ‖good K ψ‖ ^ 2

variable (𝕜 E)

/-- **BHMT Lemma 1**: the action of `Q` on `|Ψ₁⟩` and `|Ψ₀⟩`. -/
def Lemma1 : Prop :=
  ∀ (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    iter K ψ (good K ψ) =
        ((1 - 2 * succProb K ψ : ℝ) : 𝕜) • good K ψ
          - ((2 * succProb K ψ : ℝ) : 𝕜) • bad K ψ ∧
      iter K ψ (bad K ψ) =
        ((2 * (1 - succProb K ψ) : ℝ) : 𝕜) • good K ψ
          + ((1 - 2 * succProb K ψ : ℝ) : 𝕜) • bad K ψ

/-- **BHMT Eq. (8)**, for `0 < a < 1`, with `θ_a` as defined in Eq. (5). -/
def Eq8 : Prop :=
  ∀ (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    0 < succProb K ψ → succProb K ψ < 1 →
    ∀ θ : ℝ, Real.sin θ ^ 2 = succProb K ψ → 0 ≤ θ → θ ≤ Real.pi / 2 →
    ∀ j : ℕ, (iter K ψ ^ j) ψ =
      ((Real.sin ((2 * j + 1) * θ) / Real.sqrt (succProb K ψ) : ℝ) : 𝕜) • good K ψ
        + ((Real.cos ((2 * j + 1) * θ) / Real.sqrt (1 - succProb K ψ) : ℝ) : 𝕜) • bad K ψ

/-- **Library block `rot2`**: for a unit good vector `g ∈ K`, a unit bad vector `b ∈ Kᗮ` and
`ψ = sin θ g + cos θ b`, the iterate rotates the plane `span{g, b}` by `2θ` (the vector at angle
`φ` from `b` goes to angle `φ + 2θ`), so its `k`-th power takes `ψ` to angle `(2k+1)θ`. -/
def Rotation : Prop :=
  ∀ (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (g b ψ : E) (θ : ℝ),
    g ∈ K → b ∈ Kᗮ → ‖g‖ = 1 → ‖b‖ = 1 →
    ψ = (Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b →
    (∀ φ : ℝ, iter K ψ ((Real.sin φ : 𝕜) • g + (Real.cos φ : 𝕜) • b) =
        (Real.sin (φ + 2 * θ) : 𝕜) • g + (Real.cos (φ + 2 * θ) : 𝕜) • b) ∧
      ∀ k : ℕ, (iter K ψ ^ k) ψ =
        (Real.sin ((2 * k + 1) * θ) : 𝕜) • g + (Real.cos ((2 * k + 1) * θ) : 𝕜) • b

/-- The statement of item `ROT2`: BHMT Lemma 1, BHMT Eq. (8), and the block form. -/
def Statement : Prop :=
  Lemma1 𝕜 E ∧ Eq8 𝕜 E ∧ Rotation 𝕜 E

end

end QCertBench.ROT2
