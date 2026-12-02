import QCertBench.AA.Statement
import QCertBench.PAULI.Model

/-!
# PHASEREFL: phase-generalized reflections and Grover iterates (statement)

Item `PHASEREFL` (`items/PHASEREFL/ITEM.md`), library block `phaserefl`, which uses block `refl`
(item `ROT2`'s reflections and item `AA`'s `S_χ`, `S₀` and `Q`). This file defines and states; it
proves nothing. `QCertBench.PHASEREFL.Main` states `statement : Statement E`, which step 3 proves.

## Sources

* G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
  Contemp. Math. 305 (2002), arXiv:quant-ph/0005055v1 (library source `BHMT`, registry key
  `arxiv:quant-ph/0005055`), §2.1, p. 11:
  * standing assumption of §2.1 (p. 10): "in the rest of this section, we assume that `0 < a < 1`";
  * Eq. (10): "Given angles `0 ≤ ϕ, φ < 2π`", `Q = Q(𝒜, χ, ϕ, φ) = −𝒜 S₀(ϕ) 𝒜⁻¹ S_χ(φ)`, where
    `S_χ(φ) : |x⟩ ↦ e^{iφ}|x⟩` if `χ(x) = 1` and `|x⟩ ↦ |x⟩` if `χ(x) = 0`, and `S₀(ϕ)` "multiplies
    the amplitude by a factor of `e^{iϕ}` if and only if the state is the zero state `|0⟩`";
  * "just as in the special case `Q(𝒜, χ, π, π)` studied above" (the `Q` of Eq. (1));
  * **Lemma 5** (stated without proof): with `a = ⟨Ψ₁|Ψ₁⟩`,
    `Q|Ψ₁⟩ = e^{iφ}((1 − e^{iϕ})a − 1)|Ψ₁⟩ + e^{iφ}(1 − e^{iϕ})a|Ψ₀⟩` and
    `Q|Ψ₀⟩ = (1 − e^{iϕ})(1 − a)|Ψ₁⟩ − ((1 − e^{iϕ})a + e^{iϕ})|Ψ₀⟩`, so the subspace `H_Ψ`
    spanned by `|Ψ₁⟩` and `|Ψ₀⟩` is stable under `Q`.
* T. J. Yoder, G. H. Low, I. L. Chuang, *Fixed-point quantum search with an optimal number of
  queries*, Phys. Rev. Lett. 113, 210501 (2014), arXiv:1409.3305v2 (library source `YLC`), p. 2:
  * Eq. (4): `|t⟩`, `|t̄⟩` and `|s⟩ = √(1 − λ)|t̄⟩ + √λ|t⟩`, in the matrix notation `|t̄⟩ = (1, 0)ᵀ`,
    `|t⟩ = (0, 1)ᵀ`; the Bloch angle `φ ∈ [0, π]` of `|s⟩` is defined by `sin(φ/2) = √λ`;
  * Eq. (6): `S_s(α) = I − (1 − e^{−iα})|s⟩⟨s|`, with its `2 × 2` matrix (`λ̄ = 1 − λ`);
  * Eq. (7): `S_t(β) = I − (1 − e^{iβ})|t⟩⟨t| = [[1, 0], [0, e^{iβ}]]`;
  * `G(α, β) = −S_s(α) S_t(β)`; "The original Grover iterate used `α = ±π` and `β = ±π`";
  * `R_φ(θ) = exp(−i ½θ (cos(φ)Z + sin(φ)X))`, and Eqs. (8)–(9):
    `S_s(α) = e^{−iα/2} R_φ(α)`, `S_t(β) = e^{iβ/2} R_0(β)`.

The library block states: the phase versions `S_χ(φ)`, `S₀(ϕ)` and
`Q(𝒜, χ, ϕ, φ) = −𝒜 S₀(ϕ) 𝒜⁻¹ S_χ(φ)` still leave the plane spanned by the good and bad parts of
`𝒜|0⟩` invariant (BHMT Lemma 5), and on that plane each factor is an SU(2) rotation of the Bloch
sphere (YLC Eqs. (6)–(9)). Formulas were checked against rendered PDF pages on 2026-11-06.

## Model (each point is a reading choice in `items/PHASEREFL/ITEM.md`)

* **Qubits** (BHMT's own objects): item `CIRCUIT`'s `n`-qubit register, `𝒜` a matrix `U` (unitary
  where a claim needs it) and `χ : Qubits n → Fin 2`, both universally quantified, as in item
  `AA`. `𝒜⁻¹` is `Uᴴ`, as in `AA`. `phaseChi`, `phaseZero` and `genQ` are BHMT's `S_χ(φ)`, `S₀(ϕ)`
  and `Q(𝒜, χ, ϕ, φ)`. No program and no query count: neither source's claim here has a cost.
* **Abstract form** (as in item `ROT2`): `E` is any complex inner product space, `K` a subspace
  with an orthogonal projection (BHMT's good subspace, or YLC's `span{|t⟩}`), `ψ` a unit vector
  (BHMT's `|Ψ⟩ = 𝒜|0⟩`, YLC's `|s⟩`). `phaseSub K φ`, `phaseState ψ ϕ` and `phaseIter K ψ ϕ φ` are
  `S_χ(φ)`, `𝒜 S₀(ϕ) 𝒜⁻¹` and `Q`; `Factors` identifies them with the qubit operators.
  `|Ψ₁⟩`, `|Ψ₀⟩` and `a` are `ROT2`'s `good`, `bad` and `succProb`.
* **Angles.** BHMT's `ϕ` (of `S₀`) is `φ₀` here, BHMT's `φ` (of `S_χ`) is `φ`. Every real angle
  is allowed: the operators depend on the angles only through `e^{iϕ}`, `e^{iφ}`, so this is the
  same set of operators as BHMT's `0 ≤ ϕ, φ < 2π`. YLC's `α`, `β` are any reals, as in YLC.
  YLC's Bloch angle `φ` is `φs` here.
* **`0 < a < 1`** is a hypothesis of every plane claim: BHMT's standing assumption for §2.1, and
  YLC's `λ ≠ 0` with `|t̄⟩` defined by a division by `√(1 − λ)`.
* **YLC's basis** is `tVec K ψ = Ψ₁/√a` and `tbarVec K ψ = Ψ₀/√(1 − a)`. YLC write
  `|t⟩ = e^{−iξ}|T⟩` with `⟨T|s⟩ = √λ e^{iξ}`, which makes `⟨t|s⟩ = √λ e^{2iξ}`, and then the
  second equality of Eq. (4) fails unless `e^{2iξ} = 1`; `|t⟩ = e^{iξ}|T⟩` is the normalized good
  part, which Eq. (4) needs (issue PHASEREFL-1, refuted in `Sanity.lean`).
* **"Acts on the plane by `M`"** (`ActsAs`) is YLC's matrix notation: `T(v₀|t̄⟩ + v₁|t⟩) =
  w₀|t̄⟩ + w₁|t⟩` with `w = M v`, for every `v ∈ ℂ²`.
* **"SU(2)"**: the matrices of Eqs. (6)–(7) have determinant `e^{−iα}` and `e^{iβ}`; Eqs. (8)–(9)
  write them as a global phase times `R_φ(θ)`, and `R_φ(θ)` is in `SU(2)` (`SU2`). `R_φ(θ)` is
  defined by the matrix exponential, as printed.
-/

namespace QCertBench.PHASEREFL

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

/-- `e^{iθ}`. -/
def expI (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I)

/-! ## BHMT §2.1 on `n` qubits -/

/-- BHMT's `S_χ(φ)`: `|x⟩ ↦ e^{iφ}|x⟩` if `χ(x) = 1`, and `|x⟩ ↦ |x⟩` if `χ(x) = 0`. -/
def phaseChi {n : ℕ} (χ : Qubits n → Fin 2) (φ : ℝ) : Op n :=
  Matrix.diagonal fun x => if χ x = 1 then expI φ else 1

/-- BHMT's `S₀(ϕ)`: multiplies the amplitude of the zero state `|0⟩` by `e^{iϕ}` and fixes the
other basis states. -/
def phaseZero (n : ℕ) (φ₀ : ℝ) : Op n :=
  Matrix.diagonal fun x => if x = 0 then expI φ₀ else 1

/-- **BHMT Eq. (10)**: `Q(𝒜, χ, ϕ, φ) = −𝒜 S₀(ϕ) 𝒜⁻¹ S_χ(φ)`, with `𝒜⁻¹ = 𝒜†` as in item `AA`. -/
def genQ {n : ℕ} (U : Op n) (χ : Qubits n → Fin 2) (φ₀ φ : ℝ) : Op n :=
  -(U * phaseZero n φ₀ * Uᴴ * phaseChi χ φ)

/-! ## The same operators on an inner product space -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `I + (e^{iφ} − 1)P_K`: multiplies the vectors of `K` by `e^{iφ}` and fixes `Kᗮ`. For the good
subspace this is BHMT's `S_χ(φ)`. -/
def phaseSub (K : Submodule ℂ E) [K.HasOrthogonalProjection] (φ : ℝ) : E →L[ℂ] E :=
  1 + (expI φ - 1) • K.starProjection

/-- `I + (e^{iϕ} − 1)|ψ⟩⟨ψ|`: for a unit `ψ`, multiplies `ψ` by `e^{iϕ}` and fixes `ψ^⊥`. For
`ψ = 𝒜|0⟩` it is `𝒜 S₀(ϕ) 𝒜⁻¹`. -/
def phaseState (ψ : E) (φ₀ : ℝ) : E →L[ℂ] E :=
  1 + (expI φ₀ - 1) • (innerSL ℂ ψ).smulRight ψ

/-- BHMT's `Q(𝒜, χ, ϕ, φ)` as `−(𝒜 S₀(ϕ) 𝒜⁻¹) S_χ(φ)`; `S_χ(φ)` acts first. -/
def phaseIter (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) (φ₀ φ : ℝ) : E →L[ℂ] E :=
  -(phaseState ψ φ₀ * phaseSub K φ)

/-- **YLC Eq. (6)**: `S_s(α) = I − (1 − e^{−iα})|s⟩⟨s|`. -/
def ylcSs (s : E) (α : ℝ) : E →L[ℂ] E :=
  1 - (1 - expI (-α)) • (innerSL ℂ s).smulRight s

/-- **YLC Eq. (7)**: `S_t(β) = I − (1 − e^{iβ})|t⟩⟨t|`. -/
def ylcSt (t : E) (β : ℝ) : E →L[ℂ] E :=
  1 - (1 - expI β) • (innerSL ℂ t).smulRight t

/-- YLC's generalized Grover iterate `G(α, β) = −S_s(α) S_t(β)`; `S_t(β)` acts first. -/
def ylcG (s t : E) (α β : ℝ) : E →L[ℂ] E :=
  -(ylcSs s α * ylcSt t β)

/-- YLC's `|t⟩`: the good part `Ψ₁ = P_K ψ`, normalized, `Ψ₁/√a`. -/
def tVec (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) : E :=
  ((Real.sqrt (ROT2.succProb K ψ))⁻¹ : ℂ) • ROT2.good K ψ

/-- YLC's `|t̄⟩`: the bad part `Ψ₀ = P_{Kᗮ} ψ`, normalized, `Ψ₀/√(1 − a)`. -/
def tbarVec (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) : E :=
  ((Real.sqrt (1 - ROT2.succProb K ψ))⁻¹ : ℂ) • ROT2.bad K ψ

/-- YLC's matrix notation: the column `(v₀, v₁)ᵀ` stands for `v₀|t̄⟩ + v₁|t⟩`. -/
def onPlane (tbar t : E) (v : Fin 2 → ℂ) : E :=
  v 0 • tbar + v 1 • t

/-- `T` maps the plane spanned by `tbar` and `t` into itself and acts on it by the `2 × 2` matrix
`M`, in YLC's matrix notation. -/
def ActsAs (tbar t : E) (T : E →L[ℂ] E) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ v : Fin 2 → ℂ, T (onPlane tbar t v) = onPlane tbar t (M *ᵥ v)

end Abstract

/-! ## YLC's `2 × 2` matrices -/

/-- The matrix of **YLC Eq. (6)**:
`[[1 − (1 − e^{−iα})λ̄, −(1 − e^{−iα})√(λλ̄)], [−(1 − e^{−iα})√(λλ̄), 1 − (1 − e^{−iα})λ]]`,
with `λ̄ = 1 − λ`. -/
def matSs (lam α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 - (1 - expI (-α)) * ((1 - lam : ℝ) : ℂ),
      -((1 - expI (-α)) * (Real.sqrt (lam * (1 - lam)) : ℂ));
    -((1 - expI (-α)) * (Real.sqrt (lam * (1 - lam)) : ℂ)),
      1 - (1 - expI (-α)) * (lam : ℂ)]

/-- The matrix of **YLC Eq. (7)**: `[[1, 0], [0, e^{iβ}]]`. -/
def matSt (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, expI β]

/-- YLC: `R_φ(θ) = exp(−i ½θ (cos(φ)Z + sin(φ)X))`, with the Pauli matrices `Z` (item `PAULI`)
and `X` (item `CIRCUIT`). -/
def blochR (φ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) •
    ((Real.cos φ : ℂ) • PAULI.pauliZMat + (Real.sin φ : ℂ) • pauliXMat))

/-! ## The claims -/

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Generalization** (library edge `phaserefl` → `refl`): at `ϕ = φ = π` the phase operators
are BHMT's `S_χ`, `S₀` and the `Q` of Eq. (1) (item `AA`'s round `iterProg`), and item `ROT2`'s
reflections and iterate; and YLC's "original Grover iterate used `α = ±π` and `β = ±π`":
`G(±π, ±π) = −R_s R_t` with `R_x = I − 2|x⟩⟨x|`. -/
def Generalizes : Prop :=
  (∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2),
    phaseChi χ Real.pi = phaseOracle χ ∧ phaseZero n Real.pi = AA.refl0 n ∧
      genQ U χ Real.pi Real.pi = (AA.iterProg n).eval (AA.boxes U χ)) ∧
  (∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E),
    phaseSub K Real.pi = ROT2.reflSub K ∧ phaseState ψ Real.pi = ROT2.reflState ψ ∧
      phaseIter K ψ Real.pi Real.pi = ROT2.iter K ψ) ∧
  ∀ (s t : E) (α β : ℝ), (α = Real.pi ∨ α = -Real.pi) → (β = Real.pi ∨ β = -Real.pi) →
    ylcG s t α β = -(ROT2.reflState s * ROT2.reflState t)

/-- **BHMT p. 11** ("the action of `Q(𝒜, χ, ϕ, φ)` is also realized by applying an operator that is
composed of two pseudo-reflections: the operator `𝒜 S₀(ϕ) 𝒜⁻¹` and the operator `−S_χ(φ)`"):
`S_χ(φ)` is `I + (e^{iφ} − 1)P_K` for the good subspace `K`, and for a unitary `𝒜`,
`𝒜 S₀(ϕ) 𝒜⁻¹ = I + (e^{iϕ} − 1)|ψ⟩⟨ψ|` with `ψ = 𝒜|0⟩`, so `Q` is `phaseIter K ψ ϕ φ`. YLC's
`S_s(α)` is `phaseState s (−α)` and `S_t(β)` is `phaseState t β`. -/
def Factors : Prop :=
  (∀ (n : ℕ) (χ : Qubits n → Fin 2) (φ : ℝ),
    act (phaseChi χ φ) = phaseSub (AA.goodSub χ) φ) ∧
  (∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2) (φ₀ φ : ℝ), U ∈ unitaryGroup (Qubits n) ℂ →
    act (U * phaseZero n φ₀ * Uᴴ) = phaseState (act U (ket 0)) φ₀ ∧
      act (genQ U χ φ₀ φ) = phaseIter (AA.goodSub χ) (act U (ket 0)) φ₀ φ) ∧
  ∀ (s t : E) (α β : ℝ), ylcSs s α = phaseState s (-α) ∧ ylcSt t β = phaseState t β

/-- **BHMT Lemma 5**, on `n` qubits: for a unitary `𝒜`, any `χ` with `0 < a < 1`, and any angles,
with `|Ψ₁⟩`, `|Ψ₀⟩` the good and bad parts of `𝒜|0⟩` and `a = ⟨Ψ₁|Ψ₁⟩`. -/
def Lemma5Qubits : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    0 < ROT2.succProb (AA.goodSub χ) (act U (ket 0)) →
    ROT2.succProb (AA.goodSub χ) (act U (ket 0)) < 1 →
    ∀ φ₀ φ : ℝ,
      act (genQ U χ φ₀ φ) (ROT2.good (AA.goodSub χ) (act U (ket 0))) =
          (expI φ * ((1 - expI φ₀) * (ROT2.succProb (AA.goodSub χ) (act U (ket 0)) : ℂ) - 1)) •
              ROT2.good (AA.goodSub χ) (act U (ket 0)) +
            (expI φ * (1 - expI φ₀) * (ROT2.succProb (AA.goodSub χ) (act U (ket 0)) : ℂ)) •
              ROT2.bad (AA.goodSub χ) (act U (ket 0)) ∧
        act (genQ U χ φ₀ φ) (ROT2.bad (AA.goodSub χ) (act U (ket 0))) =
          ((1 - expI φ₀) * (1 - (ROT2.succProb (AA.goodSub χ) (act U (ket 0)) : ℂ))) •
              ROT2.good (AA.goodSub χ) (act U (ket 0)) -
            ((1 - expI φ₀) * (ROT2.succProb (AA.goodSub χ) (act U (ket 0)) : ℂ) + expI φ₀) •
              ROT2.bad (AA.goodSub χ) (act U (ket 0))

/-- **BHMT Lemma 5**, on any complex inner product space: the same two identities for
`phaseIter K ψ ϕ φ`, a unit `ψ` with `0 < a < 1`, and any angles. -/
def Lemma5 : Prop :=
  ∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    0 < ROT2.succProb K ψ → ROT2.succProb K ψ < 1 → ∀ φ₀ φ : ℝ,
      phaseIter K ψ φ₀ φ (ROT2.good K ψ) =
          (expI φ * ((1 - expI φ₀) * (ROT2.succProb K ψ : ℂ) - 1)) • ROT2.good K ψ +
            (expI φ * (1 - expI φ₀) * (ROT2.succProb K ψ : ℂ)) • ROT2.bad K ψ ∧
        phaseIter K ψ φ₀ φ (ROT2.bad K ψ) =
          ((1 - expI φ₀) * (1 - (ROT2.succProb K ψ : ℂ))) • ROT2.good K ψ -
            ((1 - expI φ₀) * (ROT2.succProb K ψ : ℂ) + expI φ₀) • ROT2.bad K ψ

/-- **Library block `phaserefl`** (BHMT p. 11: "the subspace `H_Ψ` spanned by `|Ψ₁⟩` and `|Ψ₀⟩` is
stable under the action of `Q`"): the plane spanned by the good and bad parts of `ψ` is invariant
under `Q(𝒜, χ, ϕ, φ)` for all angles. -/
def Invariant : Prop :=
  ∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    0 < ROT2.succProb K ψ → ROT2.succProb K ψ < 1 → ∀ (φ₀ φ : ℝ),
      ∀ v ∈ Submodule.span ℂ {ROT2.good K ψ, ROT2.bad K ψ},
        phaseIter K ψ φ₀ φ v ∈ Submodule.span ℂ {ROT2.good K ψ, ROT2.bad K ψ}

/-- **YLC Eqs. (4), (6), (7)** and the library block's "on that plane each factor is" YLC's matrix:
for a unit `ψ` (YLC's `|s⟩`) with `0 < λ < 1` (`λ = a`), `|t̄⟩` and `|t⟩` are orthonormal, lie in
`Kᗮ` and `K`, and satisfy Eq. (4) and `|t̄⟩ = (|s⟩ − ⟨t|s⟩|t⟩)/√(1 − λ)`; YLC's `S_s(α)`, `S_t(β)`
and `G(α, β)` act on the plane by the matrices of Eqs. (6), (7) and their product; and the
factors `𝒜 S₀(ϕ) 𝒜⁻¹`, `S_χ(φ)` of BHMT's `Q` and `Q` itself act there as YLC's `S_s(−ϕ)`,
`S_t(φ)` and `G(−ϕ, φ)`. -/
def Plane : Prop :=
  ∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E), ‖ψ‖ = 1 →
    0 < ROT2.succProb K ψ → ROT2.succProb K ψ < 1 →
    (‖tbarVec K ψ‖ = 1 ∧ ‖tVec K ψ‖ = 1 ∧ ⟪tbarVec K ψ, tVec K ψ⟫_ℂ = 0 ∧
      tVec K ψ ∈ K ∧ tbarVec K ψ ∈ Kᗮ ∧
      ψ = onPlane (tbarVec K ψ) (tVec K ψ)
        ![(Real.sqrt (1 - ROT2.succProb K ψ) : ℂ), (Real.sqrt (ROT2.succProb K ψ) : ℂ)] ∧
      ⟪tVec K ψ, ψ⟫_ℂ = (Real.sqrt (ROT2.succProb K ψ) : ℂ) ∧
      tbarVec K ψ = ((Real.sqrt (1 - ROT2.succProb K ψ))⁻¹ : ℂ) •
        (ψ - ⟪tVec K ψ, ψ⟫_ℂ • tVec K ψ)) ∧
    (∀ α : ℝ, ActsAs (tbarVec K ψ) (tVec K ψ) (ylcSs ψ α) (matSs (ROT2.succProb K ψ) α)) ∧
    (∀ β : ℝ, ActsAs (tbarVec K ψ) (tVec K ψ) (ylcSt (tVec K ψ) β) (matSt β)) ∧
    (∀ α β : ℝ, ActsAs (tbarVec K ψ) (tVec K ψ) (ylcG ψ (tVec K ψ) α β)
      (-(matSs (ROT2.succProb K ψ) α * matSt β))) ∧
    ∀ φ₀ φ : ℝ,
      ActsAs (tbarVec K ψ) (tVec K ψ) (phaseState ψ φ₀) (matSs (ROT2.succProb K ψ) (-φ₀)) ∧
        ActsAs (tbarVec K ψ) (tVec K ψ) (phaseSub K φ) (matSt φ) ∧
        ActsAs (tbarVec K ψ) (tVec K ψ) (phaseIter K ψ φ₀ φ)
          (-(matSs (ROT2.succProb K ψ) (-φ₀) * matSt φ))

/-- **YLC Eq. (8)**: `S_s(α) = e^{−iα/2} R_φ(α)`, where `φ ∈ [0, π]` is the Bloch angle of `|s⟩`,
`sin(φ/2) = √λ`, for `0 < λ < 1`. -/
def Eq8 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ φs : ℝ, 0 ≤ φs → φs ≤ Real.pi →
    Real.sin (φs / 2) = Real.sqrt lam →
    ∀ α : ℝ, matSs lam α = expI (-(α / 2)) • blochR φs α

/-- **YLC Eq. (9)**: `S_t(β) = e^{iβ/2} R_0(β)`. -/
def Eq9 : Prop :=
  ∀ β : ℝ, matSt β = expI (β / 2) • blochR 0 β

/-- YLC: "Their SU(2) representations": every `R_φ(θ)` is in `SU(2)`. -/
def SU2 : Prop :=
  ∀ φ θ : ℝ, blochR φ θ ∈ specialUnitaryGroup (Fin 2) ℂ

/-- The statement of item `PHASEREFL`: the generalization of `S_χ`, `S₀`, `Q` and YLC's `G`; the
factorization of `Q` and the operator form of YLC's `S_s`, `S_t`; BHMT Lemma 5 on qubits and in
general; the block's invariant plane; YLC Eqs. (4), (6), (7) on that plane, with BHMT's factors;
and YLC Eqs. (8), (9) with `R_φ(θ) ∈ SU(2)`. -/
def Statement : Prop :=
  Generalizes E ∧ Factors E ∧ Lemma5Qubits ∧ Lemma5 E ∧ Invariant E ∧ Plane E ∧ Eq8 ∧ Eq9 ∧ SU2

end

end QCertBench.PHASEREFL
