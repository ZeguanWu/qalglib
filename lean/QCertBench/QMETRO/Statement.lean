import QCertBench.QDETBAL.Model
import QCertBench.TRACEDIST.Model

/-!
# QMETRO: quantum Metropolis sampling, the ideal chain's detailed balance (statement)

Item `QMETRO` (`items/QMETRO/ITEM.md`), library block `qmetro` (family METROPOLIS). Source:
K. Temme, T. J. Osborne, K. G. Vollbrecht, D. Poulin, F. Verstraete, *Quantum Metropolis sampling*,
arXiv:0911.3635v2 (library source `TOVPV09`), §3 (pp. 5–9), §4.2 (pp. 12–15), §4.3 (p. 16). Every
formula below was checked on rendered pages; `ITEM.md` quotes them.

## What is stated (scope (a), `ITEM.md` R1)

* `MetropolisIdentity`: `e^{−βE_l} min(1, e^{−β(E_i−E_l)}) = e^{−βE_i} min(1, e^{−β(E_l−E_i)})`, the
  step from (29) to (30).
* `AcceptBalance`: with ideal phase estimation, the accept instance `A` (27) satisfies the detailed
  balance condition (25) for the Gibbs weights `p_i = e^{−βE_i}/Z` and the eigenvectors of `H`,
  when the moves obey `dμ(C) = dμ(C†)` (31): the proof (28)–(31).
* `RejectZeroBalance`: the first reject instance `B₀` ((32)–(33) with `n = 0`, (23)) satisfies
  (25): the proof (34)–(36) at `n = 0`.
* `ErrorBound`: (44) by the proof (45), for a chain that is trace-norm contracting (43), as §4.3
  assumes.
* `FailureBound`: the step from (6) to (7) of §3.1.

The detailed balance condition is item QDETBAL's `BasisCondition` (TOVPV09 (25) = (72)).

Not stated (`ITEM.md`, R2–R6): the reject instances `B_n` for `n ≥ 1` (a gap in the last step of
(36)); the Gibbs fixed point of the whole chain; ergodicity and uniqueness (cited [36], [37]);
§3.1 (4)–(6) and Jordan's lemma in general; §3.2 (cited [34]); (46)–(47); the realistic phase
estimation (49)–(61) (cited [33], issue METROPOLIS-1).

## Model (reading choices in `ITEM.md`)

* **The system** is a finite type `X`. **The Hamiltonian** is given by its eigendecomposition: an
  orthonormal eigenbasis `ψ : ι → ℂ^X` (a Mathlib `OrthonormalBasis` in the claims) with energies
  `E : ι → ℝ`, degenerate energies allowed.
* **Ideal phase estimation** (§4.2: `M^{p†}_E M^q_E = δ_{pq} Π_{E+p}`): exact energy measurements, the
  projectors `Π_e = ∑_{i : E_i = e} |ψ_i⟩⟨ψ_i|` (`energyProj`) for `e` in the set of energies.
* **The moves** (Step 2, (31)): a finite family of matrices `C_a` with weights `w_a`
  (`IsSymmetricMoves`): unitaries, a probability distribution, and an involution `a ↦ a*` with
  `C_{a*} = C_a†` and `w_{a*} = w_a`, which is `dμ(C) = dμ(C†)`.
* **The Metropolis probability** (3) for a move from energy `e₁` to `e₂` is
  `min(1, e^{−β(e₂−e₁)})` (`accProb`); `W` (2) and `R^s = W†|s⟩⟨s|W` (16) use it with `e₁` the energy
  of the first register and `e₂` that of the second.
-/

namespace QCertBench.QMETRO

open Matrix QCertBench.QDETBAL QCertBench.DENSITY QCertBench.TRACEDIST

noncomputable section

variable {X ι κ : Type} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ]

/-! ### The model -/

/-- The energy projector `Π_e = ∑_{i : E_i = e} |ψ_i⟩⟨ψ_i|` (§4.2, ideal phase estimation). -/
def energyProj (ψ : ι → EuclideanSpace ℂ X) (E : ι → ℝ) (e : ℝ) : Matrix X X ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => E i = e), outer (ψ i) (ψ i)

/-- The set of energies `{E_i}`. -/
def energies (E : ι → ℝ) : Finset ℝ :=
  Finset.univ.image E

/-- The Gibbs weights `p_i = e^{−βE_i}/Z`, `Z = ∑_j e^{−βE_j}` (§4.2). -/
def gibbsWeight (β : ℝ) (E : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)

/-- The Metropolis acceptance probability (3) of a move from energy `e₁` to energy `e₂`:
`min(1, e^{−β(e₂−e₁)})`. -/
def accProb (β e₁ e₂ : ℝ) : ℝ :=
  min 1 (Real.exp (-β * (e₂ - e₁)))

/-- **The moves** (Step 2, (31)): unitaries `C_a` drawn with probabilities `w_a`, and an involution
`a ↦ a*` with `C_{a*} = C_a†` and `w_{a*} = w_a` (`dμ(C) = dμ(C†)`). -/
def IsSymmetricMoves (C : κ → Matrix X X ℂ) (w : κ → ℝ) (inv : κ → κ) : Prop :=
  (∀ a, C a ∈ unitaryGroup X ℂ) ∧ (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
    (∀ a, inv (inv a) = a) ∧ (∀ a, C (inv a) = (C a)ᴴ) ∧ (∀ a, w (inv a) = w a)

/-- **The accept instance** (27):
`A[ρ] = ∑_{E₁,E₂} ∫dμ(C) min(1, e^{−β(E₂−E₁)}) Π_{E₂}CΠ_{E₁} ρ Π_{E₁}C†Π_{E₂}`. -/
def acceptMap (β : ℝ) (ψ : ι → EuclideanSpace ℂ X) (E : ι → ℝ) (C : κ → Matrix X X ℂ)
    (w : κ → ℝ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  ∑ a, ∑ e₁ ∈ energies E, ∑ e₂ ∈ energies E,
    ((w a * accProb β e₁ e₂ : ℝ) : ℂ) •
      sandwich (energyProj ψ E e₂ * C a * energyProj ψ E e₁)
        (energyProj ψ E e₁ * (C a)ᴴ * energyProj ψ E e₂)

/-- The gate `W` (2) for the acceptance probability `f`:
`[[√(1−f), √f], [√f, −√(1−f)]]`. -/
def wGate (f : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt (1 - f) : ℝ) : ℂ), ((Real.sqrt f : ℝ) : ℂ);
     ((Real.sqrt f : ℝ) : ℂ), -((Real.sqrt (1 - f) : ℝ) : ℂ)]

/-- `R^s = W†|s⟩⟨s|W` (16). -/
def rProj (f : ℝ) (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (wGate f)ᴴ * Matrix.single s s 1 * wGate f

/-- `g_E` for `n = 0` (23): `⟨0|R⁰(E, r)R⁰(E, l)|0⟩`, with `R⁰(E, l)` built from the acceptance
probability of a move from energy `E` to energy `l`. -/
def gZero (β e l r : ℝ) : ℂ :=
  (rProj (accProb β e r) 0 * rProj (accProb β e l) 0) 0 0

/-- The chain `D⁰_E` for `n = 0` (33): `Π_E C†Π_l C Π_E`. -/
def dChain (ψ : ι → EuclideanSpace ℂ X) (E : ι → ℝ) (e l : ℝ) (C : Matrix X X ℂ) :
    Matrix X X ℂ :=
  energyProj ψ E e * Cᴴ * energyProj ψ E l * C * energyProj ψ E e

/-- **The first reject instance** (32) with `n = 0`:
`B₀[ρ] = ∑_E ∑_{l,r} g_E(l, r) ∫dμ(C) D⁰_E(l) ρ D⁰_E(r)†`. -/
def rejectZeroMap (β : ℝ) (ψ : ι → EuclideanSpace ℂ X) (E : ι → ℝ) (C : κ → Matrix X X ℂ)
    (w : κ → ℝ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  ∑ a, ∑ e ∈ energies E, ∑ l ∈ energies E, ∑ r ∈ energies E,
    ((w a : ℂ) * gZero β e l r) • sandwich (dChain ψ E e l (C a)) (dChain ψ E e r (C a))ᴴ

/-! ### The claims -/

/-- **The Metropolis identity**, the step from (29) to (30):
`e^{−βE_l} min(1, e^{−β(E_i−E_l)}) = e^{−βE_i} min(1, e^{−β(E_l−E_i)})`. -/
def MetropolisIdentity : Prop :=
  ∀ β e₁ e₂ : ℝ, Real.exp (-β * e₁) * accProb β e₁ e₂ = Real.exp (-β * e₂) * accProb β e₂ e₁

/-- **The accept instance obeys detailed balance** (§4.2, (27)–(31)): for an orthonormal eigenbasis
`{|ψ_i⟩}` with energies `E_i` and moves with `dμ(C) = dμ(C†)`, `A` satisfies (25) with the Gibbs
weights `p_i = e^{−βE_i}/Z`. -/
def AcceptBalance : Prop :=
  ∀ (X ι κ : Type) [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ]
    (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ) (β : ℝ)
    (C : κ → Matrix X X ℂ) (w : κ → ℝ) (inv : κ → κ),
    IsSymmetricMoves C w inv → BasisCondition (acceptMap β ψ E C w) ψ (gibbsWeight β E)

/-- **The first reject instance obeys detailed balance** (§4.2, (32)–(36) with `n = 0`): `B₀`
satisfies (25) with the Gibbs weights and the eigenbasis. -/
def RejectZeroBalance : Prop :=
  ∀ (X ι κ : Type) [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ]
    (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ) (β : ℝ)
    (C : κ → Matrix X X ℂ) (w : κ → ℝ) (inv : κ → κ),
    IsSymmetricMoves C w inv → BasisCondition (rejectZeroMap β ψ E C w) ψ (gibbsWeight β E)

/-- **The error bound** (44) with its proof (45) (§4.3): if the chain `ℰ` maps states to states and
is trace-norm contracting, `‖ℰ[ρ − σ]‖₁ ≤ η₁‖ρ − σ‖₁` with `0 ≤ η₁ < 1` (43), and `σ*` is a fixed
state, then `‖σ* − ρ_G‖₁ ≤ ε^{sg}/(1 − η₁)` for the Gibbs state `ρ_G` and any
`ε^{sg} ≥ ‖ℰ[ρ_G] − ρ_G‖₁`. -/
def ErrorBound : Prop :=
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι]
    (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ) (β : ℝ)
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (η ε : ℝ) (σs : Matrix X X ℂ),
    0 ≤ η → η < 1 →
    (∀ ρ, IsDensity ρ → IsDensity (Φ ρ)) →
    (∀ ρ σ, IsDensity ρ → IsDensity σ → traceNorm (Φ (ρ - σ)) ≤ η * traceNorm (ρ - σ)) →
    IsDensity σs → Φ σs = σs →
    traceNorm (Φ (diagState ψ (gibbsWeight β E)) - diagState ψ (gibbsWeight β E)) ≤ ε →
    traceNorm (σs - diagState ψ (gibbsWeight β E)) ≤ ε / (1 - η)

/-- **The step from (6) to (7)** (§3.1): for `n ≥ 1` and `0 ≤ d ≤ 1`,
`d(1 − d)(d² + (1 − d)²)ⁿ ≤ (1/(2(n + 1)))(1/(1 + 1/n))ⁿ`. -/
def FailureBound : Prop :=
  ∀ (n : ℕ) (d : ℝ), 1 ≤ n → 0 ≤ d → d ≤ 1 →
    d * (1 - d) * (d ^ 2 + (1 - d) ^ 2) ^ n ≤
      1 / (2 * ((n : ℝ) + 1)) * (1 / (1 + 1 / (n : ℝ))) ^ n

/-- **The statement of item QMETRO.** -/
def Statement : Prop :=
  MetropolisIdentity ∧ AcceptBalance ∧ RejectZeroBalance ∧ ErrorBound ∧ FailureBound

end

end QCertBench.QMETRO
