import QCertBench.CPTP.Model
import QCertBench.DENSITY.Model

/-!
# QDETBAL: quantum detailed balance and Gibbs fixed points (definitions)

Item `QDETBAL` (`items/QDETBAL/ITEM.md`), library block `qdetbal` (families METROPOLIS and GIBBS).
This file only defines; it states and proves nothing. `QCertBench.QDETBAL.Statement` states the
item's claims about these definitions. Items QMETRO and LINDGIBBS build on this file, so every
definition below is part of the frozen statement.

## Sources

* C.-F. Chen, M. J. Kastoryano, F. G. S. L. Brandão, A. Gilyén, *Quantum thermal state
  preparation*, arXiv:2303.18224**v2** (library source `CKBG23`), §II, pp. 14–16:
  * Definition II.1 (p. 15): "For a normalized, full-rank state `ρ ≻ 0`, we say that an
    endomorphism `𝓛` satisfies `ρ`-detailed balance whenever the associated *discriminant* is
    self-adjoint with respect to `ρ`, i.e.,
    `𝒟(ρ, 𝓛) := ρ^{−1/4} 𝓛[ρ^{1/4} · ρ^{1/4}] ρ^{−1/4} = ρ^{1/4} 𝓛†[ρ^{−1/4} · ρ^{−1/4}] ρ^{1/4} = 𝒟(ρ, 𝓛)†`",
    with the adjoint taken for the Hilbert–Schmidt inner product `⟨X, Y⟩_HS = Tr(X†Y)`, and (2.1):
    `𝒞[·] = ∑_j α_j A_j[·]B_j` implies `𝒞†[·] = ∑_j α_j* A_j†[·]B_j†`.
  * Proposition II.1 (p. 15): "If a superoperator `𝓛` generates a trace-preserving map and
    satisfies `ρ`-detailed balance, then it annihilates the state `𝓛[ρ] = 0`, or equivalently,
    `𝒟(ρ, 𝓛)[√ρ] = 0`." The proof: `e^{ε𝓛}` is trace-preserving, so `𝓛†[I] = 0`.
  * Definition II.2 (p. 16): `𝒟 = ℋ + 𝒜`, `𝒟† = ℋ − 𝒜`; "`𝓛` satisfies the `ε`-approximate
    `ρ`-detailed balance condition if the anti-Hermitian part `𝒜` is small:
    `½‖𝒟(ρ, 𝓛) − 𝒟(ρ, 𝓛)†‖_{2−2} = ‖𝒜(ρ, 𝓛)‖_{2−2} ≤ ε`". On p. 66 the Frobenius norm of a
    matrix is "equal to the Euclidean norm of its vectorization".
* K. Temme, T. J. Osborne, K. G. Vollbrecht, D. Poulin, F. Verstraete, *Quantum Metropolis
  sampling*, arXiv:0911.3635**v2** (library source `TOVPV09`), §6, p. 22, and §4.2, p. 12:
  * Definition (Quantum detailed balance): "Let `ℰ` denote a completely positive map, and let `σ`
    be a density matrix, then the `ℰ` is said to obey detailed balance with respect to `σ` if the
    induced map, `ℰ_σ[ρ] ≡ ℰ[σ^{1/2}ρσ^{1/2}]` is Hermitian with respect to the Hilbert-Schmidt
    scalar product."
  * (72) = (25): `√(p_n p_m)⟨ψ_i|ℰ[|ψ_n⟩⟨ψ_m|]|ψ_j⟩ = √(p_i p_j)⟨ψ_m|ℰ[|ψ_j⟩⟨ψ_i|]|ψ_n⟩`, for a
    complete orthonormal basis `{|ψ_i⟩}` and a probability distribution `{p_i}`.

Formulas checked against rendered PDF pages on 2026-11-11 (CKBG23 pp. 14–17 and 64–68; TOVPV09
pp. 4, 12, 22–23).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Operators** are complex matrices over a finite index type `X` (a finite-dimensional system;
  on `n` qubits `X = Qubits n`). **Superoperators** are item CPTP's linear maps
  `Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ`, and the **adjoint** `𝓛†` is item CPTP's `hsAdjoint`, the
  adjoint for item HELSTROM's `hsInner A B = Tr(A†B)` (TQI (1.81), (1.112); CPTP's claim
  `AdjointMap`). **States** are item DENSITY's `IsDensity`; full rank is Mathlib's `PosDef`.
* **Matrix powers** `ρ^s` (`mpow ρ s`) are the continuous functional calculus of the Hermitian
  matrix with `x ↦ x^s` (`Real.rpow`), the convention of items TRACEDIST and FIDELITY: for
  `ρ = U diag(μ) U*` it is `U diag(μ^s) U*`. The claims use it on positive definite `ρ` (all
  powers) and on positive semidefinite `σ` (the power `1/2`).
* **The discriminant** `𝒟(ρ, 𝓛)` is `X ↦ ρ^{−1/4} 𝓛[ρ^{1/4} X ρ^{1/4}] ρ^{−1/4}` (`discriminant`),
  and **`ρ`-detailed balance** (`IsDetailedBalance`) is Definition II.1 with its hypotheses:
  `ρ` a density operator, positive definite, and `𝒟(ρ, 𝓛)† = 𝒟(ρ, 𝓛)`. `𝓛` is any linear map
  ("an endomorphism").
* **`e^{𝓛}`** (`superExp`) is Mathlib's exponential of the matrix of `𝓛` in the standard basis
  `{E_{ab}}` of `Matrix X X ℂ`, mapped back to a linear map (Mathlib's `LinearMap.toMatrixAlgEquiv`;
  the exponential of an algebra endomorphism does not depend on the basis). **"`𝓛` generates a
  trace-preserving map"** (`GeneratesTracePreserving`) reads: `e^{t𝓛}` is trace-preserving (CPTP's
  `IsTracePreserving`) for every `t ≥ 0`.
* **Definition II.2** (`hermPart`, `antiHermPart`, `IsApproxDetailedBalance`):
  `ℋ = (𝒟 + 𝒟†)/2`, `𝒜 = (𝒟 − 𝒟†)/2`, and `‖·‖_{2−2}` (`norm22`) is the operator norm for the
  Frobenius norm, that is the operator norm of the map on vectorizations (`hsVec`, the source's
  `|A⟩`) in `EuclideanSpace ℂ (X × X)`. The condition is defined for any linear map `𝓛` (the source
  says "any Lindbladian"; the condition does not use the Lindblad form).
* **TOVPV09's version** (`inducedMap`, `IsQuantumDetailedBalance`): `ℰ_σ = ℰ ∘ (X ↦ σ^{1/2}Xσ^{1/2})`
  and `ℰ_σ† = ℰ_σ`, with `σ` a density operator (full rank is not required). The definition is for
  any linear map; the claims add complete positivity in the Kraus form `ℰ[ρ] = ∑_μ A_μ ρ A_μ†` that
  TOVPV09's lemmas use (CPTP's `IsKrausRep`).
* **The basis condition** (25) = (72) (`BasisCondition`) uses `⟨u|M|v⟩` (`braket`) and `|u⟩⟨v|`
  (`outer`; `outer ψ ψ` is DENSITY's `ketbra ψ`). The state is `σ = ∑_i p_i |ψ_i⟩⟨ψ_i|`
  (`diagState`); the claims take `{|ψ_i⟩}` as a Mathlib `OrthonormalBasis` of `ℂ^X` and `{p_i}` as a
  probability distribution.
-/

namespace QCertBench.QDETBAL

open Matrix QCertBench.CPTP QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **`ρ^s`**: the continuous functional calculus of `ρ` with `x ↦ x^s` (`Real.rpow`). On
`ρ = U diag(μ) U*` (Hermitian) it is `U diag(μ^s) U*`. -/
def mpow (ρ : Matrix X X ℂ) (s : ℝ) : Matrix X X ℂ :=
  cfc (fun x : ℝ => x ^ s) ρ

/-- The superoperator `M ↦ A M B`. -/
def sandwich (A B : Matrix X X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun M := A * M * B
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- **CKBG23 Definition II.1**: the discriminant
`𝒟(ρ, 𝓛) = ρ^{−1/4} 𝓛[ρ^{1/4} · ρ^{1/4}] ρ^{−1/4}`. -/
def discriminant (ρ : Matrix X X ℂ) (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  sandwich (mpow ρ (-(1 / 4))) (mpow ρ (-(1 / 4))) ∘ₗ L ∘ₗ
    sandwich (mpow ρ (1 / 4)) (mpow ρ (1 / 4))

/-- **CKBG23 Definition II.1**: for a normalized, full-rank state `ρ ≻ 0`, `𝓛` satisfies
`ρ`-detailed balance when the discriminant is self-adjoint for the Hilbert–Schmidt inner product. -/
def IsDetailedBalance (ρ : Matrix X X ℂ) (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : Prop :=
  IsDensity ρ ∧ ρ.PosDef ∧ hsAdjoint (discriminant ρ L) = discriminant ρ L

/-- **`e^{𝓛}`**: the matrix exponential of the matrix of `𝓛` in the standard basis `{E_{ab}}` of
`Matrix X X ℂ`, as a linear map. -/
def superExp (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  (LinearMap.toMatrixAlgEquiv (Matrix.stdBasis ℂ X X)).symm
    (NormedSpace.exp (LinearMap.toMatrixAlgEquiv (Matrix.stdBasis ℂ X X) L))

/-- **"`𝓛` generates a trace-preserving map"** (CKBG23 Proposition II.1): `e^{t𝓛}` is
trace-preserving for every `t ≥ 0`. -/
def GeneratesTracePreserving (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsTracePreserving (superExp ((t : ℂ) • L))

/-- **CKBG23 Definition II.2**: the Hermitian part `ℋ(ρ, 𝓛) = (𝒟 + 𝒟†)/2`. -/
def hermPart (ρ : Matrix X X ℂ) (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  (1 / 2 : ℂ) • (discriminant ρ L + hsAdjoint (discriminant ρ L))

/-- **CKBG23 Definition II.2**: the anti-Hermitian part `𝒜(ρ, 𝓛) = (𝒟 − 𝒟†)/2`. -/
def antiHermPart (ρ : Matrix X X ℂ) (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  (1 / 2 : ℂ) • (discriminant ρ L - hsAdjoint (discriminant ρ L))

/-- **Vectorization** `A ↦ |A⟩` (CKBG23 p. 66): the entries of `A` as a vector of
`EuclideanSpace ℂ (X × X)` (item CPTP's `vec`), whose norm is the Frobenius norm `‖A‖₂`. -/
def hsVec : Matrix X X ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (X × X) where
  toFun M := WithLp.toLp 2 (CPTP.vec M)
  invFun v := Matrix.of fun a b => v (a, b)
  map_add' M N := by
    ext p
    simp [CPTP.vec]
  map_smul' c M := by
    ext p
    simp [CPTP.vec]
  left_inv M := by
    ext a b
    simp [CPTP.vec]
  right_inv v := by
    ext p
    simp [CPTP.vec]

/-- **`‖𝒯‖_{2−2}`** (CKBG23 Definition II.2): the operator norm of the superoperator `𝒯` for the
Frobenius norm, that is the operator norm of `|A⟩ ↦ |𝒯[A]⟩` on `EuclideanSpace ℂ (X × X)`. -/
def norm22 (T : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap
      (hsVec.toLinearMap ∘ₗ T ∘ₗ hsVec.symm.toLinearMap)‖

/-- **CKBG23 Definition II.2**: `𝓛` satisfies the `ε`-approximate `ρ`-detailed balance condition:
`ρ` is a normalized full-rank state and `‖𝒜(ρ, 𝓛)‖_{2−2} ≤ ε`. -/
def IsApproxDetailedBalance (ε : ℝ) (ρ : Matrix X X ℂ) (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    Prop :=
  IsDensity ρ ∧ ρ.PosDef ∧ norm22 (antiHermPart ρ L) ≤ ε

/-- **TOVPV09 §6**: the induced map `ℰ_σ[ρ] = ℰ[σ^{1/2}ρσ^{1/2}]`. -/
def inducedMap (σ : Matrix X X ℂ) (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  E ∘ₗ sandwich (mpow σ (1 / 2)) (mpow σ (1 / 2))

/-- **TOVPV09 §6, Definition (Quantum detailed balance)**: `σ` is a density matrix and the induced
map `ℰ_σ` is Hermitian for the Hilbert–Schmidt scalar product. -/
def IsQuantumDetailedBalance (σ : Matrix X X ℂ) (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : Prop :=
  IsDensity σ ∧ hsAdjoint (inducedMap σ E) = inducedMap σ E

/-- `⟨u|M|v⟩`. -/
def braket (u : EuclideanSpace ℂ X) (M : Matrix X X ℂ) (v : EuclideanSpace ℂ X) : ℂ :=
  star (fun x => u x) ⬝ᵥ (M *ᵥ fun x => v x)

/-- `|u⟩⟨v|`: entry `(x, y)` is `u_x conj(v_y)`; `outer ψ ψ` is DENSITY's `ketbra ψ`. -/
def outer (u v : EuclideanSpace ℂ X) : Matrix X X ℂ :=
  Matrix.of fun x y => u x * star (v y)

/-- **TOVPV09 (25) = (72)**: `√(p_n p_m)⟨ψ_i|ℰ[|ψ_n⟩⟨ψ_m|]|ψ_j⟩ = √(p_i p_j)⟨ψ_m|ℰ[|ψ_j⟩⟨ψ_i|]|ψ_n⟩`
for all `i, j, n, m`. -/
def BasisCondition {ι : Type*} (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
    (ψ : ι → EuclideanSpace ℂ X) (p : ι → ℝ) : Prop :=
  ∀ i j n m : ι,
    (Real.sqrt (p n * p m) : ℂ) * braket (ψ i) (E (outer (ψ n) (ψ m))) (ψ j) =
      (Real.sqrt (p i * p j) : ℂ) * braket (ψ m) (E (outer (ψ j) (ψ i))) (ψ n)

/-- **TOVPV09 (26)**: `σ = ∑_i p_i |ψ_i⟩⟨ψ_i|`. -/
def diagState {ι : Type*} [Fintype ι] (ψ : ι → EuclideanSpace ℂ X) (p : ι → ℝ) :
    Matrix X X ℂ :=
  ∑ i, (p i : ℂ) • ketbra (ψ i)

end

end QCertBench.QDETBAL
