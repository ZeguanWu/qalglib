import Mathlib

/-!
# QREJSAMP: definitions (quantum rejection sampling)

Item `QREJSAMP` (`items/QREJSAMP/ITEM.md`), library block `qrejsamp`. Definitions only; the claims are
in `QCertBench.QREJSAMP.Statement`.

Source: M. Ozols, M. Roetteler, J. Roland, *Quantum rejection sampling*, arXiv:1103.2774v4 (library
source `ORR13`), §2 (Definitions 1, 2, 5), §3 (Theorem 1, Lemmas 1–3), PDF pp. 3–9.

## The problem (Definitions 1–2)

* `H d n = ℂ^d ⊗ ℂ^n` (index `Fin d × Fin n`); `|0̄⟩_{dn}` is the basis vector `(0, 0)`.
* `π, σ ∈ ℝⁿ` with nonnegative entries and `‖π‖₂ = ‖σ‖₂ = 1`; `σ_k > 0` (ORR13 §2: "For simplicity, we
  assume that `σ_k > 0` for all `k ∈ [n]`").
* For unit `ξ_k ∈ ℂ^d`: `|π^ξ⟩ = ∑_k π_k|ξ_k⟩|k⟩` and `|σ^ξ⟩ = ∑_k σ_k|ξ_k⟩|k⟩` (`stateOf`).
* A valid oracle for `ξ` is any unitary `O` on `H d n` with `O|0̄⟩ = |π^ξ⟩`; ORR13's `O_{ξ,u} = V_ξ O u`
  with `u|0̄⟩ = |0̄⟩` are exactly these.
* An algorithm (`Algorithm`) acts on `H d n ⊗ ℂ^W` for a finite workspace `W`: it starts in
  `|0̄⟩|w₀⟩`, applies known unitaries `U₀, …, U_T` interleaved with `T` queries, each `O ⊗ I` or
  `O† ⊗ I`, and names a unit workspace state `|0̄⟩_W` (`std`), Definition 1's "normalized standard state
  for some workspace". Its query count is `T`.
* It solves `QSampling_{π→σ}` with success probability `p` (`Solves`) if for every unit `ξ` and every
  valid oracle `O`, its final state `ψ` satisfies `ℜ⟨ψ | σ^ξ ⊗ 0̄_W⟩ ≥ √p` (ORR13 (1), equivalent to
  Definition 1's `|ψ⟩ = √p|σ^ξ⟩|0̄⟩ + |error⟩` with `‖error‖ ≤ √(1−p)` for a unit `ψ`).

## The water-filling vector (Definition 5)

`p_min = (σᵀπ)²`, `p_max = ∑_{k : π_k > 0} σ_k²`, `γ_min = min_{k : π_k > 0} π_k/σ_k`,
`γ_max = max_k π_k/σ_k`, `ε_k(γ) = min{π_k, γσ_k}`, `p(γ) = (σᵀε(γ)/‖ε(γ)‖₂)²`, and
`ε^p_{π→σ} = ε(γ̄)` for `γ̄ ∈ [γ_min, γ_max]` with `p(γ̄) = p` (`IsWaterFill p ε`).
-/

namespace QCertBench.QREJSAMP

open scoped InnerProductSpace

noncomputable section

/-! ## Vectors -/

/-- `ℂ^d ⊗ ℂ^n`. -/
abbrev H (d n : ℕ) := EuclideanSpace ℂ (Fin d × Fin n)

/-- `|ψ_a⟩ = ∑_k a_k |ξ_k⟩|k⟩` for real amplitudes `a`. -/
def stateOf {d n : ℕ} (a : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) : H d n :=
  (WithLp.equiv 2 _).symm fun r => (a r.2 : ℂ) * ξ r.2 r.1

/-- `|0̄⟩_{dn}`, the basis vector `(0, 0)`. -/
def zeroBar (d n : ℕ) [NeZero d] [NeZero n] : H d n :=
  EuclideanSpace.single (0, 0) 1

/-- The real inner product `aᵀb` on `ℝⁿ`. -/
def dotR {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ k, a k * b k

/-- `‖a‖₂`. -/
def norm2 {n : ℕ} (a : Fin n → ℝ) : ℝ := Real.sqrt (∑ k, a k ^ 2)

/-- The admissible amplitude vectors: nonnegative, unit, and (for `σ`) positive. -/
def Admissible {n : ℕ} (π σ : Fin n → ℝ) : Prop :=
  (∀ k, 0 ≤ π k) ∧ (∀ k, 0 < σ k) ∧ norm2 π = 1 ∧ norm2 σ = 1

/-! ## Algorithms -/

/-- The full space `ℂ^d ⊗ ℂ^n ⊗ ℂ^W`. -/
abbrev Full (d n : ℕ) (W : Type) [Fintype W] := EuclideanSpace ℂ ((Fin d × Fin n) × W)

/-- `O ⊗ I_W`: apply `O` to every workspace slice. -/
def liftOp {d n : ℕ} (W : Type) [Fintype W] (O : H d n →L[ℂ] H d n) :
    EuclideanSpace ℂ ((Fin d × Fin n) × W) →L[ℂ] EuclideanSpace ℂ ((Fin d × Fin n) × W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 _).symm fun rw =>
        O ((WithLp.equiv 2 _).symm fun r => v (r, rw.2)) rw.1
      map_add' := fun v w => by
        ext rw
        change (O ((WithLp.equiv 2 (Fin d × Fin n → ℂ)).symm (fun r => v (r, rw.2)) +
          (WithLp.equiv 2 (Fin d × Fin n → ℂ)).symm (fun r => w (r, rw.2)))) rw.1 = _
        rw [map_add]
        rfl
      map_smul' := fun c v => by
        ext rw
        change (O (c • (WithLp.equiv 2 (Fin d × Fin n → ℂ)).symm (fun r => v (r, rw.2)))) rw.1 = _
        rw [map_smul]
        rfl }

/-- A quantum query algorithm for `QSampling_{π→σ}` on `ℂ^d ⊗ ℂ^n`: a finite workspace `W` with an
initial basis state `w₀` and a unit standard state `std`, `T` queries (`dag i`: the `i`-th query is
`O†`), and `T + 1` known unitaries. -/
structure Algorithm (d n : ℕ) where
  W : Type
  [fW : Fintype W]
  [dW : DecidableEq W]
  w₀ : W
  std : EuclideanSpace ℂ W
  T : ℕ
  dag : Fin T → Bool
  U : Fin (T + 1) → unitary (EuclideanSpace ℂ ((Fin d × Fin n) × W) →L[ℂ]
    EuclideanSpace ℂ ((Fin d × Fin n) × W))

attribute [instance] Algorithm.fW Algorithm.dW

/-- The query of step `i`: `O ⊗ I` or `O† ⊗ I`. -/
def Algorithm.query {d n : ℕ} (A : Algorithm d n) (O : H d n →L[ℂ] H d n) (i : Fin A.T) :
    EuclideanSpace ℂ ((Fin d × Fin n) × A.W) →L[ℂ] EuclideanSpace ℂ ((Fin d × Fin n) × A.W) :=
  liftOp A.W (if A.dag i then ContinuousLinearMap.adjoint O else O)

/-- The state after `k` steps: `U_0|0̄⟩|w₀⟩` after none, and step `k + 1 ≤ T` applies query `k` and
then `U_{k+1}`. Steps past `T` change nothing. -/
def Algorithm.stateAt {d n : ℕ} [NeZero d] [NeZero n] (A : Algorithm d n)
    (O : H d n →L[ℂ] H d n) : ℕ → Full d n A.W
  | 0 => (A.U 0 : Full d n A.W →L[ℂ] Full d n A.W) (EuclideanSpace.single ((0, 0), A.w₀) 1)
  | k + 1 =>
    if h : k < A.T then
      (A.U ⟨k + 1, Nat.succ_lt_succ h⟩ : Full d n A.W →L[ℂ] Full d n A.W)
        (A.query O ⟨k, h⟩ (A.stateAt O k))
    else A.stateAt O k

/-- The final state `U_T Q_T ⋯ U_1 Q_1 U_0 |0̄⟩|w₀⟩` (queries numbered from `1` here, from `0` in
`dag` and `query`). -/
def Algorithm.run {d n : ℕ} [NeZero d] [NeZero n] (A : Algorithm d n) (O : H d n →L[ℂ] H d n) :
    Full d n A.W :=
  A.stateAt O A.T

/-- `|σ^ξ⟩ ⊗ |0̄⟩_W`. -/
def target {d n : ℕ} (W : Type) [Fintype W] (σ : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d))
    (std : EuclideanSpace ℂ W) : EuclideanSpace ℂ ((Fin d × Fin n) × W) :=
  (WithLp.equiv 2 _).symm fun rw => stateOf σ ξ rw.1 * std rw.2

/-- **ORR13 Definitions 1–2:** `A` solves `QSampling_{π→σ}` with success probability `p`: for every
list `ξ` of unit vectors and every unitary oracle `O` with `O|0̄⟩ = |π^ξ⟩`, the final state `ψ` has
`ℜ⟨ψ | σ^ξ ⊗ 0̄_W⟩ ≥ √p`, and the standard workspace state is a unit vector. -/
def Algorithm.Solves {d n : ℕ} [NeZero d] [NeZero n] (A : Algorithm d n) (π σ : Fin n → ℝ)
    (p : ℝ) : Prop :=
  ‖A.std‖ = 1 ∧
  ∀ (ξ : Fin n → EuclideanSpace ℂ (Fin d)) (O : unitary (H d n →L[ℂ] H d n)),
    (∀ k, ‖ξ k‖ = 1) → (O : H d n →L[ℂ] H d n) (zeroBar d n) = stateOf π ξ →
    Real.sqrt p ≤ (⟪target A.W σ ξ A.std, A.run (O : H d n →L[ℂ] H d n)⟫_ℂ).re

/-! ## The water-filling vector (Definition 5) -/

/-- `p_min = (σᵀπ)²`. -/
def pMin {n : ℕ} (π σ : Fin n → ℝ) : ℝ := dotR σ π ^ 2

/-- `p_max = ∑_{k : π_k > 0} σ_k²`. -/
def pMax {n : ℕ} (π σ : Fin n → ℝ) : ℝ := ∑ k, if 0 < π k then σ k ^ 2 else 0

/-- `ε_k(γ) = min{π_k, γσ_k}`. -/
def epsVec {n : ℕ} (π σ : Fin n → ℝ) (γ : ℝ) : Fin n → ℝ := fun k => min (π k) (γ * σ k)

/-- `p(γ) = (σᵀε(γ)/‖ε(γ)‖₂)²`. -/
def pOf {n : ℕ} (π σ : Fin n → ℝ) (γ : ℝ) : ℝ :=
  (dotR σ (epsVec π σ γ) / norm2 (epsVec π σ γ)) ^ 2

/-- `γ_min = min_{k : π_k > 0} π_k/σ_k` (as an infimum over the nonempty set of such ratios). -/
def gammaMin {n : ℕ} (π σ : Fin n → ℝ) : ℝ :=
  sInf ((fun k => π k / σ k) '' {k | 0 < π k})

/-- `γ_max = max_k π_k/σ_k`. -/
def gammaMax {n : ℕ} (π σ : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun k => π k / σ k)

/-- `ε = ε^p_{π→σ}`: `ε = ε(γ̄)` for some `γ̄ ∈ [γ_min, γ_max]` with `p(γ̄) = p`. -/
def IsWaterFill {n : ℕ} (π σ : Fin n → ℝ) (p : ℝ) (ε : Fin n → ℝ) : Prop :=
  ∃ γ, gammaMin π σ ≤ γ ∧ γ ≤ gammaMax π σ ∧ pOf π σ γ = p ∧ ε = epsVec π σ γ

end

end QCertBench.QREJSAMP
