import QCertBench.QLSFROMAPPROX.Statement
import QCertBench.WALKCHEB.Statement

/-!
# CKSCHEB: definitions

Item `CKSCHEB` (`items/CKSCHEB/ITEM.md`), library block `ckscheb` (family CKS target). Source: A. M. Childs,
R. Kothari, R. D. Somma, *Quantum algorithm for systems of linear equations with exponentially improved dependence
on precision*, SIAM J. Comput. 46, 1920 (2017), arXiv:1511.02306**v2** (`CKS`), Theorem 4 (p. 4) and §4
(pp. 15–22).

* **The walk on qubits** (p. 18, before (73)). Item WALKCHEB's walk space `ℂ^{2N} ⊗ ℂ^{2N}` has the basis labels
  `WalkIdx ι = (ι ⊕ ι) × (ι ⊕ ι)`. For `ι = Qubits s` it is identified with a register of `t + s` qubits by a
  bijection `e` of basis labels (`embedState`, `embedOp`); the claims hold for every such `e` (R4 in `ITEM.md`).
  `IsTImpl e T U_T` says that the unitary `U_T` implements the isometry `T`: `U_T|0^t⟩|ψ⟩ = T|ψ⟩` ("a unitary
  implementation would map `|0^m⟩|ψ⟩` to `T|ψ⟩`"). `walkBlock` is `U_T† Wⁿ U_T`, the map of (73).
* **The parameters of Theorem 4's proof** (pp. 18–21), with `κd` for `κ` (R6): `b = ⌈(2κd)² log(2κd/(ε/8))⌉`
  (`bPar`, item APPROXINV's `bOf`), the truncation `⌊j₀⌋` with `j₀ = √(b log(4b/(ε/8)))` (`jPar`, APPROXINV's
  `j0`), the `min(⌊j₀⌋ + 1, b)` terms with a positive coefficient (`numTerms`), the coefficients
  `α_j = 4 [Σ_{i=j+1}^{b} binom(2b, b+i)/2^{2b}] / d` (`coeffs`, APPROXINV's `coeffCKS`), the functions
  `T_j(x) = (−1)^j 𝒯_{2j+1}(x/d)` (`chebTerm`), and the unitaries `(−1)^j U_T† W^{2j+1} U_T` (`walkBlocks`).
-/

namespace QCertBench.CKSCHEB

open QCertBench.CIRCUIT Matrix

noncomputable section

variable {s t : ℕ}

/-- A vector of the walk space on the qubit register, through the bijection `e` of basis labels. -/
def embedState (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (φ : WALKCHEB.WalkSpace (Qubits s)) :
    State (t + s) :=
  WithLp.toLp 2 fun z => φ (e z)

/-- An operator on the walk space as an operator on the qubit register, through `e`. -/
def embedOp (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s))
    (M : Matrix (WALKCHEB.WalkIdx (Qubits s)) (WALKCHEB.WalkIdx (Qubits s)) ℂ) : Op (t + s) :=
  M.submatrix e e

/-- **`U_T` implements `T`** (CKS p. 18): `U_T|0^t⟩|ψ⟩ = T|ψ⟩` for every `ψ`, the walk space read through `e`. -/
def IsTImpl (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s))
    (T : Matrix (WALKCHEB.WalkIdx (Qubits s)) (Qubits s) ℂ) (UT : Op (t + s)) : Prop :=
  ∀ ψ : State s, act UT (tensor (ket 0) ψ) = embedState e (QUBITIZATION.mv T ψ)

/-- **The map of (73)**: `U_T† Wⁿ U_T`, with item WALKCHEB's walk `W = S(2TT† − 𝟙)`. -/
def walkBlock (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (UT : Op (t + s)) (d : ℕ) (A : Op s)
    (ν : Qubits s → Fin d → Qubits s) (r : Qubits s → Qubits s → ℂ) (n : ℕ) : Op (t + s) :=
  UTᴴ * embedOp e (WALKCHEB.walkOp d A ν r ^ n) * UT

/-- `b = ⌈(2κd)² log(2κd/(ε/8))⌉` (Lemma 17 at `κd`, with the margins of R6). -/
def bPar (κ : ℝ) (d : ℕ) (ε : ℝ) : ℕ :=
  APPROXINV.bOf (2 * κ * d) (ε / 8)

/-- The truncation `⌊j₀⌋`, `j₀ = √(b log(4b/(ε/8)))` (Lemma 19). -/
def jPar (κ : ℝ) (d : ℕ) (ε : ℝ) : ℕ :=
  ⌊APPROXINV.j0 (bPar κ d ε) (ε / 8)⌋₊

/-- The number of terms: `j ≤ ⌊j₀⌋` with a positive coefficient (`j < b`). -/
def numTerms (κ : ℝ) (d : ℕ) (ε : ℝ) : ℕ :=
  min (jPar κ d ε + 1) (bPar κ d ε)

/-- **The coefficients** `α_j = 4 [Σ_{i=j+1}^{b} binom(2b, b+i)/2^{2b}] / d` of `(1/d) g(A/d)` (88), (92). -/
def coeffs (κ : ℝ) (d : ℕ) (ε : ℝ) : Fin (numTerms κ d ε) → ℝ :=
  fun j => 4 * APPROXINV.coeffCKS (bPar κ d ε) j / d

/-- **The functions** `T_j(x) = (−1)^j 𝒯_{2j+1}(x/d)` (the sign of (88) moved into the term). -/
def chebTerm (d j : ℕ) (x : ℝ) : ℂ :=
  (((-1) ^ j * (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval (x / d) : ℝ) : ℂ)

/-- **The unitaries of Lemma 7's SELECT**: `(−1)^j U_T† W^{2j+1} U_T`. -/
def walkBlocks (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (UT : Op (t + s)) (d : ℕ) (A : Op s)
    (ν : Qubits s → Fin d → Qubits s) (r : Qubits s → Qubits s → ℂ) (κ ε : ℝ) :
    Fin (numTerms κ d ε) → Op (t + s) :=
  fun j => ((-1 : ℂ) ^ (j : ℕ)) • walkBlock e UT d A ν r (2 * j + 1)

end

end QCertBench.CKSCHEB
