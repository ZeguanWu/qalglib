import Mathlib

/-!
# BOUCHET: recognizing local Clifford equivalence of graph states, the binary picture (model)

Item `BOUCHET` (`items/BOUCHET/ITEM.md`), library block `bouchet` (family GRAPHSTATE, optional). This
file only defines; `QCertBench.BOUCHET.Statement` states the claims. Both files are frozen. Only
Mathlib is used.

## Sources

* M. Van den Nest, J. Dehaene, B. De Moor, arXiv:quant-ph/0405023**v2** (library source `VDD04b`),
  pp. 1–3: the generator matrix `S = [θ; I]`, `P`, the binary local Clifford matrices `Q`, Eqs.
  (2)–(5) and Lemma 1.
* M. Hein et al., arXiv:quant-ph/0602096**v1** (library source `HDERVB06`), §2.2.4, Eqs. (59)–(65),
  pp. 25–26.

## Model (each point is a reading choice in `ITEM.md`)

* A graph is Mathlib's `SimpleGraph V` on a finite vertex type, and `θ = G.adjMatrix (ZMod 2)` is its
  adjacency matrix over `𝔽₂ = ZMod 2` (as in item LOCALCOMP). The binary vectors of length `2n` are
  indexed by `V ⊕ V`.
* `pMat V = P = [[0, I], [I, 0]]`; `genMat θ = S = [θ; I]`, VDD04b's `2n × n` generator matrix,
  whose columns span the binary stabilizer space; `hdGen Γ = (I|Γ)`, HDERVB06's `N × 2N` generator
  matrix `(X|Z)` of a graph state.
* `qMat a b c d = Q = [[A, B], [C, D]]` with the diagonal blocks `A = diag(a)`, …, `D = diag(d)`;
  `qFactor a b c d i = Q⁽ⁱ⁾ = [[aᵢ, bᵢ], [cᵢ, dᵢ]]`.
* `Constraint a b c d` is Eq. (5), `aᵢdᵢ + bᵢcᵢ = 1` for every `i`; `Eq4 θ θ' a b c d` is the linear
  system (4) as printed.
* The `4n` unknowns form `Unk V = (V → 𝔽₂)⁴`, ordered `(a, b, c, d)`; `solSet θ θ'` is the set of
  solutions of (4), VDD04b's `𝒱`, and `Good x` says that `x` satisfies the constraints (5).
-/

namespace QCertBench.BOUCHET

open Matrix

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `P = [[0, I], [I, 0]]`, the matrix of the symplectic form `⟨u, v⟩ = uᵀPv` on `𝔽₂^{2n}`. -/
def pMat (V : Type u) [Fintype V] [DecidableEq V] : Matrix (V ⊕ V) (V ⊕ V) (ZMod 2) :=
  fromBlocks 0 1 1 0

/-- VDD04b's generator matrix `S = [θ; I]` of the graph state with adjacency matrix `θ`. -/
def genMat (θ : Matrix V V (ZMod 2)) : Matrix (V ⊕ V) V (ZMod 2) :=
  fromRows θ 1

/-- HDERVB06's generator matrix `(X|Z) = (I|Γ)` of the graph state with adjacency matrix `Γ`. -/
def hdGen (Γ : Matrix V V (ZMod 2)) : Matrix V (V ⊕ V) (ZMod 2) :=
  fromCols 1 Γ

/-- `Q = [[A, B], [C, D]]` with diagonal blocks `A = diag(a)`, `B = diag(b)`, `C = diag(c)`,
`D = diag(d)`. -/
def qMat (a b c d : V → ZMod 2) : Matrix (V ⊕ V) (V ⊕ V) (ZMod 2) :=
  fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d)

/-- The `i`-th `2 × 2` factor `Q⁽ⁱ⁾ = [[aᵢ, bᵢ], [cᵢ, dᵢ]]`. -/
def qFactor (a b c d : V → ZMod 2) (i : V) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![a i, b i; c i, d i]

/-- Eq. (5): `aᵢdᵢ + bᵢcᵢ = 1` for every `i` (HDERVB06: `AD + BC = I`). -/
def Constraint (a b c d : V → ZMod 2) : Prop :=
  ∀ i, a i * d i + b i * c i = 1

/-- Eq. (4) as printed: `(∑ᵢ θᵢⱼθ'ᵢₖcᵢ) + θⱼₖaₖ + θ'ⱼₖdⱼ + δⱼₖbⱼ = 0` for all `j, k`. -/
def Eq4 (θ θ' : Matrix V V (ZMod 2)) (a b c d : V → ZMod 2) : Prop :=
  ∀ j k, (∑ i, θ i j * θ' i k * c i) + θ j k * a k + θ' j k * d j + (if j = k then b j else 0) = 0

/-- The `4n` unknowns `(a, b, c, d)`. -/
abbrev Unk (V : Type u) : Type u := (V → ZMod 2) × (V → ZMod 2) × (V → ZMod 2) × (V → ZMod 2)

/-- VDD04b's `𝒱`: the solutions of the linear equations (4), without the constraints. -/
def solSet (θ θ' : Matrix V V (ZMod 2)) : Set (Unk V) :=
  {x | Eq4 θ θ' x.1 x.2.1 x.2.2.1 x.2.2.2}

/-- `x` satisfies the constraints (5). -/
def Good (x : Unk V) : Prop :=
  Constraint x.1 x.2.1 x.2.2.1 x.2.2.2

end QCertBench.BOUCHET
