import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# CTQWSEARCH: spatial search by continuous-time quantum walk, the complete graph (statement)

Item `CTQWSEARCH` (`items/CTQWSEARCH/ITEM.md`), library block `ctqwsearch` (family WALK).
This file defines and states; it proves nothing. `QCertBench.CTQWSEARCH.Main` proves
`statement : Statement V`.

## Source

**CG04**: A. M. Childs, J. Goldstone, *Spatial search by quantum walk*, arXiv:quant-ph/0306054v2,
§§II–III.A (pp. 2–3), checked on the rendered pages (2026-11-10).
* §II: for a graph `G` with `N` vertices, adjacency matrix `A` (2) and degree matrix `D`, the
  Laplacian is `L = A − D`; the walk Hamiltonian is `−γL` (footnote 2: the sign makes it positive
  semidefinite); the oracle Hamiltonian is `H_w = −|w⟩⟨w|` (5); the search Hamiltonian is
  `H = −γL + H_w = −γL − |w⟩⟨w|` (7); the walk starts in `|s⟩ = N^{-1/2} Σ_j |j⟩` (8), runs for time
  `T`, and succeeds with probability `|⟨w|ψ(T)⟩|²`. "Regardless of the graph, `|s⟩` is the ground
  state of the Laplacian, with `L|s⟩ = 0`" (p. 3).
* §III.A, the complete graph: "`L + NI = N|s⟩⟨s|`" (9), so one considers `H = −γN|s⟩⟨s| − |w⟩⟨w|`
  (10). "At `γN = 1`, for `N` large, the eigenstates are `(|w⟩ ± |s⟩)/√2` (up to terms of order
  `N^{-1/2}`), with a gap of `2/√N`. Thus the walk rotates the state from `|s⟩` to `|w⟩` in time
  `π√N/2`."

## Statement (each point is a reading choice in `ITEM.md`)

* Vertices form a finite type `V`, `N = |V|`; a graph is Mathlib's `SimpleGraph V` (undirected, no
  loops). `laplacian G` is CG04's `L = A − D` (Mathlib's `lapMatrix` is `D − A = −L`). States are
  vectors `V → ℂ`; `⟨u|v⟩` is `star u ⬝ᵥ v`. Units are CG04's: `ħ = 1` and the oracle coefficient 1
  (footnote 3). `e^{−iHt}` is Mathlib's matrix exponential of `−itH`.
* `GroundState`: for every finite simple graph, `−L` is positive semidefinite and `L|s⟩ = 0`.
* `Eq9`, `Eq10`: on the complete graph, (9); and for every real `γ`, the Hamiltonian (7) is (10)
  plus `γN·I`.
* `CriticalSpectrum`: at `γN = 1` and `N ≥ 2`, `|w⟩ ± |s⟩` are eigenvectors with energies `∓1/√N`
  (the gap `2/√N`), every eigenvalue of `H` is `−1/√N`, `1/√N` or `1` (so they are the ground and first
  excited states), and `‖|w⟩ ± |s⟩‖² = 2(1 ± 1/√N)` (so normalized they are `(|w⟩ ± |s⟩)/√2` up to
  terms of order `N^{-1/2}`).
* `Rotation`: at `γN = 1`, `e^{−iHT}|s⟩ = i|w⟩` for `T = π√N/2`, so the success probability
  `|⟨w|e^{−iHT}|s⟩|²` is 1.
* Not stated: the hypercube (§III.B), which CG04 takes from FGGS00 §4.2 and CDFGGL02 App. B; the
  lattices (§IV), whose claims rest on approximations; the qualitative remarks of §III.A.
-/

namespace QCertBench.CTQWSEARCH

open Matrix
-- `PosSemidef` over `ℂ` uses Mathlib's partial order on `ℂ` (`z ≤ w` iff `w − z` is a nonnegative real).
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- CG04 (2) and the line after it: the Laplacian `L = A − D` of a simple graph. -/
def laplacian (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℂ :=
  G.adjMatrix ℂ - G.degMatrix ℂ

variable (V) in
/-- CG04 (8): the uniform superposition `|s⟩ = N^{-1/2} Σ_j |j⟩`, `N = |V|`. -/
noncomputable def uniform : V → ℂ :=
  fun _ => (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ)

/-- The basis state `|w⟩`. -/
def ket (w : V) : V → ℂ :=
  Pi.single w 1

/-- CG04 (5): the oracle Hamiltonian `H_w = −|w⟩⟨w|`. -/
def oracleH (w : V) : Matrix V V ℂ :=
  -Matrix.single w w 1

/-- CG04 (7): the search Hamiltonian `H = −γL + H_w = −γL − |w⟩⟨w|`. -/
def searchH (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (w : V) : Matrix V V ℂ :=
  -((γ : ℂ) • laplacian G) + oracleH w

/-- The evolution `e^{−iHt}` (CG04 (4), `ħ = 1`). -/
noncomputable def evol (H : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

/-- The success amplitude `⟨w|e^{−iHt}|s⟩` (CG04 (18)). -/
noncomputable def amplitude (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) (w : V) (t : ℝ) : ℂ :=
  (evol (searchH G γ w) t *ᵥ uniform V) w

variable (V) in
/-- The critical coupling of the complete graph, `γ = 1/N` (CG04 §III.A, "`γN = 1`"). -/
noncomputable def gammaC : ℝ :=
  1 / (Fintype.card V : ℝ)

variable (V) in
/-- `1/√N`. -/
noncomputable def invSqrtN : ℝ :=
  (Real.sqrt (Fintype.card V))⁻¹

variable (V) in
/-- CG04 pp. 2–3: for every finite simple graph, `−L` is positive semidefinite (footnote 2) and
`L|s⟩ = 0`, so `|s⟩` is a ground state of the walk Hamiltonian `−L`. -/
def GroundState : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (-laplacian G).PosSemidef ∧ laplacian G *ᵥ uniform V = 0

variable (V) in
/-- CG04 (9): on the complete graph, `L + NI = N|s⟩⟨s|`, and `N|s⟩⟨s|` is the all-ones matrix. -/
def Eq9 : Prop :=
  laplacian (⊤ : SimpleGraph V) + (Fintype.card V : ℂ) • (1 : Matrix V V ℂ) =
      (Fintype.card V : ℂ) • vecMulVec (uniform V) (star (uniform V)) ∧
    (Fintype.card V : ℂ) • vecMulVec (uniform V) (star (uniform V)) = Matrix.of fun _ _ => 1

variable (V) in
/-- CG04 (10): on the complete graph, for every real `γ`, the Hamiltonian (7) is
`−γN|s⟩⟨s| − |w⟩⟨w|` plus `γN·I`. -/
def Eq10 : Prop :=
  ∀ (γ : ℝ) (w : V),
    searchH (⊤ : SimpleGraph V) γ w =
      -((((γ * Fintype.card V : ℝ)) : ℂ) • vecMulVec (uniform V) (star (uniform V))) -
          Matrix.single w w 1 + (((γ * Fintype.card V : ℝ)) : ℂ) • (1 : Matrix V V ℂ)

variable (V) in
/-- CG04 §III.A (p. 3): at `γN = 1` and `N ≥ 2`, `|w⟩ + |s⟩` and `|w⟩ − |s⟩` are eigenvectors of `H`
with energies `−1/√N` and `1/√N` (a gap of `2/√N`); every eigenvalue of `H` is `−1/√N`, `1/√N` or `1`,
so these are the ground and first excited states; and `‖|w⟩ ± |s⟩‖² = 2(1 ± 1/√N)`. -/
def CriticalSpectrum : Prop :=
  2 ≤ Fintype.card V → ∀ w : V,
    searchH (⊤ : SimpleGraph V) (gammaC V) w *ᵥ (ket w + uniform V) =
        ((-invSqrtN V : ℝ) : ℂ) • (ket w + uniform V) ∧
      searchH (⊤ : SimpleGraph V) (gammaC V) w *ᵥ (ket w - uniform V) =
        ((invSqrtN V : ℝ) : ℂ) • (ket w - uniform V) ∧
      ket w + uniform V ≠ 0 ∧ ket w - uniform V ≠ 0 ∧
      (∀ (μ : ℂ) (v : V → ℂ), v ≠ 0 → searchH (⊤ : SimpleGraph V) (gammaC V) w *ᵥ v = μ • v →
        μ = ((-invSqrtN V : ℝ) : ℂ) ∨ μ = ((invSqrtN V : ℝ) : ℂ) ∨ μ = 1) ∧
      star (ket w + uniform V) ⬝ᵥ (ket w + uniform V) = ((2 * (1 + invSqrtN V) : ℝ) : ℂ) ∧
      star (ket w - uniform V) ⬝ᵥ (ket w - uniform V) = ((2 * (1 - invSqrtN V) : ℝ) : ℂ)

variable (V) in
/-- CG04 §III.A (p. 3): "the walk rotates the state from `|s⟩` to `|w⟩` in time `π√N/2`": at
`γN = 1`, `e^{−iHT}|s⟩ = i|w⟩` for `T = π√N/2`, and the success probability `|⟨w|e^{−iHT}|s⟩|²` is 1. -/
def Rotation : Prop :=
  ∀ w : V,
    evol (searchH (⊤ : SimpleGraph V) (gammaC V) w) (Real.pi * Real.sqrt (Fintype.card V) / 2) *ᵥ
          uniform V = Complex.I • ket w ∧
      Complex.normSq
          (amplitude (⊤ : SimpleGraph V) (gammaC V) w (Real.pi * Real.sqrt (Fintype.card V) / 2)) = 1

variable (V) in
/-- The item's statement: CG04 §§II–III.A for the complete graph. -/
def Statement : Prop :=
  GroundState V ∧ Eq9 V ∧ Eq10 V ∧ CriticalSpectrum V ∧ Rotation V

end QCertBench.CTQWSEARCH
