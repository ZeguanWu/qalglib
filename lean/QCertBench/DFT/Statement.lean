import QCertBench.DFT.Defs
import QCertBench.CIRCUIT.Model

/-!
# DFT: the discrete Fourier transform (statement)

Item `DFT` (`items/DFT/ITEM.md`), library block `dft`. The definitions `root` and `dft` are in
`QCertBench.DFT.Defs`, whose header records the conventions. This file states; it proves nothing.
`QCertBench.DFT.Main` states `statement : Statement`, which step 3 proves.

## Target

R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`), §4.1
(p. 29) and the first sentences of §4.4 (p. 31), with the basis-state form of D. Dervovic et al.,
arXiv:1802.08227v1 (`DHM`), §2.2.2, Eqs. (6)–(7). Formulas were checked against rendered PDF
pages on 2026-10-28.

* `EntryMagnitude`, `TwoIsHadamard`: dW §4.1, "an `N × N` unitary matrix, all of whose entries
  have the same magnitude. For `N = 2`, it's just our familiar Hadamard transform".
* `ColumnsOrthonormal`, `Unitary`: dW §4.1, "This `F_N` is a unitary matrix, because each column
  has norm 1 and any two distinct columns … are orthogonal", with the displayed geometric sum.
* `Inverse`: dW §4.1, "Since `F_N` is unitary and symmetric, the inverse `F_N^{-1} = F_N^*` only
  differs from `F_N` by having minus signs in the exponent of the entries".
* `VectorTransform`: dW §4.1, "`v̂ = F_N v` … Its entries are given by
  `v̂_j = (1/√N) ∑_{k=0}^{N-1} ω_N^{jk} v_k`".
* `QuantumOperation`: dW §4.4, "we can interpret it as a quantum operation, mapping an
  `N`-dimensional vector of amplitudes to another"; DHM (6) `QFT : |x⟩ ↦ (1/√N) ∑_k ω^{x·k} |k⟩`
  and (7) `QFT† : |k⟩ ↦ (1/√N) ∑_x ω^{-k·x} |x⟩`.

## Not stated (see `ITEM.md`, issue DFT-1 and reading R1)

* `F_N²` is the index negation `j ↦ -j mod N`, and `F_N⁴ = I`: the block states both, but
  de Wolf has them only as Exercise 6 (p. 36), without proof, and no other available source
  proves them (AGENTS.md rule 5).
* The `n`-qubit form for `N = 2^n` (dW §4.4, "this will be an `n`-qubit unitary") and the
  product representation (DHM (8)–(10)) belong to the QFT item (blocks `qft`, `product`).
-/

namespace QCertBench.DFT

open Matrix

noncomputable section

/-- **dW §4.1**: "all of whose entries have the same magnitude", namely `1/√N`. -/
def EntryMagnitude : Prop :=
  ∀ (N : ℕ) (j k : Fin N), ‖dft N j k‖ = (Real.sqrt N)⁻¹

/-- **dW §4.1**: "For `N = 2`, it's just our familiar Hadamard transform", `F₂ = H`, with
CIRCUIT's Hadamard matrix `(1/√2) [[1, 1], [1, -1]]`. -/
def TwoIsHadamard : Prop :=
  dft 2 = CIRCUIT.hadamardMat

/-- **dW §4.1**: each column of `F_N` has norm 1 and distinct columns are orthogonal,
`∑_j (F_N)_{jk}^* (F_N)_{jk'} = 1` if `k = k'` and `0` otherwise (the displayed geometric sum). -/
def ColumnsOrthonormal : Prop :=
  ∀ (N : ℕ) (k k' : Fin N),
    ∑ j : Fin N, star (dft N j k) * dft N j k' = if k = k' then 1 else 0

/-- **Block `dft`; dW §4.1**: `F_N` is unitary. -/
def Unitary : Prop :=
  ∀ N : ℕ, dft N ∈ unitaryGroup (Fin N) ℂ

/-- **Block `dft`; dW §4.1**: `F_N` is symmetric, its inverse is `F_N^† = F_N^*`, and the entries of
`F_N^†` are those of `F_N` with a minus sign in the exponent, `(1/√N) ω_N^{-jk}` (also DHM (7)). -/
def Inverse : Prop :=
  ∀ N : ℕ,
    (dft N)ᵀ = dft N ∧
    (dft N)⁻¹ = (dft N)ᴴ ∧
    ∀ j k : Fin N,
      (dft N)ᴴ j k = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * root N ^ (-(((j : ℕ) : ℤ) * ((k : ℕ) : ℤ)))

/-- **dW §4.1**: the Fourier transform `v̂ = F_N v` of a vector has the entries
`v̂_j = (1/√N) ∑_k ω_N^{jk} v_k`. -/
def VectorTransform : Prop :=
  ∀ (N : ℕ) (v : Fin N → ℂ) (j : Fin N),
    (dft N *ᵥ v) j = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ∑ k : Fin N, root N ^ ((j : ℕ) * (k : ℕ)) * v k

/-- **dW §4.4; DHM (6)–(7)**: as a quantum operation on the state space
`EuclideanSpace ℂ (Fin N)`, `F_N` maps the basis state `|j⟩` to `(1/√N) ∑_k ω_N^{jk} |k⟩`, its
adjoint maps `|k⟩` to `(1/√N) ∑_x ω_N^{-kx} |x⟩`, and it preserves norms, so it maps states (unit
vectors) to states. -/
def QuantumOperation : Prop :=
  ∀ N : ℕ,
    (∀ j : Fin N,
      toEuclideanCLM (𝕜 := ℂ) (dft N) (EuclideanSpace.single j 1) =
        ∑ k : Fin N, (((Real.sqrt N : ℝ) : ℂ)⁻¹ * root N ^ ((j : ℕ) * (k : ℕ))) •
          EuclideanSpace.single k (1 : ℂ)) ∧
    (∀ k : Fin N,
      toEuclideanCLM (𝕜 := ℂ) (dft N)ᴴ (EuclideanSpace.single k 1) =
        ∑ x : Fin N, (((Real.sqrt N : ℝ) : ℂ)⁻¹ * root N ^ (-(((k : ℕ) : ℤ) * ((x : ℕ) : ℤ)))) •
          EuclideanSpace.single x (1 : ℂ)) ∧
    ∀ v : EuclideanSpace ℂ (Fin N), ‖toEuclideanCLM (𝕜 := ℂ) (dft N) v‖ = ‖v‖

/-- The statement of item `DFT`. -/
def Statement : Prop :=
  EntryMagnitude ∧ TwoIsHadamard ∧ ColumnsOrthonormal ∧ Unitary ∧ Inverse ∧
  VectorTransform ∧ QuantumOperation

end

end QCertBench.DFT
