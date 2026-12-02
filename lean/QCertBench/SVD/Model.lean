import Mathlib

/-!
# SVD: the outer product `|v⟩⟨w|` (definition)

Item `SVD` (`items/SVD/ITEM.md`), library block `svd`. This file only defines; it states and
proves nothing. `QCertBench.SVD.Statement` states the item's claims. Later items that use a
singular value decomposition in the block's form (`dilation`, `uhlmann`, `qsvt`, `pinvstate`,
`szegedyspec`) build on this file, so the definition below is part of the frozen statement.

## Sources

* The block `svd`: "`A = ∑_j σ_j |v_j⟩⟨w_j|` with `σ_j ≥ 0` and orthonormal `{v_j}`, `{w_j}`."
* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Appendix A.5, p. 196:
  "Equivalently, we can write `A = ∑_i σ_i u_i v_i*`."
* A. W. Harrow, A. Hassidim, S. Lloyd, arXiv:0811.3171v3, Appendix A, §4, p. 11:
  "`A = ∑_{j=1}^M λ_j |u_j⟩⟨v_j|`, with `|u_j⟩ ∈ ℂ^M`, `|v_j⟩ ∈ ℂ^N`".

## Model (a reading choice listed in `ITEM.md`)

* **The outer product** (`outer`) of `v ∈ ℂ^m` and `w ∈ ℂ^n` is the `m × n` matrix `|v⟩⟨w| = vw*`
  with entry `(x, y)` equal to `v_x conj(w_y)`, for any finite index types `m` and `n`. For
  `v = w` it is DENSITY's `ketbra` (`Sanity.lean` checks this).
-/

namespace QCertBench.SVD

/-- **The outer product** `|v⟩⟨w| = vw*` (the block; de Wolf A.5 `u_i v_i*`; HHL App. A4
`|u_j⟩⟨v_j|`): the `m × n` matrix with entry `(x, y)` equal to `v_x conj(w_y)`. -/
def outer {m n : Type*} (v : EuclideanSpace ℂ m) (w : EuclideanSpace ℂ n) : Matrix m n ℂ :=
  Matrix.of fun x y => v x * star (w y)

end QCertBench.SVD
