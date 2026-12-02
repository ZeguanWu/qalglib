import QCertBench.TRACEDIST.Model
import QCertBench.FIDELITY.Model
import QCertBench.DENSITY.Model

/-!
# GENTLEMEAS: Winter's fidelity (definitions)

Item `GENTLEMEAS` (`items/GENTLEMEAS/ITEM.md`), library block `gentlemeas`, a target of family `GML`.
This file only defines; it states and proves nothing. `QCertBench.GENTLEMEAS.Statement` states the
item's claims. Later items (block `qunionbound`) may build on this definition, so it is part of the
frozen statement.

## Source

A. Winter, *Coding theorem and strong converse for quantum channels*, IEEE Trans. Inf. Theory 45 (1999)
2481–2485, arXiv:1409.2536v1 (`Win99`), §V, p. 2483 (PDF p. 3), checked against the rendered page on
2026-11-10: "Assume in the following that `ρ` is a pure state, `σ` may be mixed. We want to compare
the trace norm distance `D(ρ, σ) = ½‖ρ − σ‖₁`, and the (pure state) fidelity `F(ρ, σ) = Tr(ρσ)`."

## Model (each point is a reading choice listed in `ITEM.md`)

* `D` is item TRACEDIST's `traceDist`, `½‖ρ − σ‖₁` with TRACEDIST's `traceNorm`: the same convention.
* `winterF ρ σ` is Winter's `F(ρ, σ) = Tr(ρσ)`, as a real number (the real part of the trace; for
  positive semidefinite `ρ, σ` the trace is real and nonnegative). For pure `ρ = |ψ⟩⟨ψ|` it is
  `⟨ψ|σ|ψ⟩`, the square of item FIDELITY's root fidelity `F(ρ, σ) = ‖√ρ√σ‖₁` (the claim
  `FidelityConvention`).
-/

namespace QCertBench.GENTLEMEAS

open Matrix

/-- **Winter's fidelity** (`Win99` §V, p. 2483): `F(ρ, σ) = Tr(ρσ)`, as a real number. For a pure
`ρ` this is the squared root fidelity. -/
noncomputable def winterF {ι : Type*} [Fintype ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (trace (ρ * σ)).re

end QCertBench.GENTLEMEAS
