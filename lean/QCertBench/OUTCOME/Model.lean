import QCertBench.HELSTROM.Model

/-!
# OUTCOME: close states give close measurement statistics (definitions)

Item `OUTCOME` (`items/OUTCOME/ITEM.md`), library block `outcome`. This file only defines; it
states and proves nothing. `QCertBench.OUTCOME.Statement` states the item's claims. Later items
(`backtrack`, and the error budgets of amplitude estimation, phase estimation, tomography, direct
fidelity estimation and gradient methods) can build on this file, so the definition below is part
of the frozen statement.

## Sources

* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010 (library source `NC`), §9.1, p. 400, (9.1): "the trace
  distance, defined by the equation: `D(p_x, q_x) ≡ ½ ∑_x |p_x − q_x|`. This quantity is sometimes
  known as the `L1` distance or Kolmogorov distance."
* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`), Ch. 4,
  Exercise 3, p. 35: "The total variation distance between two probability distributions `P` and
  `Q` on the same set, is defined as `d_TVD(P, Q) = ½ ∑_i |P(i) − Q(i)|`."

Formulas checked against rendered PDF pages on 2026-11-07 (NC p. 400; de Wolf p. 35).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The total variation distance** (`tvDist`) of two functions `p, q : α → ℝ` on a finite set `α` is
  `½ ∑_a |p(a) − q(a)|`: NC's classical trace distance (9.1) and de Wolf's `d_TVD`, with the factor
  `½` of both. It is defined for all real functions; the claims apply it to the outcome
  distributions `outcomeProb μ ρ` of item `HELSTROM` (TQI (2.201), `p(a) = ⟨μ(a), ρ⟩`), which
  `HELSTROM`'s claim `Probabilities` shows are probability vectors, and to the vectors `|u_i|²`.
  With this factor, `tvDist` is compared with TRACEDIST's `traceDist ρ σ = ½‖ρ − σ‖₁` (also factor
  `½`). Watrous (`TQI`) writes both sides without the `½`: `‖p − q‖₁` and `‖ρ − σ‖₁`.
* Everything else is reused: measurements (`IsMeasurement`, `IsProjective`), `hsInner` and
  `outcomeProb` from `HELSTROM`; `traceNorm` and `traceDist` from `TRACEDIST`; `IsDensity` and
  `ketbra` from `DENSITY`.
-/

namespace QCertBench.OUTCOME

noncomputable section

/-- **The total variation distance** (NC (9.1); de Wolf Ch. 4 Ex. 3):
`d_TVD(p, q) = D(p, q) = ½ ∑_a |p(a) − q(a)|`. -/
def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ a, |p a - q a|) / 2

end

end QCertBench.OUTCOME
