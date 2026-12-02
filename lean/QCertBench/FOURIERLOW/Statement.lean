import Mathlib

/-!
# FOURIERLOW: low-weight Fourier approximation (statement)

Item `FOURIERLOW` (`items/FOURIERLOW/ITEM.md`), library block `fourierlow`. This file states; it proves
nothing. `QCertBench.FOURIERLOW.Main` states `statement : Statement`, which step 3 proves.

## The source

J. van Apeldoorn, A. Gilyén, S. Gribling, R. de Wolf, *Quantum SDP-solvers: better upper and lower
bounds*, arXiv:1705.01843v4 (`AGGW17`), **Lemma 37**, p. 48, with its proof, pp. 48–50 (App. B.1).
A. Gilyén, Y. Su, G. H. Low, N. Wiebe, arXiv:1806.01838v1 (`GSLW`), Lemma 65, p. 54, quotes it without
proof and prints the same formulas.

"Let `δ, ε ∈ (0, 1)` and `f : ℝ → ℂ` s.t. `|f(x) − ∑_{k=0}^K a_k x^k| ≤ ε/4` for all
`x ∈ [−1 + δ, 1 − δ]`. Then `∃ c ∈ ℂ^{2M+1}` such that `|f(x) − ∑_{m=−M}^M c_m e^{iπm x/2}| ≤ ε` for all
`x ∈ [−1 + δ, 1 − δ]`, where `M = max(2⌈ln(4‖a‖₁/ε) 1/δ⌉, 0)` and `‖c‖₁ ≤ ‖a‖₁`."

## Model (each point is a reading choice in `ITEM.md`)

* `f : ℝ → ℂ` is any function, with no regularity, as printed (R2). Only its values on the interval
  matter.
* `K` is any natural number and `a` any complex coefficients, read on `0, …, K` (`a : ℕ → ℂ`) (R3). The
  source does not print the type of `a`; real `a` is a special case.
* `‖a‖₁ = ∑_{k=0}^K |a_k|` is `weight` and `‖c‖₁ = ∑_{m=−M}^M |c_m|` is `coeffWeight` (R4). The proof
  prints the first of these (p. 50).
* `M` is `degree (weight K a) ε δ`: the printed formula, with Mathlib's `Real.log` and `Int.ceil` (R5).
  It depends on `K` and `a` only through `‖a‖₁`, in its type. At `‖a‖₁ = 0` the printed `ln 0` has no
  value; Mathlib's `Real.log 0 = 0` gives `M = 0`, which is the proof's own choice there. `M` is
  the formula's value in every case, also for `ε/4 < ‖a‖₁ < ε/2`, where the proof's "`M = 0`" differs
  from the printed formula (R6).
* `c ∈ ℂ^{2M+1}` is `c : ℤ → ℂ`, read only on `{−M, …, M}`, which has `2M + 1` elements (`Sanity`) (R7).
* The order of choice is the source's: `δ, ε`, then `K, a, f`, then `c` (R8). The bound on `‖c‖₁` has no
  factor depending on `K`.

The running time "`c` can be efficiently calculated … in time `poly(K, M, log(1/ε))`" is **excluded**
(rule 5, issue FOURIERLOW-1): the proof only says "it is easy to see", and for "(an `ε`-approximation
of) `c`", which is not the printed `c` (R9).
-/

namespace QCertBench.FOURIERLOW

open Finset

noncomputable section

/-- `‖a‖₁ = ∑_{k=0}^K |a_k|`: the 1-norm of the polynomial's coefficients (`AGGW17` p. 50). -/
def weight (K : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ k ∈ range (K + 1), ‖a k‖

/-- `∑_{k=0}^K a_k x^k` at a real point `x`. -/
def polySum (K : ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ range (K + 1), a k * (x : ℂ) ^ k

/-- `max(2⌈ln(4A/ε) 1/δ⌉, 0)` as an integer: `AGGW17` Lemma 37, `GSLW` Lemma 65, with `A` for `‖a‖₁`. -/
def degreeInt (A ε δ : ℝ) : ℤ :=
  max (2 * ⌈Real.log (4 * A / ε) * (1 / δ)⌉) 0

/-- The same number `M` as a natural number. `Sanity.degree_cast` restates it as the printed `max`. -/
def degree (A ε δ : ℝ) : ℕ :=
  (degreeInt A ε δ).toNat

/-- `∑_{m=−M}^M c_m e^{iπm x/2}` at a real point `x`. -/
def fourierSum (M : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Icc (-(M : ℤ)) M, c m * Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2 * (x : ℂ))

/-- `‖c‖₁ = ∑_{m=−M}^M |c_m|`. -/
def coeffWeight (M : ℕ) (c : ℤ → ℂ) : ℝ :=
  ∑ m ∈ Icc (-(M : ℤ)) M, ‖c m‖

/-- **`AGGW17` (arXiv:1705.01843v4) Lemma 37, `GSLW` (arXiv:1806.01838v1) Lemma 65,** without the running
time (issue FOURIERLOW-1). -/
def Statement : Prop :=
  ∀ δ ε : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 → ε ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (K : ℕ) (a : ℕ → ℂ) (f : ℝ → ℂ),
      (∀ x ∈ Set.Icc (-1 + δ) (1 - δ), ‖f x - polySum K a x‖ ≤ ε / 4) →
      ∃ c : ℤ → ℂ,
        (∀ x ∈ Set.Icc (-1 + δ) (1 - δ),
          ‖f x - fourierSum (degree (weight K a) ε δ) c x‖ ≤ ε) ∧
        coeffWeight (degree (weight K a) ε δ) c ≤ weight K a

end

end QCertBench.FOURIERLOW
