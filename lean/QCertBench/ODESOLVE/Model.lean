import QCertBench.AA.Query
import QCertBench.ODETAYLORLS.Defs

/-!
# ODESOLVE: the quantum ODE algorithm of Berry–Childs–Ostrander–Wang (definitions)

Item `ODESOLVE` (`items/ODESOLVE/ITEM.md`), library block `odesolve` (family ODE). This file only
defines; `QCertBench.ODESOLVE.Statement` states the item's claims. Every definition below is part of
the frozen statement. The linear system itself (`cMat`, `rhs`, `sol`, `blk`, `odeSol`, `gRatio`,
`finalProb`) is item ODETAYLORLS's (`QCertBench.ODETAYLORLS.Defs`, accepted), and the query model
(`Program`, `Access`, `calls`, `queries`, `run`) is item AA's (`QCertBench.Query`, accepted).

## Source

D. W. Berry, A. M. Childs, A. Ostrander, G. Wang, *Quantum algorithm for linear differential
equations with exponentially improved dependence on precision*, arXiv:1701.03684v2 (`BCOW17`):
§6 (Lemma 8, Eqs. (106)–(109)), §7 (Theorem 9, Eqs. (110)–(128)), Appendix B (Lemmas 13–15).
Formulas checked against rendered pages (pp. 13–16, 19–20) on 2026-11-13.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Normalized vectors.** BCOW17 p. 13: "We write `|ψ̃⟩` to denote the normalized version of `|ψ⟩`,
  i.e., `|ψ̃⟩ := |ψ⟩/‖|ψ⟩‖`" (`nrm`; it is `0` at `0`, where the source's quotient is undefined).
* **The state-preparation oracles of Lemma 8** (`IsPrepOracle`): `O_x` is a unitary on a control
  qubit and the system register that maps `|1⟩|φ⟩ ↦ |1⟩|φ⟩` for every `|φ⟩` and `|0⟩|0⟩ ↦ |0⟩|x̃_in⟩`;
  `O_b` the same with the roles of `|0⟩` and `|1⟩` exchanged and `b̃` for `x̃_in`. The prepared state is
  any unit vector `u` with `v = ‖v‖u`, which is `ṽ` when `v ≠ 0` and any unit vector when `v = 0`.
  The system register is `n` qubits (`N = 2ⁿ`).
* **The state (106) on qubits** (`rhsQ`): `|0⟩|x_in⟩ + h Σ_{i<m} |i(k+1)+1⟩|b⟩`, the first register
  on `r` qubits holding the block label `l` as the integer `toNat` of item CIRCUIT (first wire most
  significant), the system register on the next `n` qubits. It is ODETAYLORLS's `rhs` with the labels
  written in binary.
* **Two-part states** of Lemmas 14–15 (`twoBlock`): `α|0⟩|ψ₀⟩ + √(1−α²)|1⟩|ψ₁⟩`, as the pair
  `(αψ₀, √(1−α²)ψ₁)` in `E ⊕ E` with the `L²` norm (`ℂ² ⊗ E ≅ E ⊕ E`).
* **The parameters of Theorem 9** (p. 14, Eqs. (113)–(114)), computed from public data only:
  the number of time steps `m = p = max(1, ⌈TΛ⌉)` for a known bound `Λ ≥ ‖A‖` (`mSteps`; the source's
  `⌈T‖A‖⌉`, which is `0` at `A = 0`), the step `h = T/m`, the precision `δ = ε/(25√m ḡ)` for a known
  bound `ḡ ≥ g` (`deltaP`), `Ω = 70ḡκ̄m^{3/2}(‖x_in‖ + T‖b‖)/(εν)` for known bounds `κ̄ ≥ κ_V` and
  `ν ≤ ‖x(T)‖` (`omegaP`), and the truncation order `k = ⌊2 log Ω / log log Ω⌋` with the natural
  logarithm (`kOrder`).
-/

namespace QCertBench.ODESOLVE

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- **The normalized vector** `ṽ = v/‖v‖` (BCOW17 p. 13), `0` when `v = 0`. -/
def nrm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) : E :=
  ((‖v‖ : ℂ)⁻¹) • v

variable {n : ℕ}

/-- **A state-preparation oracle of Lemma 8** (p. 13) for the vector `v`: a unitary `O` on a control
qubit (the first wire) and an `n`-qubit system register that maps `|off⟩|φ⟩ ↦ |off⟩|φ⟩` for every
`|φ⟩` and `|on⟩|0⟩ ↦ |on⟩|u⟩` for a unit vector `u` with `v = ‖v‖u`. Lemma 8's `O_x` is
`IsPrepOracle 0 1 O_x x_in` and its `O_b` is `IsPrepOracle 1 0 O_b b`. -/
def IsPrepOracle (on off : Fin 2) (O : Op (1 + n)) (v : State n) : Prop :=
  O ∈ unitaryGroup (Qubits (1 + n)) ℂ ∧
    (∀ φ : State n, act O (tensor (ket fun _ => off) φ) = tensor (ket fun _ => off) φ) ∧
    ∃ u : State n, ‖u‖ = 1 ∧ v = (‖v‖ : ℂ) • u ∧
      act O (tensor (ket fun _ => on) (ket fun _ => 0)) = tensor (ket fun _ => on) u

/-- **The vector (106)** (p. 13) on `r + n` qubits: `|0⟩|x_in⟩ + h Σ_{i=0}^{m-1} |i(k+1)+1⟩|b⟩`, the
block label `l` of the first register written in binary on the first `r` wires (`toNat`). -/
def rhsQ (r m k : ℕ) (h : ℝ) (xin b : State n) : State (r + n) :=
  WithLp.toLp 2 fun z =>
    (if toNat (fun i => z (Fin.castAdd n i)) = 0 then xin (fun j => z (Fin.natAdd r j)) else 0) +
      (h : ℂ) * ∑ i ∈ Finset.range m,
        (if toNat (fun i => z (Fin.castAdd n i)) = i * (k + 1) + 1 then
          b (fun j => z (Fin.natAdd r j)) else 0)

/-- **`α|0⟩|ψ₀⟩ + √(1−α²)|1⟩|ψ₁⟩`** (Lemmas 14–15, p. 20) as the pair `(αψ₀, √(1−α²)ψ₁)` in `E ⊕ E`
with the `L²` norm. -/
def twoBlock {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (α : ℝ) (ψ₀ ψ₁ : E) :
    WithLp 2 (E × E) :=
  WithLp.toLp 2 ((α : ℂ) • ψ₀, (√(1 - α ^ 2) : ℂ) • ψ₁)

/-- **The number of time steps** `m = p = max(1, ⌈TΛ⌉)` of Theorem 9 (p. 14), for a known bound
`Λ ≥ ‖A‖`; the step is `h = T/m`. -/
def mSteps (T Λ : ℝ) : ℕ :=
  max 1 ⌈T * Λ⌉₊

/-- **The precision of the linear-system solution** `δ = ε/(25√m ḡ)` of Theorem 9 (p. 14), for a known
bound `ḡ ≥ g`. -/
def deltaP (ε gb : ℝ) (m : ℕ) : ℝ :=
  ε / (25 * √(m : ℝ) * gb)

/-- **`Ω = 70ḡκ̄m^{3/2}(‖x_in‖ + T‖b‖)/(εν)`** of Theorem 9 (Eq. (114)), for known bounds `ḡ ≥ g`,
`κ̄ ≥ κ_V`, `ν ≤ ‖x(T)‖`, and the known norms `ax = ‖x_in‖`, `ab = ‖b‖`. -/
def omegaP (gb κb : ℝ) (m : ℕ) (T ax ab ε ν : ℝ) : ℝ :=
  70 * gb * κb * ((m : ℝ) * √(m : ℝ)) * (ax + T * ab) / (ε * ν)

/-- **The truncation order** `k = ⌊2 log Ω / log(log Ω)⌋` of Theorem 9 (Eq. (113)), with the natural
logarithm. -/
def kOrder (Ω : ℝ) : ℕ :=
  ⌊2 * Real.log Ω / Real.log (Real.log Ω)⌋₊

end

end QCertBench.ODESOLVE
