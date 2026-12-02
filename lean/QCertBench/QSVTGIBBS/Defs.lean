import QCertBench.QEVT.Statement
import QCertBench.APPROXEXP.Statement
import QCertBench.FPAA.Statement
import QCertBench.DENSITY.Model
import QCertBench.PWGIBBS.Statement

/-!
# QSVTGIBBS: Gibbs sampling by eigenvalue transformation (definitions)

Item `QSVTGIBBS` (`items/QSVTGIBBS/ITEM.md`), library block `qsvtgibbs`, the target of family GIBBS.
This file only defines; `QCertBench.QSVTGIBBS.Statement` states the claims.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond*,
arXiv:1806.01838v1 (library source `GSLW`), §5.3, p. 59, the Gibbs-sampling paragraph, checked on a
rendered page and a 220 dpi crop (2026-11-10):
* "If one first prepares a maximally entangled state on two registers and applies the map
  `e^{−β(H+I)/2}` on the first register, then one gets a subnormalized Gibbs state `e^{β(H+I)}` on the
  first register. Then, using (fixed-point) amplitude amplification one gets a purification of a
  Gibbs-state." (The printed `e^{β(H+I)}` lacks the minus sign and the `1/n`: issue QG-1.)
* "An `ε`-approximation of the map `e^{−β(H+I)/2}` can be implemented using Theorem 56 and Corollary 64
  with query complexity `O(√β log(1/ε))`, and it suffices to use `O(√(n/𝒵))` amplitude amplification
  steps in order to prepare the Gibbs-state with constant success probability, where `n` is dimension
  of `H` and `𝒵 := Tr[e^{−β(H+I)}]` is the partition function."

## Model (each point is a reading choice in `ITEM.md`)

* **Registers.** `H` acts on `s` qubits (`n = 2^s`); the second register of the maximally entangled
  state has `s` qubits too. Theorem 56's circuit (item QEVT) acts on `1 + (1 + a)` ancillas and the
  system; amplitude amplification (item FPAA) acts on ancillas, system and second register,
  `1 + (1 + a) + s + s` qubits, plus FPAA's flag qubit.
* **The maximally entangled state** `n^{−1/2} ∑_x |x⟩|x⟩` is `bell s`; `|0⟩` on the ancillas followed
  by a state `χ` of system and second register is `lift m s χ`.
* **The map** `e^{−β(H+I)/2}` is `gibbsMap H β` (Mathlib's `NormedSpace.exp`), `e^{−β(H+I)}` is
  `shiftedBoltz H β`, and `𝒵 = Tr e^{−β(H+I)}` is `partZ H β`. The Gibbs state `e^{−βH}/Tr e^{−βH}` is
  item PWGIBBS's `gibbs` (the shift by `I` cancels).
* **The good subspace** of amplitude amplification is `goodSub m s`: the ancillas in `|0⟩`.
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- The maximally entangled state `n^{−1/2} ∑_x |x⟩|x⟩` on two `s`-qubit registers, `n = 2^s`. -/
def bell (s : ℕ) : State (s + s) :=
  ((Real.sqrt (2 ^ s : ℝ))⁻¹ : ℂ) • ∑ x : Qubits s, tensor (ket x) (ket x)

/-- The map `e^{−β(H+I)/2}`. -/
def gibbsMap {s : ℕ} (H : Op s) (β : ℝ) : Op s :=
  NormedSpace.exp ((-(β / 2 : ℝ) : ℂ) • (H + 1))

/-- `e^{−β(H+I)}`. -/
def shiftedBoltz {s : ℕ} (H : Op s) (β : ℝ) : Op s :=
  NormedSpace.exp ((-(β : ℝ) : ℂ) • (H + 1))

/-- The partition function `𝒵 = Tr e^{−β(H+I)}` (its real part). -/
def partZ {s : ℕ} (H : Op s) (β : ℝ) : ℝ :=
  (trace (shiftedBoltz H β)).re

/-- `(e^{−β(H+I)/2} ⊗ I)` applied to the maximally entangled state. -/
def ideal {s : ℕ} (H : Op s) (β : ℝ) : State (s + s) :=
  act (DENSITY.kron (gibbsMap H β) 1) (bell s)

/-- A vector divided by its norm. -/
def normalize {n : ℕ} (v : State n) : State n :=
  ((‖v‖ : ℂ)⁻¹) • v

/-- The labels of the first `m` wires (the ancillas) of an `(m + s + s)`-qubit register. -/
def anc (m s : ℕ) (z : Qubits (m + s + s)) : Qubits m :=
  fun i => z (Fin.castAdd s (Fin.castAdd s i))

/-- The labels of the last `s + s` wires (system and second register). -/
def sysRef (m s : ℕ) (z : Qubits (m + s + s)) : Qubits (s + s) :=
  Fin.append (fun j => z (Fin.castAdd s (Fin.natAdd m j))) (fun j => z (Fin.natAdd (m + s) j))

/-- `|0⟩` on the `m` ancillas, followed by the state `χ` of system and second register. -/
def lift (m s : ℕ) (χ : State (s + s)) : State (m + s + s) :=
  WithLp.toLp 2 fun z => if anc m s z = 0 then χ (sysRef m s z) else 0

/-- The good subspace: the `m` ancillas in `|0⟩`. -/
def goodSub (m s : ℕ) : Submodule ℂ (State (m + s + s)) where
  carrier := {v | ∀ z, anc m s z ≠ 0 → v z = 0}
  add_mem' {v w} hv hw z hz := by
    show v z + w z = 0
    rw [hv z hz, hw z hz, add_zero]
  zero_mem' z _ := rfl
  smul_mem' c v hv z hz := by
    show c * v z = 0
    rw [hv z hz, mul_zero]

end

end QCertBench.QSVTGIBBS
