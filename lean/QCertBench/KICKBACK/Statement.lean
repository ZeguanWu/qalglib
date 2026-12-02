import QCertBench.CIRCUIT.Model

/-!
# KICKBACK: phase kickback (statement)

Item `KICKBACK` (`items/KICKBACK/ITEM.md`), library block `kickback`, which uses block `circuit`.
The registers, states, gates and the controlled version `controlled U` are those of the shared
model `QCertBench.CIRCUIT.Model` (item `CIRCUIT`, accepted 2026-10-28); nothing there is
redefined. This file adds two definitions, `condOp` and `ketMinus`, and states the item's claims.
It proves nothing. `QCertBench.KICKBACK.Main` states `statement : Statement`, which step 3 proves.

## Sources

* R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, *Quantum algorithms revisited*,
  arXiv:quant-ph/9708016v1 (library source `CEMM`): §1, Eq. (1.2) and Fig. 2 (the eigenvalue
  "kicked back" onto the control qubit); §2, Eqs. (2.1)–(2.3) (the `f`-controlled-NOT on
  `|0⟩ - |1⟩`); §5 (an eigenvector of a unitary `U`, controlled powers of `U`); §7, Eqs. (7.1)–(7.2)
  (a unitary `U_x` for every control label `x`, with a common eigenvector) and the conditional
  `U_{f(j)}` with eigenstate `|0⟩ - |1⟩`.
* D. Dervovic et al., *Quantum linear systems algorithms: a primer*, arXiv:1802.08227v1 (library
  source `DHM`): §2.5 (`U^j|ψ⟩ = e^{i2πjφ}|ψ⟩`), §2.6, Eqs. (54)–(56) (phase kickback of a bit
  oracle on `|−⟩`).
* Nielsen–Chuang §5.2 (library source `NC`): not read, no copy available.

Every formula below was checked against rendered pages of the two PDFs on 2026-10-28
(CEMM pp. 3, 4, 5, 10, 14, 15; DHM pp. 17, 19).

## Model (reading choices, listed in `ITEM.md`)

* **Registers.** A control register of `n` qubits on the first `n` wires and a target register of
  `k` qubits on the last `k` wires, joined as in CIRCUIT (`tensor`, `Fin.append`). For one control
  qubit, the controlled operator is CIRCUIT's `controlled U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`.
* **Conditional operator** (CEMM §7: "applying a unitary operator to the auxiliary register
  conditioned upon the value of the first register"): `condOp V = ∑_x |x⟩⟨x| ⊗ V_x` for a family
  `V` indexed by the control labels. For one control qubit and `V_a = U^a` it is `controlled U`
  (claim `CondOpModel`).
* **Phases.** The eigenvalue is written `e^{2πiφ}` with `φ` any real number, as in the block and
  CEMM §7; CEMM (1.2) is stated in its own form `e^{iφ}`.
* **States.** As in CIRCUIT (reading R1), states are vectors of `State n`, and unit norm is not
  assumed: each claim is an identity between vectors that holds for every amplitude.
* **Bit oracles.** An oracle `O_f` is any operator with the basis action (54)
  `|x⟩|q⟩ ↦ |x⟩|q ⊕ f(x)⟩`, universally quantified (AGENTS.md rule 3). Its output is one bit
  (reading of DHM's `f : {0,1}^n → {0,1}^m` with `m = 1`; see `ITEM.md`).
-/

namespace QCertBench.KICKBACK

open QCertBench.CIRCUIT Matrix
open scoped Kronecker

noncomputable section

/-- The conditional operator `∑_x |x⟩⟨x| ⊗ V_x`: it applies `V_x` to the target register (the last
`k` wires) when the control register (the first `n` wires) holds `x` (CEMM §7, Eq. (7.1)). -/
def condOp {n k : ℕ} (V : Qubits n → Op k) : Op (n + k) :=
  reindex (Fin.appendEquiv n k) (Fin.appendEquiv n k) (∑ x, proj x ⊗ₖ V x)

/-- `|−⟩ = (|0⟩ - |1⟩)/√2` (DHM §2.6). -/
def ketMinus : State 1 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] - ket ![1])

/-- **Block `kickback`** (CEMM §1, Eq. (1.2) and Fig. 2; CEMM §5; DHM §2.5–2.6). If
`U|ψ⟩ = e^{2πiφ}|ψ⟩`, then controlled-`U` maps `(α|0⟩ + β|1⟩)|ψ⟩` to
`(α|0⟩ + βe^{2πiφ}|1⟩)|ψ⟩`: the eigenphase moves onto the control qubit and the target is
unchanged. -/
def Kickback : Prop :=
  ∀ (k : ℕ) (U : Op k) (ψ : State k) (φ : ℝ), U ∈ unitaryGroup (Qubits k) ℂ →
    act U ψ = Complex.exp (2 * Real.pi * Complex.I * φ) • ψ →
    ∀ α β : ℂ,
      act (controlled U) (tensor (α • ket ![0] + β • ket ![1]) ψ) =
        tensor (α • ket ![0] + (β * Complex.exp (2 * Real.pi * Complex.I * φ)) • ket ![1]) ψ

/-- **Controlled powers** (DHM §2.5: "`U^j|ψ⟩ = λ^j|ψ⟩ = e^{i2πφj}|ψ⟩`"; CEMM §5: devices that
perform controlled-`U`, controlled-`U^{2^1}`, controlled-`U^{2^2}`, …, and Fig. 6, where each
controlled-`U^{2^j}` leaves `|0⟩ + e^{2πi(2^jφ)}|1⟩` on its control). The eigenvector `ψ` of `U`
is an eigenvector of `U^j` with eigenvalue `e^{2πijφ}`, and controlled-`U^j` kicks that phase
back onto its control qubit. -/
def KickbackPow : Prop :=
  ∀ (k : ℕ) (U : Op k) (ψ : State k) (φ : ℝ), U ∈ unitaryGroup (Qubits k) ℂ →
    act U ψ = Complex.exp (2 * Real.pi * Complex.I * φ) • ψ →
    ∀ j : ℕ,
      act (U ^ j) ψ = Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * φ)) • ψ ∧
      ∀ α β : ℂ,
        act (controlled (U ^ j)) (tensor (α • ket ![0] + β • ket ![1]) ψ) =
          tensor (α • ket ![0] +
            (β * Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * φ))) • ket ![1]) ψ

/-- **CEMM Eq. (1.2)**, the network of Fig. 2: if `U|u⟩ = e^{iφ}|u⟩`, then a Hadamard on the
control qubit, controlled-`U`, and a second Hadamard give
`|0⟩|u⟩ ↦ (1/√2)(|0⟩ + |1⟩)|u⟩ ↦ (1/√2)(|0⟩ + e^{iφ}|1⟩)|u⟩ ↦ (cos(φ/2)|0⟩ - i sin(φ/2)|1⟩)e^{iφ/2}|u⟩`.
The Hadamard on the control qubit is CIRCUIT's `H` on the first wire, and the operator of the
network is the product of its steps, the first step acting first. -/
def Interference : Prop :=
  ∀ (k : ℕ) (U : Op k) (u : State k) (φ : ℝ), U ∈ unitaryGroup (Qubits k) ℂ →
    act U u = Complex.exp (φ * Complex.I) • u →
    act (embed (Fin.castAddEmb k) Gate.H.mat) (tensor (ket ![0]) u) =
        tensor (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1])) u ∧
    act (controlled U * embed (Fin.castAddEmb k) Gate.H.mat) (tensor (ket ![0]) u) =
        tensor (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (ket ![0] + Complex.exp (φ * Complex.I) • ket ![1])) u ∧
    act (embed (Fin.castAddEmb k) Gate.H.mat * controlled U * embed (Fin.castAddEmb k) Gate.H.mat)
        (tensor (ket ![0]) u) =
      tensor (Complex.exp ((φ / 2 : ℝ) * Complex.I) •
        ((Real.cos (φ / 2) : ℂ) • ket ![0] - (Complex.I * Real.sin (φ / 2)) • ket ![1])) u

/-- **The conditional operator** (CEMM §7, Eq. (7.1): `|x⟩|Ψ⟩ ↦ |x⟩U_x(|Ψ⟩)`): `condOp V` maps
`|x⟩|v⟩` to `|x⟩V_x|v⟩`; it is unitary when every `V_x` is; and with one control qubit and
`V_a = U^a` it is CIRCUIT's controlled-`U` (Lin Lin: "`U^a = I` if `a = 0`"). -/
def CondOpModel : Prop :=
  (∀ (n k : ℕ) (V : Qubits n → Op k) (x : Qubits n) (v : State k),
      act (condOp V) (tensor (ket x) v) = tensor (ket x) (act (V x) v)) ∧
  (∀ (n k : ℕ) (V : Qubits n → Op k), (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) →
      condOp V ∈ unitaryGroup (Qubits (n + k)) ℂ) ∧
  (∀ (k : ℕ) (U : Op k), condOp (fun x : Qubits 1 => U ^ (x 0 : ℕ)) = controlled U)

/-- **Kickback from a family with a common eigenvector** (CEMM §7, Eqs. (7.1)–(7.2)). If for
every control label `x` the unitary `V_x` has the common eigenvector `Ψ` with eigenvalue
`e^{2πiφ(x)}`, the conditional operator maps `(∑_x c_x|x⟩)|Ψ⟩` to `(∑_x c_x e^{2πiφ(x)}|x⟩)|Ψ⟩`.
CEMM prints the case `c_x = 1`. -/
def KickbackFamily : Prop :=
  ∀ (n k : ℕ) (V : Qubits n → Op k) (Ψ : State k) (φ : Qubits n → ℝ),
    (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) →
    (∀ x, act (V x) Ψ = Complex.exp (2 * Real.pi * Complex.I * φ x) • Ψ) →
    ∀ c : Qubits n → ℂ,
      act (condOp V) (tensor (∑ x, c x • ket x) Ψ) =
        tensor (∑ x, (c x * Complex.exp (2 * Real.pi * Complex.I * φ x)) • ket x) Ψ

/-- **Phase kickback of a bit oracle** (DHM §2.6, Eqs. (54)–(56); CEMM §2, Eqs. (2.1)–(2.3), and
§7). First (CEMM §7): the operator that maps `|y⟩` to `|y ⊕ b⟩` has the eigenstate `|0⟩ - |1⟩`
with eigenvalue `e^{2πi b/2}`. Then, for `f : {0,1}^n → {0,1}` and any oracle `O_f` with
`|x⟩|q⟩ ↦ |x⟩|q ⊕ f(x)⟩` (54): `O_f|x⟩|−⟩ = |x⟩(|f(x)⟩ - |\overline{f(x)}⟩)/√2` (55)
`= (-1)^{f(x)}|x⟩|−⟩` (56), and on a superposition of inputs
`O_f (∑_x c_x|x⟩)|−⟩ = (∑_x (-1)^{f(x)} c_x|x⟩)|−⟩` (CEMM (2.3); DHM §2.7). In `Fin 2`, `q + b` is
`q ⊕ b` and `1 - b` is the negated bit. -/
def BitOracleKickback : Prop :=
  (∀ (b : Fin 2) (W : Op 1), (∀ y : Fin 2, act W (ket ![y]) = ket ![y + b]) →
      act W (ket ![0] - ket ![1]) =
        Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) / 2 : ℝ)) • (ket ![0] - ket ![1])) ∧
  ∀ (n : ℕ) (f : Qubits n → Fin 2) (O : Op (n + 1)),
    (∀ (x : Qubits n) (q : Fin 2),
      act O (tensor (ket x) (ket ![q])) = tensor (ket x) (ket ![q + f x])) →
    (∀ x : Qubits n,
      act O (tensor (ket x) ketMinus) =
          tensor (ket x) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![f x] - ket ![1 - f x])) ∧
      act O (tensor (ket x) ketMinus) = ((-1 : ℂ) ^ (f x : ℕ)) • tensor (ket x) ketMinus) ∧
    ∀ c : Qubits n → ℂ,
      act O (tensor (∑ x, c x • ket x) ketMinus) =
        tensor (∑ x, (c x * (-1 : ℂ) ^ (f x : ℕ)) • ket x) ketMinus

/-- The statement of item `KICKBACK`. -/
def Statement : Prop :=
  Kickback ∧ KickbackPow ∧ Interference ∧ CondOpModel ∧ KickbackFamily ∧ BitOracleKickback

end

end QCertBench.KICKBACK
