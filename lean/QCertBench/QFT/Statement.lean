import QCertBench.QFT.Defs

/-!
# QFT: the product representation and the QFT circuit (statement)

Item `QFT` (`items/QFT/ITEM.md`), library blocks `product` and `qft`. The definitions are in
`QCertBench.QFT.Defs`, whose header records the conventions; the circuit model is CIRCUIT's
(accepted 2026-10-28) and `F_N` is DFT's (accepted 2026-10-28). This file states; it proves
nothing. `QCertBench.QFT.Main` states `statement : Statement`, which step 3 proves.

## Target

R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`), §4.5
(pp. 32–33, PDF pp. 44–45) with Figure 4.1 and the last sentence of §4.4's first paragraph
(p. 31); with R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, arXiv:quant-ph/9708016v1 (`CEMM`),
§4, Eqs. (4.1)–(4.6) and Figure 5 (pp. 8–9), for the general-`n` circuit argument; and the gate
counts of D. Coppersmith, arXiv:quant-ph/0201067v1 (`Cop`), printed p. 4 = PDF p. 5 ("`L`
matrices `P_J` and `L(L-1)/2` matrices `Q_JK`") and A. Barenco et al., arXiv:quant-ph/9601018v1
(`BEST`), p. 4 ("`L` operations `A` and `L(L-1)/2` operations `B`"). Formulas were checked
against rendered PDF pages on 2026-10-28.

* `Labels`, `QubitForm`: dW §4.4, "In case `N = 2^n` … this will be an `n`-qubit unitary"; dW
  §4.5, "`|k⟩ ↦ F_N|k⟩ = (1/√N) ∑_{j=0}^{N-1} ω_N^{jk}|j⟩`", "`k₁` being the most significant
  bit"; dW §4.5 last sentence, `F_N^{-1} = F_N^*`; Dervovic et al. (6)–(7).
* `Product` (block `product`): dW §4.5's displayed equalities ending in
  `F_N|k⟩ = ⨂_{ℓ=1}^{n} (1/√2)(|0⟩ + e^{2πik/2^ℓ}|1⟩)`, and "Note that `e^{2πik/2^ℓ} =
  e^{2πi 0.k_{n-ℓ+1}…k_n}`: the `n - ℓ` most significant bits of `k` don't matter"; CEMM
  (4.2)–(4.4); Dervovic et al. (8)–(10).
* `CircuitClaim` (block `qft`): dW §4.5 and Figure 4.1, with CEMM §4's argument for every `n`:
  the passes produce the factors in the reverse order, the SWAPs reverse the wires, and the
  circuit is `F_{2^n}`; its gates are Hadamards, controlled-`R_s` and SWAPs, with `n` Hadamards
  (Cop, BEST), `n(n-1)/2` controlled phases (Cop, BEST), `⌊n/2⌋` SWAPs (block), and at most `n²`
  gates in all (dW: "the overall circuit uses at most `n²` gates").
* `InverseCircuit` (block `qft`): dW §4.5, "by inverting the circuit (i.e., reversing the order of
  the gates and taking the adjoint `U^*` of each gate `U`) we obtain an equally efficient circuit
  for the inverse Fourier transform `F_N^{-1} = F_N^*`".

## Model (see `ITEM.md`)

* Gate counts are in the abstract `H` / controlled-phase / SWAP model (library issue QI4): a SWAP
  counts as one gate, and finite gate-set synthesis is out of scope.
* The operator of a circuit is CIRCUIT's `Circuit.eval` with the gate matrices `Gate.mat`; the
  inverse circuit is CIRCUIT's `Circuit.inverse` with the adjoint symbols `Gate.adjoint`.

## Not stated (see `ITEM.md`)

* The approximate QFT (block `aqft`, item 160), de Wolf's Exercise 4 and the `O(n log n)` count;
  the QFT for general `N` (issue HSP-2); implementing a SWAP by three CNOTs (de Wolf Exercise 2.3).
-/

namespace QCertBench.QFT

open QCertBench.CIRCUIT Matrix

noncomputable section

/-- **dW §4.5** ("`k₁` being the most significant bit"): the label `x` of `n` qubits is read as
the integer `toNat x` (CIRCUIT's convention) when `F_{2^n}` acts on it. -/
def Labels : Prop :=
  ∀ (n : ℕ) (x : Qubits n), ((labelEquiv n x : Fin (2 ^ n)) : ℕ) = toNat x

/-- **dW §4.4–4.5; Dervovic et al. (6)–(7)**: `F_{2^n}` is an `n`-qubit unitary, it maps the basis
state `|k⟩` to `(1/√N) ∑_j ω_N^{jk} |j⟩`, and its adjoint `F_N^{-1} = F_N^*` maps `|k⟩` to
`(1/√N) ∑_j ω_N^{-kj} |j⟩`, where `N = 2^n` and `j, k` are the integers of the labels. -/
def QubitForm : Prop :=
  ∀ n : ℕ,
    qftOp n ∈ unitaryGroup (Qubits n) ℂ ∧
    (∀ k : Qubits n, act (qftOp n) (ket k) =
      ∑ j : Qubits n, (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
        DFT.root (2 ^ n) ^ (toNat j * toNat k)) • ket j) ∧
    (∀ k : Qubits n, act (qftOp n)ᴴ (ket k) =
      ∑ j : Qubits n, (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
        DFT.root (2 ^ n) ^ (-((toNat k : ℤ) * (toNat j : ℤ)))) • ket j)

/-- **Block `product`; dW §4.5; CEMM (4.2)–(4.4); Dervovic et al. (8)–(10).** For every label
`k = k₁ ⋯ kₙ` of `n` qubits (with de Wolf's `ℓ = ℓ' + 1` for the wire `ℓ'`):
* `F_N|k⟩ = ⨂_{ℓ=1}^{n} (1/√2)(|0⟩ + e^{2πik/2^ℓ}|1⟩)`, de Wolf's last displayed equality;
* `F_N|k⟩ = ⨂_{ℓ=1}^{n} (1/√2)(|0⟩ + e^{2πi 0.k_{n-ℓ+1}⋯k_n}|1⟩)`, the block's form;
* `e^{2πik/2^ℓ} = e^{2πi 0.k_{n-ℓ+1}⋯k_n}` (de Wolf's "Note that");
* so qubit `ℓ` depends only on the last `ℓ` bits of `k`: labels that agree on them give the same
  factor. -/
def Product : Prop :=
  ∀ (n : ℕ) (k : Qubits n),
    act (qftOp n) (ket k) =
      prodState (fun ℓ : Fin n => qubitPhase ((toNat k : ℝ) / 2 ^ ((ℓ : ℕ) + 1))) ∧
    act (qftOp n) (ket k) = prodState (fun ℓ : Fin n => qubitPhase (binFrac k ((ℓ : ℕ) + 1))) ∧
    (∀ ℓ : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (((toNat k : ℝ) / 2 ^ ((ℓ : ℕ) + 1) : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((binFrac k ((ℓ : ℕ) + 1) : ℝ) : ℂ))) ∧
    ∀ (k' : Qubits n) (ℓ : Fin n), (∀ i : Fin n, n - ((ℓ : ℕ) + 1) ≤ (i : ℕ) → k' i = k i) →
      qubitPhase ((toNat k' : ℝ) / 2 ^ ((ℓ : ℕ) + 1)) =
        qubitPhase ((toNat k : ℝ) / 2 ^ ((ℓ : ℕ) + 1))

/-- **Block `qft`; dW §4.5, Figure 4.1; CEMM §4, Figure 5; Cop p. 4; BEST p. 4.** On `n` qubits:
* the passes (a Hadamard on each wire, then controlled-`R_s` from the later wires) map `|k⟩` to
  the factors of `F_N|k⟩` in the reverse order: wire `t` holds `(1/√2)(|0⟩ + e^{2πi 0.k_{t+1}⋯k_n}|1⟩)`
  (CEMM: "the state eventually becomes …"; dW: "but in the wrong order");
* the `⌊n/2⌋` SWAPs reverse the order of the wires;
* the whole circuit has the operator `F_{2^n}`;
* every gate of the circuit is a Hadamard, a SWAP, or a controlled-`R_s` with `2 ≤ s ≤ n`;
* it has `n` Hadamards, `n(n-1)/2` controlled phases and `⌊n/2⌋` SWAPs, and at most `n²` gates in
  all. -/
def CircuitClaim : Prop :=
  ∀ n : ℕ,
    (∀ k : Qubits n, act (Circuit.eval (fun _ g => g.mat) (passes n)) (ket k) =
      prodState (fun t : Fin n => qubitPhase (binFrac k (n - (t : ℕ))))) ∧
    (∀ x : Qubits n, act (Circuit.eval (fun _ g => g.mat) (reversal n)) (ket x) =
      ket (x ∘ Fin.rev)) ∧
    Circuit.eval (fun _ g => g.mat) (qftCircuit n) = qftOp n ∧
    (∀ i ∈ qftCircuit n, isH i.gate = true ∨ isSWAP i.gate = true ∨
      ∃ s : ℕ, 2 ≤ s ∧ s ≤ n ∧ ctrlPhaseAngle i.gate = some (2 * Real.pi / 2 ^ s)) ∧
    Circuit.count (fun _ g => isH g) (qftCircuit n) = n ∧
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (qftCircuit n) = n * (n - 1) / 2 ∧
    Circuit.count (fun _ g => isSWAP g) (qftCircuit n) = n / 2 ∧
    Circuit.size (qftCircuit n) = n + n * (n - 1) / 2 + n / 2 ∧
    Circuit.size (qftCircuit n) ≤ n ^ 2

/-- **Block `qft`; dW §4.5**: the reversed sequence of the adjoint gates has the operator
`F_N^{-1} = F_N^*`, and it is "equally efficient": its gates are Hadamards, SWAPs and the adjoint
controlled phases `R_s^*`, with the same number of each kind and the same total. -/
def InverseCircuit : Prop :=
  ∀ n : ℕ,
    Circuit.eval (fun _ g => g.mat) ((qftCircuit n).inverse (fun _ g => g.adjoint)) =
      (qftOp n)⁻¹ ∧
    (qftOp n)⁻¹ = (qftOp n)ᴴ ∧
    (∀ i ∈ (qftCircuit n).inverse (fun _ g => g.adjoint), isH i.gate = true ∨
      isSWAP i.gate = true ∨
      ∃ s : ℕ, 2 ≤ s ∧ s ≤ n ∧ ctrlPhaseAngle i.gate = some (-(2 * Real.pi / 2 ^ s))) ∧
    Circuit.count (fun _ g => isH g) ((qftCircuit n).inverse (fun _ g => g.adjoint)) = n ∧
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome)
      ((qftCircuit n).inverse (fun _ g => g.adjoint)) = n * (n - 1) / 2 ∧
    Circuit.count (fun _ g => isSWAP g) ((qftCircuit n).inverse (fun _ g => g.adjoint)) =
      n / 2 ∧
    Circuit.size ((qftCircuit n).inverse (fun _ g => g.adjoint)) = Circuit.size (qftCircuit n)

/-- The statement of item `QFT`. -/
def Statement : Prop :=
  Labels ∧ QubitForm ∧ Product ∧ CircuitClaim ∧ InverseCircuit

end

end QCertBench.QFT
