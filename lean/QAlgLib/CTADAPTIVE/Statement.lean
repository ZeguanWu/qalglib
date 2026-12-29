import QAlgLib.CTADAPTIVE.Model

/-!
# CTADAPTIVE: adaptive Clifford+T circuits and their reduction to postselected Clifford circuits
(statement)

Item `CTADAPTIVE` (`items/CTADAPTIVE/ITEM.md`), library block `ctadaptive` (wave 12), family `USYN`.
The definitions are in `QAlgLib.CTADAPTIVE.Model`, whose header records the model and quotes the
source, D. Gosset, R. Kothari, K. Wu, arXiv:2411.04790v3 (`GKW24`), §4. This file states; it proves
nothing.

## Claims

* `Eq49`: the model. `𝒜` is a quantum channel, given by (49), and a mixture of the states `σ_r(ρ)`
  of (50) with the probabilities `p_r(ρ)` (pp. 20–21; written out as (61) on p. 23).
* `Eq54`: the part of (54) (p. 21) that the proof of Claim 4.11 uses, `𝒯(I ⊗ 𝒜) = 𝒯(𝒜)`.
* `Eq60`: the product form (60) of a Clifford circuit with Pauli postselection (p. 23).
* `Claim_4_5`, `Fact_4_10`, `Claim_4_11`: the printed claims (pp. 23, 26), read as follows.

## Where the statement differs from the printed claims

* **`t = 2 · 𝒯⁰(𝒜)` and `t = 2 · 𝒯(𝒜)`** count copies of `|T⟩`, but twice an expected T-count need
  not be an integer, and it can be infinite. `t` is read as the integer part (`IsFloor`). This is what
  the proof gives: it finds a branch with `𝒯_r ≤ 2 · 𝒯⁰(𝒜)` T gates, `𝒯_r` is an integer, and footnote
  29 pads it to "exactly `t` T gates". If twice the T-count is an integer, `t` is the printed one.
* **`ε < 1/6`.** The printed claims have no range for `ε`. The proof finds a branch with fidelity
  `F_r ≥ 1 − 6ε` and takes the normalized state `|φ⟩` from it, which needs `1 − 6ε > 0`. For
  `ε ≥ 1/6` the printed bound `√(6ε) ≥ 1` says nothing about the trace distance, but the claim still
  says that a circuit `𝒞` exists, and the source does not show it.
* **Claim 4.11** is proved in the source by the proof of Claim 4.5 with two replacements: the input
  state `|ι⟩⟨ι|` for the all-zeros state, and `𝒯(𝒜)` for `𝒯⁰(𝒜)` (p. 26).

## Not stated

* The rest of (54), `𝒯⁰(I⊗𝒜) = 𝒯⁰(𝒜) ≤ 𝒯(I⊗𝒜)` and `𝒯(𝒜) ≤ 𝒯_max(𝒜) = 𝒯_max(I⊗𝒜)`: the source says
  "clearly" and gives no proof, and only its remark on the maximal T-count (p. 21) uses it.
* Eq. (56), the variant of (55) that does not return the ancillas, and its reduction to (55)
  (pp. 21–22).
* Theorems 4.1–4.3, Propositions 4.6, 4.12, 4.13 and Lemma 4.8: items `GKWCOUNT` and `GKWLOWER`.
* Part (c) of the library block (borrowed qubits): it has no locator in the source.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CPTP
open QAlgLib.PAULI (UOp cliffordGroup)

/-- **Eqs. (49) and (61)** (pp. 20–21, 23). "The adaptive Clifford+T circuit implements a quantum
channel", and "we can view the output state `𝒜(ρ)` as a probabilistic mixture of the states" `σ_r(ρ)`
of (50), "where `σ_r(ρ)` occurs with probability `p_r(ρ)`". For a circuit that ends with probability
one:
* `𝒜.map` is a channel (item `CPTP`'s `IsChannel`);
* (49): `𝒜(M) = ∑_r K_r (M ⊗ |0^a⟩⟨0^a|) K_r†`, for every operator `M`;
* (61): `𝒜(ρ) = ∑_r p_r(ρ) σ_r(ρ)`, for every state `ρ`. -/
def Eq49 : Prop :=
  ∀ (n a : ℕ) (𝒜 : AdaptiveCircuit n a), 𝒜.Halts →
    IsChannel.{0} 𝒜.map ∧
    (∀ M : Op n,
      HasSum (fun r => 𝒜.kraus r * kron M (proj (0 : Qubits a)) * (𝒜.kraus r)ᴴ) (𝒜.map M)) ∧
    ∀ ρ : Op n, IsDensity ρ → HasSum (fun r => (𝒜.prob r ρ : ℂ) • 𝒜.state r ρ) (𝒜.map ρ)

/-- **From Eq. (54)** (p. 21): `𝒯(I ⊗ 𝒜) = 𝒯(𝒜)`, where the first register has any number `k` of
qubits. The proof of Claim 4.11 uses this equality (p. 26: "where the second equality follows from
(54)"). It also uses "the fact that, if `𝒜` is an adaptive Clifford+T circuit with an `n`-qubit input
register, then so is `𝒜' = I ⊗ 𝒜`" (p. 21); here, that `I ⊗ 𝒜` ends with probability one if `𝒜`
does. -/
def Eq54 : Prop :=
  ∀ (n a k : ℕ) (𝒜 : AdaptiveCircuit n a), 𝒜.Halts →
    (𝒜.idTensor k).Halts ∧ (𝒜.idTensor k).Tworst = 𝒜.Tworst

/-- **Eq. (60)** (p. 23): "we can explicitly write out (59) as proportional to
`C_{m+1} M_m C_m ⋯ M_1 C_1 (|φ_in⟩|T⟩^{⊗t}|0^a⟩)`, where each `C_j` is an `(n + t + a)`-qubit Clifford
and `M_j = I + P_j` for some `(n + t + a)`-qubit Hermitian Pauli; and `C_j`, `M_j` depend only on `𝒞`,
not on `|φ_in⟩`, `|φ_out⟩`." The `C_j` and `P_j` are chosen before the two states. -/
def Eq60 : Prop :=
  ∀ (n t a m : ℕ) (𝒞 : PostCircuit (n + t + a)), 𝒞.numPost = m →
    ∃ (C : Fin (m + 1) → cliffordGroup (n + t + a)) (P : Fin m → HermPauli (n + t + a)),
      ∀ φin φout : State n, ‖φin‖ = 1 → ‖φout‖ = 1 → 𝒞.Maps φin φout →
        ∃ c : ℂ, tensor (tensor φout (ket (0 : Qubits t))) (ket (0 : Qubits a)) =
          c • act (altProd m (fun j => ((C j : UOp (n + t + a)) : Op (n + t + a)))
            fun j => 1 + (P j).op) (tensor (tensor φin (magic t)) (ket 0))

/-- **Claim 4.5** (p. 23): "Assume `𝒜` is an adaptive Clifford+T circuit that prepares an `n`-qubit
state `|ψ⟩` up to error `ε` in trace distance. Let `t = 2 · 𝒯⁰(𝒜)`. Then for some integers
`m, a ≥ 0`, there exists a Clifford circuit `𝒞` with `m` Pauli postselections and `a` ancillas such
that `𝒞(|0^n⟩|T⟩^{⊗t}|0^a⟩) = |φ⟩|0^{t+a}⟩` and `½ ‖|ψ⟩⟨ψ| − |φ⟩⟨φ|‖₁ ≤ √(6ε)`."

Read for `ε < 1/6` and with `t` the integer part of `2 · 𝒯⁰(𝒜)`. The ancillas of `𝒞` are counted by
`a'`; `𝒜` has its own `a`. -/
def Claim_4_5 : Prop :=
  ∀ (n a : ℕ) (𝒜 : AdaptiveCircuit n a) (ψ : State n) (ε : ℝ) (t : ℕ),
    𝒜.Halts → ‖ψ‖ = 1 → ε < 1 / 6 → 𝒜.Prepares ψ ε → IsFloor t (2 * 𝒜.T0) →
    ∃ (m a' : ℕ) (𝒞 : PostCircuit (n + t + a')) (φ : State n),
      𝒞.numPost = m ∧ ‖φ‖ = 1 ∧ 𝒞.Maps (ket 0) φ ∧
        traceDist (ketbra ψ) (ketbra φ) ≤ Real.sqrt (6 * ε)

/-- **Fact 4.10** (p. 26): "Assume an adaptive Clifford+T circuit `𝒜`, using `a` ancillas, implements
an `n`-qubit unitary `U` up to error `ε` in diamond distance. Then `(I ⊗ 𝒜)(|ι⟩⟨ι|)` is `ε`-close in
trace distance to `|ι_U⟩⟨ι_U| ⊗ |0^a⟩⟨0^a|`." -/
def Fact_4_10 : Prop :=
  ∀ (n a : ℕ) (𝒜 : AdaptiveCircuit n a) (U : Op n) (ε : ℝ),
    𝒜.Halts → U ∈ unitaryGroup (Qubits n) ℂ → 𝒜.Implements U ε →
    traceDist ((𝒜.idTensor n).map (ketbra (iota n))) (kron (ketbra (choiState U)) (proj 0)) ≤ ε

/-- **Claim 4.11** (p. 26): "Assume an adaptive Clifford+T circuit `𝒜` implements an `n`-qubit
unitary `U` up to error `ε` in the diamond distance. Let `t = 2 · 𝒯(𝒜)`. Then for some integers
`m, a ≥ 0`, there exists a Clifford circuit `𝒞` with `m` Pauli postselections and `a` ancillas such
that `𝒞(|0^{2n}⟩|T⟩^{⊗t}|0^a⟩) = |φ⟩|0^{t+a}⟩` and `½ ‖|ι_U⟩⟨ι_U| − |φ⟩⟨φ|‖₁ ≤ √(6ε)`."

Read for `ε < 1/6` and with `t` the integer part of `2 · 𝒯(𝒜)`, as Claim 4.5. -/
def Claim_4_11 : Prop :=
  ∀ (n a : ℕ) (𝒜 : AdaptiveCircuit n a) (U : Op n) (ε : ℝ) (t : ℕ),
    𝒜.Halts → U ∈ unitaryGroup (Qubits n) ℂ → ε < 1 / 6 → 𝒜.Implements U ε →
    IsFloor t (2 * 𝒜.Tworst) →
    ∃ (m a' : ℕ) (𝒞 : PostCircuit (n + n + t + a')) (φ : State (n + n)),
      𝒞.numPost = m ∧ ‖φ‖ = 1 ∧ 𝒞.Maps (ket 0) φ ∧
        traceDist (ketbra (choiState U)) (ketbra φ) ≤ Real.sqrt (6 * ε)

/-- **The statement of item `CTADAPTIVE`** (block `ctadaptive`). -/
def Statement : Prop :=
  Eq49 ∧ Eq54 ∧ Eq60 ∧ Claim_4_5 ∧ Fact_4_10 ∧ Claim_4_11

end QAlgLib.CTADAPTIVE
