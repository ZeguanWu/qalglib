import QCertBench.KITAEVPE.Defs

/-!
# KITAEVPE: Kitaev's phase estimation (statement)

Item `KITAEVPE` (`items/KITAEVPE/ITEM.md`), library block `kitaevpe`. The definitions are in
`QCertBench.KITAEVPE.Defs`, whose header records the model. The registers, gates, `controlled` and
the measurement are CIRCUIT's (accepted 2026-10-28), the device is a box of AA's query model
(accepted 2026-10-28), `condOp` is KICKBACK's (accepted 2026-10-28), `prodState` and `wire1` are
QFT's and `circDist` is QPE's (both accepted 2026-10-28). This file states; it proves nothing.
`QCertBench.KITAEVPE.Main` states `statement : Statement`, which step 3 proves.

## Target

A. Yu. Kitaev, arXiv:quant-ph/9511026v1 (library source `Kit`), §3, PDF pp. 16–17: the
"Important example" (Eqs. (16)–(17)), Lemma 8 (Eq. (19)) for the program below, the paragraph
before Lemma 9, **Lemma 9**, Eq. (20), the paragraph before Lemma 10, and **Lemma 10**:

> Lemma 9. Let `δ > 0` be a constant. For any `ϵ > 0`, the value of the observable `φ` can be
> measured with precision `δ` and error probability `≤ ϵ` by an operation sequence of length
> `O(log(1/ϵ))` in the basis `𝒬 ∪ {Λ(U)}`.
>
> Lemma 10. Let `l` be a positive integer; `r = 2^l − 1`. For any `ϵ > 0`, the value of the
> observable `φ` can be measured with precision `2^{−l−2}` and error probability `≤ ϵ` by an
> operation sequence of length `O(l log(l/ϵ)) + poly(l)` in the basis `𝒬 ∪ {U^{[0,r]}}`. (The
> gate `U^{[0,r]}` is used at most `O(l log(l/ϵ))` times).

* `Interference17`: (16)–(17), `Ξ(U)|ξ, 0⟩ = |ξ, η⟩` with its probabilities, and the
  substitution of `iU` for `U` (`cos 2πφ` becomes `−sin 2πφ`). The control qubit is written first
  (CIRCUIT's `controlled`); Kitaev writes the register `A` first.
* `Product`: Lemma 8 ((18)–(19)) for the program: it leaves `|ξ⟩` and the work register as they
  were, and the result bits are independent with the probabilities of (17) ("Since
  `z_1, …, z_s` behave as independent random variables").
* `Cost`: what the program calls and how many other gates it has, for every `l` and `s`.
* `Reconcile`: "Using this information, one can find … the value of `φ` with precision
  `(1/8) 2^{−(l−1)} = 2^{−l−2}`", for the reconciliation written out in `Defs` (library issue
  QPE-3).
* `Lemma9`: Lemma 9, with the device `Λ(U)` (`controlled U`) and `l = 1`.
* `Lemma10`: Lemma 10, with the localization sentence before it (error `≤ ϵ/l` for each `j`).

## Readings (see `ITEM.md`)

* "Measured with precision `δ` and error probability `≤ ϵ`" (Definition 5, item 3): for every
  unit eigenvector, the output is within `δ` of `φ` on the circle with probability at least
  `1 − ϵ` (`circDist (output − φ) ≤ δ`).
* `O(·)` is written with constants `∃ K C` chosen first: `K` fixes the number of repetitions
  `⌈K log(4l/ϵ)⌉` of the algorithm, `C` the bound. The bounds are stated for `ϵ ≤ 1/2`, where
  `log(l/ϵ) ≥ log 2 > 0` (for `l = 1` and `ϵ → 1`, `C l log(l/ϵ) → 0` while at least one call is
  needed); correctness is stated for every `ϵ > 0`. In Lemma 9 the constants may depend on the
  constant `δ`.
* "Operation sequence of length …": the number of calls of the device and the number of all
  instructions of the program (`Circuit.size`). The classical processing (counting the 1's,
  localization, reconciliation) is done on the measured bits outside the circuit, and its
  `poly(l)` running time is not stated: Kitaev gives no algorithm for it (rule 5).

## Not stated (see `ITEM.md`)

* The running time of the classical processing (`poly(l)` in Lemma 10, and the counting inside
  the length `O(log(1/ϵ))` of Lemma 9): asserted without an algorithm or a count.
* Lemma 8 in general, and the composite formula (18) for states that are not eigenvectors:
  Lemmas 9–10 are about eigenvectors.
* Theorem 1 (exact phases of permutations by continued fractions) and the rest of §3–§5.
-/

namespace QCertBench.KITAEVPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT QCertBench.QPE Matrix

noncomputable section

/-- **Kit (16)–(17) and the substitution of `iU`.** Let `U` be unitary with `U|ξ⟩ = λ|ξ⟩`,
`λ = exp(2πiφ)`, and `S = H` on the control qubit. Then `S Λ(U) S` maps `|0⟩|ξ⟩` to
`(½(1 + λ)|0⟩ + ½(1 − λ)|1⟩)|ξ⟩`, and (for a unit vector `ξ`) the control reads `0` with probability
`½(1 + cos 2πφ)` and `1` with probability `½(1 − cos 2πφ)`. `Λ(iU)` is the phase gate `diag(1, i)`
on the control after `Λ(U)`, and with `iU` in place of `U` the control reads `1` with probability
`½(1 + sin 2πφ)`: `cos 2πφ` changes to `−sin 2πφ`. -/
def Interference17 : Prop :=
  ∀ (q : ℕ) (U : Op q) (ξ : State q) (φ : ℝ), U ∈ unitaryGroup (Qubits q) ℂ →
    act U ξ = Complex.exp (2 * Real.pi * Complex.I * φ) • ξ →
    act (embed (Fin.castAddEmb q) Gate.H.mat * controlled U * embed (Fin.castAddEmb q) Gate.H.mat)
        (tensor (ket ![0]) ξ) =
      tensor (((1 + Complex.exp (2 * Real.pi * Complex.I * φ)) / 2) • ket ![0] +
        ((1 - Complex.exp (2 * Real.pi * Complex.I * φ)) / 2) • ket ![1]) ξ ∧
    (‖ξ‖ = 1 →
      prob (measProj (Fin.castAddEmb q))
          (act (embed (Fin.castAddEmb q) Gate.H.mat * controlled U *
            embed (Fin.castAddEmb q) Gate.H.mat) (tensor (ket ![0]) ξ)) ![0] =
        (1 + Real.cos (2 * Real.pi * φ)) / 2 ∧
      prob (measProj (Fin.castAddEmb q))
          (act (embed (Fin.castAddEmb q) Gate.H.mat * controlled U *
            embed (Fin.castAddEmb q) Gate.H.mat) (tensor (ket ![0]) ξ)) ![1] =
        (1 - Real.cos (2 * Real.pi * φ)) / 2) ∧
    controlled (Complex.I • U) =
      embed (Fin.castAddEmb q) (Gate.phase (Real.pi / 2)).mat * controlled U ∧
    (‖ξ‖ = 1 →
      prob (measProj (Fin.castAddEmb q))
          (act (embed (Fin.castAddEmb q) Gate.H.mat * controlled (Complex.I • U) *
            embed (Fin.castAddEmb q) Gate.H.mat) (tensor (ket ![0]) ξ)) ![1] =
        (1 + Real.sin (2 * Real.pi * φ)) / 2)

/-- **Kit Lemma 8 ((18)–(19)) for the program.** In the setting of Lemma 10, for every number `s`
of repetitions, the program maps `|0⟩^{⊗2ls}|0⟩^{⊗l}|ξ⟩` to `(⨂_k η_k)|0⟩^{⊗l}|ξ⟩`, with `η_k`
the state `roundAmp` of round `k`: the eigenvector and the work register are returned unchanged,
jointly with the result wires. The result bit of round `k` (power `j`) is `1` with probability
`½(1 − cos 2π2^jφ)` in variant `0` and `½(1 + sin 2π2^jφ)` in variant `1`, and (for a unit vector
`ξ`) the outcome `z` of the result wires has the product probability `∏_k ‖η_k(z_k)‖²`: the bits
are independent. -/
def Product : Prop :=
  ∀ (l q s : ℕ) (U : Op q) (W : Unit → Op (l + q)) (ξ : State q) (φ : ℝ), Setup l q U W ξ φ →
    (kitaevProgram l q s).run W (tensor (ket 0) (tensor (ket 0) ξ)) =
      tensor (prodState fun k : Fin (2 * l * s) => roundAmp s φ k) (tensor (ket 0) ξ) ∧
    (∀ k : Fin (2 * l * s), ‖roundAmp s φ k 1‖ ^ 2 =
      if roundVar s k = 0 then (1 - Real.cos (2 * Real.pi * (2 ^ roundPow s k * φ))) / 2
      else (1 + Real.sin (2 * Real.pi * (2 ^ roundPow s k * φ))) / 2) ∧
    (‖ξ‖ = 1 → ∀ z : Qubits (2 * l * s),
      outcomeProb l q s W ξ z = ∏ k, ‖roundAmp s φ k (z k)‖ ^ 2)

/-- **What the program calls.** For every `l`, `q` and `s`: the device is called `2ls` times
(once per round), forward only, and nothing else is called; the other instructions are `5ls`
elementary one-qubit gates (two `H` per round and one phase gate per round of variant `1`). -/
def Cost : Prop :=
  ∀ l q s : ℕ,
    (kitaevProgram l q s).calls () Call.fwd = 2 * l * s ∧
    (kitaevProgram l q s).queries = 2 * l * s ∧
    Circuit.count (fun _ g => g.isLeft) (kitaevProgram l q s) = 5 * l * s ∧
    Circuit.size (kitaevProgram l q s) = 7 * l * s ∧
    ∀ i ∈ kitaevProgram l q s, i.gate.isLeft = true → i.arity = 1

/-- **The reconciliation** (Kit, before Lemma 10: "Using this information, one can find … the value
of `φ` with precision `(1/8) 2^{−(l−1)} = 2^{−l−2}`"). For `l ≥ 1`: if every `σ_j`, `j < l`, is
within `1/8` of `2^jφ` on the circle (`2^jφ mod 1` lies in the interval `[σ_j − 1/8, σ_j + 1/8]`),
then `reconcile l σ` is within `2^{−l−2}` of `φ` on the circle. -/
def Reconcile : Prop :=
  ∀ (l : ℕ) (σ : ℕ → ℝ) (φ : ℝ), 1 ≤ l →
    (∀ j < l, circDist (σ j - 2 ^ j * φ) ≤ 1 / 8) →
    circDist (reconcile l σ - φ) ≤ 1 / 2 ^ (l + 2)

/-- **Kit Lemma 9.** For every constant `δ > 0` there are constants `K` and `C` such that, for
every `q` and every `ϵ > 0`, the program with `l = 1` and `s = ⌈K log(4/ϵ)⌉` repetitions, whose
device is `Λ(U)`, followed by the grid localization with `⌈1/δ⌉` points, measures `φ` with
precision `δ` and error probability `≤ ϵ` for every unitary `U` and every unit eigenvector `ξ`;
and for `ϵ ≤ 1/2` it calls `Λ(U)` at most `C log(1/ϵ)` times and has at most `C log(1/ϵ)`
instructions. -/
def Lemma9 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K C : ℝ, ∀ (q : ℕ) (ε : ℝ), 0 < ε →
    (ε ≤ 1 / 2 →
      ((kitaevProgram 1 q (reps K 1 ε)).calls () Call.fwd : ℝ) ≤ C * Real.log (1 / ε) ∧
      (Circuit.size (kitaevProgram 1 q (reps K 1 ε)) : ℝ) ≤ C * Real.log (1 / ε)) ∧
    ∀ (U : Op q) (W : Unit → Op (1 + q)) (ξ : State q) (φ : ℝ), Setup9 q U W ξ φ → ‖ξ‖ = 1 →
      1 - ε ≤ ∑ z ∈ Finset.univ.filter (fun z : Qubits (2 * 1 * reps K 1 ε) =>
          circDist (gridEst (grid δ) (reps K 1 ε) z 0 - φ) ≤ δ),
        outcomeProb 1 q (reps K 1 ε) W ξ z

/-- **Kit Lemma 10, with the localization before it.** There are constants `K` and `C` such that,
for every `l ≥ 1`, every `q` and every `ϵ > 0`, the program with `s = ⌈K log(4l/ϵ)⌉` repetitions,
whose device is `U^{[0,r]}`, `r = 2^l − 1`, has these properties for every unitary `U` and every
unit eigenvector `ξ`, `U|ξ⟩ = exp(2πiφ)|ξ⟩`:
* for each `j < l`, the eight-interval localization `t/8` of `2^jφ (mod 1)` is wrong (`2^jφ mod 1`
  is not in `[(t−1)/8, (t+1)/8]`) with probability at most `ϵ/l`;
* the output `kitaevEstimate` is within `2^{−l−2}` of `φ` on the circle with probability at least
  `1 − ϵ`;
* for `ϵ ≤ 1/2`, the device is called at most `C l log(l/ϵ)` times and the program has at most
  `C l log(l/ϵ)` instructions. -/
def Lemma10 : Prop :=
  ∃ K C : ℝ, ∀ (l q : ℕ) (ε : ℝ), 1 ≤ l → 0 < ε →
    (ε ≤ 1 / 2 →
      ((kitaevProgram l q (reps K l ε)).calls () Call.fwd : ℝ) ≤ C * l * Real.log (l / ε) ∧
      (Circuit.size (kitaevProgram l q (reps K l ε)) : ℝ) ≤ C * l * Real.log (l / ε)) ∧
    ∀ (U : Op q) (W : Unit → Op (l + q)) (ξ : State q) (φ : ℝ), Setup l q U W ξ φ → ‖ξ‖ = 1 →
      (∀ j < l,
        ∑ z ∈ Finset.univ.filter (fun z : Qubits (2 * l * reps K l ε) =>
            1 / 8 < circDist (gridEst 8 (reps K l ε) z j - 2 ^ j * φ)),
          outcomeProb l q (reps K l ε) W ξ z ≤ ε / l) ∧
      1 - ε ≤ ∑ z ∈ Finset.univ.filter (fun z : Qubits (2 * l * reps K l ε) =>
          circDist (kitaevEstimate l (reps K l ε) z - φ) ≤ 1 / 2 ^ (l + 2)),
        outcomeProb l q (reps K l ε) W ξ z

/-- The statement of item `KITAEVPE`. -/
def Statement : Prop :=
  Interference17 ∧ Product ∧ Cost ∧ Reconcile ∧ Lemma9 ∧ Lemma10

end

end QCertBench.KITAEVPE
