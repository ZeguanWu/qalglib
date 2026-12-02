import QCertBench.QSVTGIBBS.Defs

/-!
# QSVTGIBBS: the statement

The claims of item `QSVTGIBBS` about the definitions in `QCertBench.QSVTGIBBS.Defs`. Source: GSLW
(arXiv:1806.01838v1) §5.3, p. 59, the Gibbs-sampling paragraph, a sketch without a theorem or an error
analysis (issue GIBBS-2); its steps use GSLW Theorem 56 (item QEVT), Corollary 64 (item APPROXEXP) and
fixed-point amplitude amplification (item FPAA, Yoder–Low–Chuang).

* `Core` (the exact core): `ψ = (e^{−β(H+I)/2} ⊗ I)Φ` has `‖ψ‖² = 𝒵/n`, the first register holds the
  subnormalized Gibbs state `e^{−β(H+I)}/n`, and `ψ/‖ψ‖` purifies the Gibbs state `e^{−βH}/Tr e^{−βH}`.
* `Implement` ("an `ε`-approximation of the map … using Theorem 56 and Corollary 64 with query complexity
  `O(√β log(1/ε))`"): a circuit of item QEVT with the degree of Corollary 64's polynomial at `β/2`,
  `O(√(max(β, log(1/ε)) log(1/ε)))` in general and `O(√β log(1/ε))` for `β ≥ 1`, that block-encodes
  `e^{−β(H+I)/2}` with subnormalization `2(1 + ε)` (Theorem 56 needs `|P| ≤ 1/2`, issue QG-2).
* `Budget` (issue GIBBS-2; a local derivation): an operator error `η` of the map moves the normalized
  state by at most `2η√(n/𝒵)`.
* `Amplify`: item FPAA's program reaches success probability `1 − δ²` with `L = O(log(2/δ)/√w)` calls,
  and its good part is a multiple of the good part of `A|0⟩`.
* `Gibbs` (the procedure): the circuit of `Implement` after any preparation of `|0⟩ ⊗ Φ`, amplified by
  item FPAA's program with `L = O((1 + ε) log(2/δ)/√z)` for a public lower bound `z ≤ 𝒵/n`, gives
  success probability `1 − δ²`, and its normalized good part is, up to a phase, `|0⟩ ⊗ χ` with `χ` within
  `2η√(n/𝒵)` of the purification; the total uses of the block-encoding are `(2l + 1) max(d, 2)`,
  `O((1 + ε) log(2/δ) √(n/z) √β log(1/ε))` for `β ≥ 1`.

## Modeling choices (reading choices in `ITEM.md`)

* `H` is Hermitian on `s` qubits with `‖H‖ ≤ 1` (spectral norm; GSLW: "`‖H‖ ≤ 1`" through Theorem 56's
  `‖A‖ ≤ α` with `α = 1`, issue QEVT-1); `U` is a `(1, a, ε_U)`-block-encoding of `H` (item BLOCKENC).
* `β > 0` for the implementation (Corollary 64), `ε ∈ (0, 1/2]`, `δ ∈ (0, 1)`.
* The preparation of `|0⟩ ⊗ Φ` is any unitary that prepares it; the oracle of the good subspace is any
  oracle in item FPAA's sense; both are existentially available (`Sanity`).
* `A = (C ⊗ I) P` is item FPAA's box `A`; item FPAA's program calls it and its inverse. The total use
  count multiplies FPAA's call counts by item QEVT's counts of `C`; the composite is not flattened into
  one program, and `A†` contains the inverse of `C`'s controlled `U` (issue QG-3).
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT QCertBench.Query
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **The exact core** (GSLW p. 59, with the sign and the `1/n` of issue QG-1): `ψ = (e^{−β(H+I)/2} ⊗ I)Φ`
has `‖ψ‖² = 𝒵/n`, `Tr_B |ψ⟩⟨ψ| = e^{−β(H+I)}/n`, and `ψ/‖ψ‖` purifies the Gibbs state `e^{−βH}/Tr e^{−βH}`. -/
def Core : Prop :=
  ∀ (s : ℕ) (H : Op s), H.IsHermitian → ∀ β : ℝ,
    ‖ideal H β‖ ^ 2 = partZ H β / 2 ^ s ∧
      DENSITY.trB (DENSITY.ketbra (ideal H β)) = (((2 ^ s : ℝ))⁻¹ : ℂ) • shiftedBoltz H β ∧
      DENSITY.IsPurification (PWGIBBS.gibbs H β) (normalize (ideal H β))

/-- **"An `ε`-approximation of the map … using Theorem 56 and Corollary 64 with query complexity
`O(√β log(1/ε))`"**: there are constants such that for `β > 0` and `0 < ε ≤ 1/2` there is a circuit of
item QEVT, with `max(d, 2) − 1` uses of `U` and `U†` and one controlled `U`, where
`d ≤ K √(max(β/2, ln(1/ε)) ln(1/ε))` and, for `β ≥ 1`, `max(d, 2) ≤ K' √β ln(1/ε)`; for every
`(1, a, ε_U)`-block-encoding `U` of a Hermitian `H` with `‖H‖ ≤ 1`, it is a
`(2(1 + ε), 1 + (1 + a), ε + 8(1 + ε) d √ε_U)`-block-encoding of `e^{−β(H+I)/2}`. -/
def Implement : Prop :=
  ∃ K K' : ℝ, ∀ (a s : ℕ) (β ε : ℝ), 0 < β → 0 < ε → ε ≤ 1 / 2 →
    ∃ (d : ℕ) (C : Circuit (QEVT.Sym a s) (1 + (1 + a) + s)),
      (d : ℝ) ≤ K * Real.sqrt (max (β / 2) (Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      (1 ≤ β → ((max d 2 : ℕ) : ℝ) ≤ K' * Real.sqrt β * Real.log (1 / ε)) ∧
      QEVT.countU C + QEVT.countUdag C = max d 2 - 1 ∧ QEVT.countCU C = 1 ∧
      ∀ (εU : ℝ) (H : Op s) (U : Op (a + s)), BLOCKENC.IsBlockEncoding 1 a εU H U →
        H.IsHermitian → ‖H‖ ≤ 1 →
        BLOCKENC.IsBlockEncoding (2 * (1 + ε)) (1 + (1 + a)) (ε + 8 * (1 + ε) * d * Real.sqrt εU)
          (gibbsMap H β) (Circuit.eval (QEVT.Sym.mat U) C)

/-- **The error budget** (issue GIBBS-2; a local derivation): if `‖B − e^{−β(H+I)/2}‖ ≤ η`, then
`‖(B ⊗ I)Φ − ψ‖ ≤ η`, and for `η < √(𝒵/n)` the norm of `(B ⊗ I)Φ` is at least `√(𝒵/n) − η` and its
normalization is within `2η/√(𝒵/n)` of `ψ/‖ψ‖`. -/
def Budget : Prop :=
  ∀ (s : ℕ) (H : Op s), H.IsHermitian → ∀ (β η : ℝ) (B : Op s), ‖B - gibbsMap H β‖ ≤ η →
    ‖act (DENSITY.kron B 1) (bell s) - ideal H β‖ ≤ η ∧
      (η < Real.sqrt (partZ H β / 2 ^ s) →
        Real.sqrt (partZ H β / 2 ^ s) - η ≤ ‖act (DENSITY.kron B 1) (bell s)‖ ∧
        ‖normalize (act (DENSITY.kron B 1) (bell s)) - normalize (ideal H β)‖ ≤
          2 * η / Real.sqrt (partZ H β / 2 ^ s))

/-- **Fixed-point amplitude amplification keeps the good direction**: item FPAA's program with
`L = 2l + 1 ≤ C log(2/δ)/√w` calls `A` `l + 1` times, `A†` `l` times and the oracle `2l` times, and for
every unitary `A`, every oracle for `K` and `λ = ‖P_K A|0⟩‖² ≥ w` it leaves `φ ⊗ |0⟩` with
`‖P_K φ‖² ≥ 1 − δ²` and `P_K φ = c P_K A|0⟩`. -/
def Amplify : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (w δ : ℝ), 0 < w → w ≤ 1 → 0 < δ → δ ≤ 1 →
    ∃ l : ℕ, ((2 * l + 1 : ℕ) : ℝ) ≤ C * (Real.log (2 / δ) / Real.sqrt w) ∧
      (FPAA.fpaaProgram n l δ).calls FPAA.Box.U Call.fwd = 2 * l ∧
      (FPAA.fpaaProgram n l δ).calls FPAA.Box.A Call.fwd = l + 1 ∧
      (FPAA.fpaaProgram n l δ).calls FPAA.Box.A Call.inv = l ∧
      ∀ (A : Op n) (O : Op (n + 1)) (K : Submodule ℂ (State n)),
        A ∈ unitaryGroup (Qubits n) ℂ → FPAA.IsOracle K O →
        w ≤ ROT2.succProb K (act A (ket 0)) →
        ∃ (φ : State n) (c : ℂ),
          (FPAA.fpaaProgram n l δ).run (FPAA.boxes A O) (ket 0) = tensor φ (ket (0 : Qubits 1)) ∧
            1 - δ ^ 2 ≤ ROT2.succProb K φ ∧ ROT2.good K φ = c • ROT2.good K (act A (ket 0))

/-- **The procedure** (GSLW p. 59): constants first; then `a, s, β, ε` and a circuit `C` of item QEVT;
then the public lower bound `z ≤ 𝒵/n` and `δ`, and FPAA's program for `A = (C ⊗ I)P`; then `H`, `U`, the
preparation `P` of `|0⟩ ⊗ Φ` and the oracle. With `η = ε + 8(1 + ε) d √ε_U ≤ √z/2`:
* `P_K A|0⟩ = |0⟩ ⊗ (block(C) ⊗ I)Φ`, whose norm is within `η/(2(1 + ε))` of `√(𝒵/n)/(2(1 + ε))`;
* the program leaves `φ ⊗ |0⟩` with `‖P_K φ‖² ≥ 1 − δ²`, and `P_K φ/‖P_K φ‖ = u (|0⟩ ⊗ χ)` with `|u| = 1`
  and `‖χ − ψ/‖ψ‖‖ ≤ 2η/√(𝒵/n)`;
* `L = 2l + 1 ≤ C₀ (1 + ε) ln(2/δ)/√z`, and the `2l + 1` calls of `A` or `A†` use the block-encoding
  `(2l + 1) max(d, 2)` times, at most `C₀ K' (1 + ε) ln(2/δ) √β ln(1/ε)/√z` for `β ≥ 1`. -/
def Gibbs : Prop :=
  ∃ C₀ K K' : ℝ, ∀ (a s : ℕ) (β ε : ℝ), 0 < β → 0 < ε → ε ≤ 1 / 2 →
    ∃ (d : ℕ) (C : Circuit (QEVT.Sym a s) (1 + (1 + a) + s)),
      (d : ℝ) ≤ K * Real.sqrt (max (β / 2) (Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      (1 ≤ β → ((max d 2 : ℕ) : ℝ) ≤ K' * Real.sqrt β * Real.log (1 / ε)) ∧
      QEVT.countU C + QEVT.countUdag C = max d 2 - 1 ∧ QEVT.countCU C = 1 ∧
      ∀ (z δ : ℝ), 0 < z → z ≤ 1 → 0 < δ → δ < 1 →
        ∃ l : ℕ, ((2 * l + 1 : ℕ) : ℝ) ≤ C₀ * (1 + ε) * Real.log (2 / δ) / Real.sqrt z ∧
          (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).calls FPAA.Box.A Call.fwd = l + 1 ∧
          (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).calls FPAA.Box.A Call.inv = l ∧
          (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).calls FPAA.Box.U Call.fwd = 2 * l ∧
          (1 ≤ β → ((2 * l + 1) * max d 2 : ℕ) ≤
            C₀ * K' * (1 + ε) * Real.log (2 / δ) * (Real.sqrt β * Real.log (1 / ε)) /
              Real.sqrt z) ∧
          ∀ (εU : ℝ) (H : Op s) (U : Op (a + s)) (P : Op (1 + (1 + a) + s + s))
            (O : Op (1 + (1 + a) + s + s + 1)),
            BLOCKENC.IsBlockEncoding 1 a εU H U → H.IsHermitian → ‖H‖ ≤ 1 →
            z ≤ partZ H β / 2 ^ s → ε + 8 * (1 + ε) * d * Real.sqrt εU ≤ Real.sqrt z / 2 →
            P ∈ unitaryGroup (Qubits (1 + (1 + a) + s + s)) ℂ →
            act P (ket 0) = lift (1 + (1 + a)) s (bell s) →
            FPAA.IsOracle (goodSub (1 + (1 + a)) s) O →
            ROT2.good (goodSub (1 + (1 + a)) s)
                (act (DENSITY.kron (Circuit.eval (QEVT.Sym.mat U) C) 1 * P) (ket 0)) =
              lift (1 + (1 + a)) s
                (act (DENSITY.kron (BLOCKENC.block (Circuit.eval (QEVT.Sym.mat U) C)) 1) (bell s)) ∧
            |2 * (1 + ε) * ‖ROT2.good (goodSub (1 + (1 + a)) s)
                (act (DENSITY.kron (Circuit.eval (QEVT.Sym.mat U) C) 1 * P) (ket 0))‖ -
              Real.sqrt (partZ H β / 2 ^ s)| ≤ ε + 8 * (1 + ε) * d * Real.sqrt εU ∧
            ∃ φ : State (1 + (1 + a) + s + s),
              (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).run
                  (FPAA.boxes (DENSITY.kron (Circuit.eval (QEVT.Sym.mat U) C) 1 * P) O) (ket 0) =
                tensor φ (ket (0 : Qubits 1)) ∧
              1 - δ ^ 2 ≤ ROT2.succProb (goodSub (1 + (1 + a)) s) φ ∧
              ∃ (u : ℂ) (χ : State (s + s)), ‖u‖ = 1 ∧
                normalize (ROT2.good (goodSub (1 + (1 + a)) s) φ) = u • lift (1 + (1 + a)) s χ ∧
                ‖χ - normalize (ideal H β)‖ ≤
                  2 * (ε + 8 * (1 + ε) * d * Real.sqrt εU) / Real.sqrt (partZ H β / 2 ^ s)

/-- The theorem of item `QSVTGIBBS`. -/
def Statement : Prop :=
  Core ∧ Implement ∧ Budget ∧ Amplify ∧ Gibbs

end

end QCertBench.QSVTGIBBS
