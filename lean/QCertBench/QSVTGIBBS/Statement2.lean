import QCertBench.QSVTGIBBS.Statement

/-!
# QSVTGIBBS: the statement, second reading (`Statement2`)

Item `QSVTGIBBS` (`items/QSVTGIBBS/ITEM.md`, reading R12), written 2026-11-10 after Astra's review
`QSVTGIBBS_2026-11-10` (verdict FAIL, blocking finding F1). `Defs.lean` and `Statement.lean` stay
frozen as they were (AGENTS.md rule 1); this file is the item's target from now on. It states; it
proves nothing.

## Why a second reading

`Gibbs` counts the `2l + 1` calls of `A = (C ⊗ I)P` or `A†` in FPAA's program as
`(2l + 1) max(d, 2)` uses of the block-encoding (R8): it proves the counts of `C` and of the program
and bounds their product. A call of `A†` runs `C` backwards, and the inverse of `C`'s one controlled
`U` is a controlled `U†`. GSLW Theorem 56 (p. 48) grants `U`, `U†` and controlled `U`, and item QEVT's
alphabet `QEVT.Sym` has no controlled `U†` (AGENTS.md rule 3). So the product is not a proved count
of uses from the granted access (F1).

## What is stated

`Statement2 = Core ∧ Implement ∧ Budget ∧ Amplify ∧ Gibbs2`: the first four components of `Statement`
unchanged, and `Gibbs2`, which is `Gibbs` with these changes.
* **The inverse circuit.** With `C`, before every input, `Gibbs2` gives a circuit `C'` on the same
  `1 + (1 + a) + s` qubits over `Sym2 a s`: QEVT's symbols and CIRCUIT's fixed bit flip `X`, a gate
  and not a use of the oracle (R12). For every unitary `U`, `C'(U) = C(U)†`; for the inputs of
  `Gibbs`, `A† = P† (C' ⊗ I)`, so a call of `A†` is `P†` after `C'`.
* **Its counts.** `C'` uses `U` and `U†` `max(d, 2)` times together and controlled `U` once:
  `controlled U† = (I ⊗ U†)(X ⊗ I) controlled U (X ⊗ I)` costs two granted calls (F1's comparison).
  So a call of `A` uses the block-encoding `N = max(d, 2)` times and a call of `A†` `N + 1` times.
* **The total.** Counted from the same programs: FPAA's `l + 1` calls of `A` and `l` calls of `A†`
  use the block-encoding `(l + 1)N + l(N + 1) = (2l + 1)N + l` times. For `β ≥ 1` this is at most
  `(3/2) C₀ K' (1 + ε) ln(2/δ) √β ln(1/ε)/√z`, with the constants of `Gibbs` (`l ≤ (2l + 1)N/2`
  since `N ≥ 2`). With `z = 𝒵/n` this is the source's `O(√(n/𝒵) √β log(1/ε))`, for fixed `δ` and
  `ε ≤ 1/2`.
* **Dropped:** `Gibbs`'s bound on the product `(2l + 1) max(d, 2)`, which F1 does not accept as a
  count of uses. Everything else in `Gibbs` is unchanged: the order of choice, the hypotheses, the
  good part, the success probability `1 − δ²`, the phase and the error.

`Gibbs2` adds no hypothesis to `Gibbs`, so `Sanity.lean`'s witnesses cover it too. `Statement.lean`'s
header writes the total as `O((1 + ε) log(2/δ) √(n/z) √β log(1/ε))`; the factor `√n` there is a
misprint for `1/√z` (Astra's F2): its proposition has `1/√z`, as does this file.
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT QCertBench.Query
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The gate symbols of the inverse circuit: item QEVT's symbols (`U`, `U†`, controlled `U`,
`C_ΠNOT`, the Hadamard gate, the controlled phase gate) and CIRCUIT's bit flip `X` (R12). There is
no controlled `U†`. -/
inductive Sym2 (a s : ℕ) : ℕ → Type
  /-- A symbol of item QEVT's alphabet. -/
  | qevt {k : ℕ} (g : QEVT.Sym a s k) : Sym2 a s k
  /-- The bit flip `X` (`CIRCUIT.Gate.X`). -/
  | X : Sym2 a s 1

/-- The matrices of the symbols when the oracle is `U`: `QEVT.Sym.mat U` and `CIRCUIT.Gate.X.mat`. -/
def Sym2.mat {a s : ℕ} (U : Op (a + s)) : ∀ k, Sym2 a s k → Op k
  | k, .qevt g => QEVT.Sym.mat U k g
  | _, .X => Gate.X.mat

section Counts

variable {a s n : ℕ}

/-- The number of `U` instructions. -/
def countU2 (C : Circuit (Sym2 a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .qevt .U => true | _ => false) C

/-- The number of `U†` instructions. -/
def countUdag2 (C : Circuit (Sym2 a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .qevt .Udag => true | _ => false) C

/-- The number of controlled-`U` instructions. -/
def countCU2 (C : Circuit (Sym2 a s) n) : ℕ :=
  Circuit.count (fun _ g => match g with | .qevt .cU => true | _ => false) C

end Counts

/-- **The procedure, second reading** (GSLW p. 59; R12). As `Gibbs`, with an inverse circuit `C'` of
`C` over `Sym2 a s`, chosen with `C`: `C'(U) = C(U)†` for every unitary `U`, `max(d, 2)` uses of `U`
and `U†` together and one controlled `U`, and `A† = P† (C' ⊗ I)`. The `l + 1` calls of `A` and the
`l` calls of `A†` use the block-encoding `(2l + 1) max(d, 2) + l` times, at most
`(3/2) C₀ K' (1 + ε) ln(2/δ) √β ln(1/ε)/√z` for `β ≥ 1`. -/
def Gibbs2 : Prop :=
  ∃ C₀ K K' : ℝ, ∀ (a s : ℕ) (β ε : ℝ), 0 < β → 0 < ε → ε ≤ 1 / 2 →
    ∃ (d : ℕ) (C : Circuit (QEVT.Sym a s) (1 + (1 + a) + s))
      (C' : Circuit (Sym2 a s) (1 + (1 + a) + s)),
      (d : ℝ) ≤ K * Real.sqrt (max (β / 2) (Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      (1 ≤ β → ((max d 2 : ℕ) : ℝ) ≤ K' * Real.sqrt β * Real.log (1 / ε)) ∧
      QEVT.countU C + QEVT.countUdag C = max d 2 - 1 ∧ QEVT.countCU C = 1 ∧
      countU2 C' + countUdag2 C' = max d 2 ∧ countCU2 C' = 1 ∧
      (∀ U : Op (a + s), U ∈ unitaryGroup (Qubits (a + s)) ℂ →
        Circuit.eval (Sym2.mat U) C' = (Circuit.eval (QEVT.Sym.mat U) C)ᴴ) ∧
      ∀ (z δ : ℝ), 0 < z → z ≤ 1 → 0 < δ → δ < 1 →
        ∃ l : ℕ, ((2 * l + 1 : ℕ) : ℝ) ≤ C₀ * (1 + ε) * Real.log (2 / δ) / Real.sqrt z ∧
          (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).calls FPAA.Box.A Call.fwd = l + 1 ∧
          (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).calls FPAA.Box.A Call.inv = l ∧
          (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).calls FPAA.Box.U Call.fwd = 2 * l ∧
          (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).calls FPAA.Box.A Call.fwd *
              (QEVT.countU C + QEVT.countUdag C + QEVT.countCU C) +
            (FPAA.fpaaProgram (1 + (1 + a) + s + s) l δ).calls FPAA.Box.A Call.inv *
              (countU2 C' + countUdag2 C' + countCU2 C') = (2 * l + 1) * max d 2 + l ∧
          (1 ≤ β → (((2 * l + 1) * max d 2 + l : ℕ) : ℝ) ≤
            3 / 2 * (C₀ * K' * (1 + ε) * Real.log (2 / δ) * (Real.sqrt β * Real.log (1 / ε)) /
              Real.sqrt z)) ∧
          ∀ (εU : ℝ) (H : Op s) (U : Op (a + s)) (P : Op (1 + (1 + a) + s + s))
            (O : Op (1 + (1 + a) + s + s + 1)),
            BLOCKENC.IsBlockEncoding 1 a εU H U → H.IsHermitian → ‖H‖ ≤ 1 →
            z ≤ partZ H β / 2 ^ s → ε + 8 * (1 + ε) * d * Real.sqrt εU ≤ Real.sqrt z / 2 →
            P ∈ unitaryGroup (Qubits (1 + (1 + a) + s + s)) ℂ →
            act P (ket 0) = lift (1 + (1 + a)) s (bell s) →
            FPAA.IsOracle (goodSub (1 + (1 + a)) s) O →
            (DENSITY.kron (Circuit.eval (QEVT.Sym.mat U) C) 1 * P)ᴴ =
              Pᴴ * DENSITY.kron (Circuit.eval (Sym2.mat U) C') 1 ∧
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

/-- The statement of item `QSVTGIBBS`, second reading: `Statement` with `Gibbs2` for `Gibbs`. -/
def Statement2 : Prop :=
  Core ∧ Implement ∧ Budget ∧ Amplify ∧ Gibbs2

end

end QCertBench.QSVTGIBBS
