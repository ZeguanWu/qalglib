import QCertBench.HUBBARDGEN.Model

/-!
# HUBBARDGEN: the statement

Item `HUBBARDGEN` (`items/HUBBARDGEN/ITEM.md`), library block `hubbardmbqc` (family MBSIM), third of three
parts (scope option C, 2026-11-16): the Hubbard chain's measurement pattern for every `N ≥ 2` and `M ≥ 1`.
The definitions are in `QCertBench.HUBBARDGEN.Model`, whose header records the model, and in items
HUBBARDMBQC (the panels, sums, angles, gates, `hubbardStep`, `gU`), HUBBARDEND (`vProd`, (S57)),
KITAEVMBQC (`phiM`, `slcsCount`, `ccsCount`), KITAEVGEN (`ExpsN`, `uSigmaN`) and KITAEVCHAIN (`OPat`,
`gluedVerts`, `gluedEdges`). This file states; it proves nothing.

Source: LQRSS22 = arXiv:2110.14642v2, main text §IV, Eqs. (5)–(7), Fig. 2(b) (p. 4), Table I (p. 5);
Supplemental Material §III.B, Eqs. (S54)–(S97), Figs. S5–S6 (SM pp. 9–13, PDF pp. 16–20), §V.B (SM p. 15,
PDF p. 22).

## What is stated (reading choices in `ITEM.md`)

* `Chain`: for every `N ≥ 2`, `M ≥ 1`, `w > 0`, `U`, `t` and every outcome string, the pattern of Fig. 2(b) /
  Fig. S5 (panels `V_g^{(1)}, …, V_g^{(N−2)}`, `W_g^{(N−1)}`; `W_g^{(1)}` for `N = 2`), repeated `M` times and
  glued at the shared qubits (MBS-15), measured at the angles of Eq. (7)/(S60)/(S87) with the sums
  (S61)–(S73), (S88)–(S90) and (S91)–(S97) (MBS-18's correction, the step-to-step propagation), realizes
  `U_Σ U_g^M`, `U_g` the Trotter step Eq. (6) (`hubbardStep`), up to a factor independent of the input; and
  every nonzero input gives a nonzero output (MBS-9).
* `GlobalPhase`: the first-order Trotter step of `exp(−iH_H t)` with every term of the qubit form of `H_H`
  (`hubbardExact`) is `e^{−iτNU/4} U_g`; the phase is the product of `e^{−iτU/4}` from the on-site identity
  terms `(U/4) I` of the `N` sites, which Eq. (6) leaves out.
* `ChainExact`: the same pattern realizes `U_Σ` times the `M`-th power of that exact Trotter step: the
  global phase goes into the factor `μ` of `Realizes`.
* `Adaptive`: the direction of every qubit depends only on outcomes of qubits measured in earlier rounds
  (Eq. (7): `S_θ` collects measurement outcomes).
* `Counts` (Table I; SM §V.B; MBS-8 (e)): `(158N − 144)M + 2N` qubits and `(158N − 144)M` measured;
  `(156N − 144)M` measurements on the square-lattice cluster (the `2N` step inputs per step not counted) and
  `(34N − 32)M` on the compactified cluster (the measurements off `x̂`), with item KITAEVMBQC's `slcsCount`
  and `ccsCount`.

Not stated (`ITEM.md`): the Trotter error (MBS-4); the circuit gate counts and runtime (MBS-5); the numerics
(MBS-6); the realization on an actual compactified cluster, and any `R_zzz` compactification (as in
KITAEVGEN's R11).
-/

namespace QCertBench.HUBBARDGEN

open Matrix QCertBench.CIRCUIT QCertBench.GADGETTHM QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN
  QCertBench.KITAEVGEN QCertBench.HUBBARDMBQC

noncomputable section

/-- **The Hubbard chain's measurement pattern for every `N` and `M`** (main text p. 4: "The Hubbard chain
measurement pattern can also be concatenated to time-evolve larger `N` or `M`"; SM §III.B, Eqs. (S57)–(S97),
Figs. S5–S6): for `N ≥ 2`, `M ≥ 1`, `w > 0`, every `U`, `t` and every outcome string `s`, the `M`-step pattern
on the glued graph (`hPat`, directions `hChainDir`) realizes `U_Σ U_g^M`, with `U_g` the Trotter step Eq. (6)
(item HUBBARDMBQC's `hubbardStep`, `φ_M = wt/M`, `g_U = U/(2w)`) and `U_Σ` the byproduct after the `M` steps
(`hExps s M`), up to a factor independent of the input; and every nonzero input gives a nonzero output
(issue MBS-9). -/
def Chain : Prop :=
  ∀ (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) (w U t : ℝ), 0 < w → ∀ s : HQ → Fin 2,
    (hPat N M hN hM).Realizes (hChainDir N (phiM w t M) (gU w U) s) s
        (uSigmaN (2 * N) (hExps N s M) * hubbardStep N w U t M ^ M) ∧
      ∀ ψ : State (2 * N), ψ ≠ 0 →
        (hPat N M hN hM).output (hChainDir N (phiM w t M) (gU w U) s) s ψ ≠ 0

/-- **Eq. (6) and the exact first-order Trotter step differ by a global phase** (main text p. 4; item
JORDANWIGNER's `TrotterFactors`): for `w ≠ 0`, `M ≥ 1` and `τ = t/M`, the product of `e^{−iτh}` over the terms
`h` of the qubit form of `H_H`, in the order of Eq. (6) (`hubbardExact`), is `e^{−iτNU/4}` times Eq. (6)
(`hubbardStep`). The phase is `∏_{j=1}^N e^{−iτU/4}`, from the on-site identity terms `(U/4) I`. -/
def GlobalPhase : Prop :=
  ∀ (N : ℕ) (w U t : ℝ) (M : ℕ), w ≠ 0 → 1 ≤ M →
    hubbardExact N w U t M =
      Complex.exp (-(Complex.I * ((t / M : ℝ) : ℂ) * (N : ℂ) * (U : ℂ) / 4)) • hubbardStep N w U t M

/-- **The pattern realizes the exact Trotter product, up to the global phase** (which goes into the
input-independent factor of `Realizes`): under the hypotheses of `Chain`, the `M`-step pattern realizes
`U_Σ (hubbardExact)^M`. -/
def ChainExact : Prop :=
  ∀ (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) (w U t : ℝ), 0 < w → ∀ s : HQ → Fin 2,
    (hPat N M hN hM).Realizes (hChainDir N (phiM w t M) (gU w U) s) s
      (uSigmaN (2 * N) (hExps N s M) * hubbardExact N w U t M ^ M)

/-- **The pattern is adaptive** (Eq. (7)): the direction of every qubit of the `M`-step pattern depends
only on the outcomes of qubits of the pattern measured in earlier rounds (`hChainRank`). -/
def Adaptive : Prop :=
  ∀ (N M : ℕ) (φ g : ℝ) (s s' : HQ → Fin 2) (a : HQ), a ∈ hVerts N M →
    (∀ b ∈ hVerts N M, hChainRank N b < hChainRank N a → s b = s' b) →
      hChainDir N φ g s a = hChainDir N φ g s' a

/-- **The measurement counts** (Table I; SM §V.B: "The total measurement count is
`154 + 156(N − 3) + 170 = 156N − 144`. `M`-times repetition produces `(156N − 144)M`", and the compactified
count "`34 + 36(N − 3) + 38 − 2(N − 2) = 34N − 32`. `M`-times repetition produces `(34N − 32)M`"; for `N = 2`,
168 and 36), computed from the `M`-step pattern of `Chain`: `(158N − 144)M + 2N` qubits and `(158N − 144)M`
measured; `(156N − 144)M` on the square-lattice cluster (the measured qubits less the `2NM` step inputs,
MBS-8 (e)) and `(34N − 32)M` on the compactified cluster (the measurements off `x̂`). -/
def Counts : Prop :=
  ∀ (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M),
    (hVerts N M).card = (158 * N - 144) * M + 2 * N ∧
    ((hGateN N M hN hM).CI ∪ (hGateN N M hN hM).CM).card = (158 * N - 144) * M ∧
    slcsCount (hGateN N M hN hM) (fun a => (a : HQ) ∈ hChainInputs N M) = (156 * N - 144) * M ∧
    ccsCount (hGateN N M hN hM) (fun a => hChainAdaptive N a) = (34 * N - 32) * M

/-- The statement of item `HUBBARDGEN` (block `hubbardmbqc`, every `N ≥ 2` and `M ≥ 1`). -/
def Statement : Prop :=
  Chain ∧ GlobalPhase ∧ ChainExact ∧ Adaptive ∧ Counts

end

end QCertBench.HUBBARDGEN
