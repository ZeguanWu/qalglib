import QCertBench.KITAEVMBQC.Model

/-!
# KITAEVMBQC: statement

Item `KITAEVMBQC` (`items/KITAEVMBQC/ITEM.md`), library block `kitaevmbqc`, first part (`N = 2`, every
`M`). The definitions are in `QCertBench.KITAEVMBQC.Model`, whose header records the model. This file
states; it proves nothing. `QCertBench.KITAEVMBQC.Main` proves `statement : Statement`.

Source: LQRSS22 = arXiv:2110.14642v2, main text §III, Eqs. (1)–(4), Fig. 2(a) (p. 3), Table I (p. 5);
Supplemental Material §III.A, Eqs. (S30)–(S45), Fig. S3 (SM pp. 6–8, PDF pp. 13–15), §V.A (SM p. 14,
PDF p. 21).

## What is stated (reading choices in `ITEM.md`)

* `TrotterProduct`: Eq. (2)/(S30) is the first-order Trotter product of the qubit form of `H_K` (item
  JORDANWIGNER's `kitaevQubit`): each factor is `e^{−iτh}` (`τ = t/M`) for a term `h` of `H_K`, for every
  `N`.
* `MBQCForm`: Eq. (S32), the MBQC-adaptive form of `U_g` for `N = 2` (by (S31), the Euler decomposition
  of `R_y(λ)` and the merge stated after (S31)).
* `Step`: the pattern of Fig. S3(a) with the angles (S38) and the sums (S39)–(S43), adapted to an
  incoming byproduct `U_Σ`, realizes `U'_Σ U_g U_Σ†` with `U'_Σ` of (S44)–(S45) (RBB03's `Realizes`, item
  CLUSTER2DUNIV: up to a factor independent of the input, which holds the global phase). With no
  incoming byproduct this is (S37)–(S45): `U_Σ Ũ_g` with `Ũ_g = U_g`.
* `Ladder`: Fig. S3(a) repeated `M` times along the information flow realizes `U_Σ U_g^M`, the `M`-step
  first-order Trotter product Eq. (2) up to the output byproduct `U_Σ` computed from the outcomes and a
  global phase, for every `M ≥ 1` and every outcome string; a nonzero input gives a nonzero output
  (issue MBS-9: no outcome string has zero projection).
* `Adaptive`: each measurement direction depends only on outcomes of sites measured in earlier rounds.
* `Counts` (Table I, SM §V.A, MBS-8 (e)): `26M + 2` sites, `26M` measured, `24M` measurements on the
  square-lattice cluster and `13M` on the compactified cluster in the source's convention.

Not stated (`ITEM.md`): general `N ≥ 3` (Figs. S4, (S33)–(S36), (S46)–(S53), the counts `(17N−10)M` and
`(7N−1)M`), which is item KITAEVCHAIN (queue no. 236); the Trotter error (MBS-4); the circuit gate
counts, `N_m/N_g = 1` and the runtime comparison (MBS-5); the numerics (MBS-6); the realization of the
pattern on an actual compactified cluster (COMPACTIFY proves it for the `R_zz` part only).
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN
  QCertBench.CLUSTER2DUNIV

noncomputable section

/-- **Eq. (2) is the first-order Trotter product of `H_K`** (main text p. 3, "The first-order
Trotterized form of `exp(−iH_K t)` is"; SM (S30)), for every `N`: the qubit form of `H_K` (item
JORDANWIGNER's `kitaevQubit`) is the sum of the terms `−w X_j X_{j+1}` (`j = 1, …, N − 1`) and
`−(μ/2) Z_k` (`k = 1, …, N`), and for `w ≠ 0`, `M ≥ 1`, `τ = t/M`, one Trotter step `U_g` is the product of
the `e^{−iτh}` over these terms, the `XX` terms first, each group in increasing order. -/
def TrotterProduct : Prop :=
  ∀ (N : ℕ) (w μ t : ℝ) (M : ℕ), w ≠ 0 → 1 ≤ M →
    kitaevQubit N w μ =
        (∑ j : Fin N, if h : (j : ℕ) + 1 < N then
          (-(w : ℂ)) • pauliString (str2 j ⟨(j : ℕ) + 1, h⟩ 1 1) else 0) +
        ∑ k : Fin N, (-((μ : ℂ) / 2)) • pauliString (str1 k 3) ∧
    trotterStep N w μ t M =
      ((List.finRange N).map fun j : Fin N => if h : (j : ℕ) + 1 < N then
          NormedSpace.exp ((-(Complex.I * ((t / M : ℝ) : ℂ))) •
            ((-(w : ℂ)) • pauliString (str2 j ⟨(j : ℕ) + 1, h⟩ 1 1)))
        else 1).prod *
      ((List.finRange N).map fun k : Fin N =>
          NormedSpace.exp ((-(Complex.I * ((t / M : ℝ) : ℂ))) •
            ((-((μ : ℂ) / 2)) • pauliString (str1 k 3)))).prod

/-- **Eq. (S32)** (SM p. 6, "after some algebra, for `N = 2`"): with `−α = β = γ = π/2`,
`U_g = R_x^{(1)}(−α) R_z^{(1)}(−β) R_x^{(1)}(−γ) R_x^{(2)}(−α) R_z^{(2)}(−β) R_x^{(2)}(−γ) R_zz^{(1,2)}(−2φ_M)
× R_x^{(1)}(2g_μ φ_M + γ) R_z^{(1)}(β) R_x^{(1)}(α) R_x^{(2)}(2g_μ φ_M + γ) R_z^{(2)}(β) R_x^{(2)}(α)`
(one-qubit rotations on a wire: item JORDANWIGNER's `onWire` of item EXACTUNIV's `rxMat`, `rzMat`). -/
def MBQCForm : Prop :=
  ∀ (w μ t : ℝ) (M : ℕ),
    trotterStep 2 w μ t M =
      onWire 0 (rxMat (-αE)) * onWire 0 (rzMat (-βE)) * onWire 0 (rxMat (-γE)) *
        onWire 1 (rxMat (-αE)) * onWire 1 (rzMat (-βE)) * onWire 1 (rxMat (-γE)) *
        rzz (-2 * phiM w t M) *
        onWire 0 (rxMat (2 * gMu w μ * phiM w t M + γE)) * onWire 0 (rzMat βE) *
          onWire 0 (rxMat αE) *
        onWire 1 (rxMat (2 * gMu w μ * phiM w t M + γE)) * onWire 1 (rzMat βE) *
          onWire 1 (rxMat αE)

/-- **One Trotter step on Fig. S3(a)** (SM pp. 7–8, Eqs. (S37)–(S45)): for `w > 0`, `μ ≥ 0`, `M ≥ 1`, every
incoming byproduct `U_Σ = uSigma e` and every outcome string, the pattern of Fig. S3(a) with the angles
(S38) and the sums (S39)–(S43) adapted to `e` realizes `U'_Σ U_g U_Σ†` (item CLUSTER2DUNIV's `Realizes`, up
to a factor independent of the input), with `U_g` the Trotter step (S30) and `U'_Σ` of (S44) with the
exponents (S45) (`stepOut e s`). -/
def Step : Prop :=
  ∀ (w μ t : ℝ) (M : ℕ), 0 < w → 0 ≤ μ → 1 ≤ M → ∀ (e : Exps) (s : Site 2 → Fin 2),
    Realizes kSites kGate (fun a => kDir (phiM w t M) (gMu w μ) e s a) (fun a => s a)
      (uSigma (stepOut e s) * trotterStep 2 w μ t M * (uSigma e)ᴴ)

/-- **The `M`-step pattern** (main text p. 3 and Fig. 2(a); SM §III.A, "repeated `M` times"): for
`w > 0`, `μ ≥ 0`, `M ≥ 1` and every outcome string `s`, Fig. S3(a) repeated `M` times along the
information flow (`ladder M`, `ladderGate M`, `ladderDir`) realizes `U_Σ [R_xx^{(1,2)}(−2φ_M)
R_z^{(1)}(−2g_μ φ_M) R_z^{(2)}(−2g_μ φ_M)]^M`, the `M`-step Trotter product Eq. (2), with the output
byproduct `U_Σ` of the last step (`kExps s M`), up to a factor independent of the input (which holds the
global phase); and every nonzero input gives a nonzero output (issue MBS-9). -/
def Ladder : Prop :=
  ∀ (w μ t : ℝ) (M : ℕ) (hM : 1 ≤ M), 0 < w → 0 ≤ μ → ∀ s : Site 2 → Fin 2,
    Realizes (ladder M) (ladderGate M hM) (fun a => ladderDir (phiM w t M) (gMu w μ) s a)
        (fun a => s a) (uSigma (kExps s M) * trotterStep 2 w μ t M ^ M) ∧
      ∀ ψ : State 2, ψ ≠ 0 →
        gadgetOut (ladder M) (ladderGate M hM) (fun a => ladderDir (phiM w t M) (gMu w μ) s a)
          (fun a => s a) ψ ≠ 0

/-- **The pattern is adaptive** (Eq. (4): `S_θ` "accumulates all measurement outcomes during
single-qubit measurements"): the direction of every site of the `M`-step pattern depends only on the
outcomes of sites of the pattern measured in earlier rounds (`measRank`). -/
def Adaptive : Prop :=
  ∀ (M : ℕ) (φ g : ℝ) (s s' : Site 2 → Fin 2) (a : Site 2), a ∈ ladder M →
    (∀ p ∈ ladder M, measRank p < measRank a → s p = s' p) →
      ladderDir φ g s a = ladderDir φ g s' a

/-- **The measurement counts** (Table I, `N = 2`; SM §V.A: "For `N = 2`, … The measurement count is
24", "reduced to 13", "`M`-times repetition produces"), computed from the `M`-step pattern of `Ladder`:
`26M + 2` sites and `26M` measured sites; `24M` on the square-lattice cluster (the measured sites less
the `2M` inputs of the steps, MBS-8 (e)) and `13M` on the compactified cluster (the measurements off
`x̂`). -/
def Counts : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M),
    (ladder M).card = 26 * M + 2 ∧
    ((ladderGate M hM).CI ∪ (ladderGate M hM).CM).card = 26 * M ∧
    slcsCount (ladderGate M hM) (fun a => (a : Site 2) ∈ stepInputs M) = 24 * M ∧
    ccsCount (ladderGate M hM) (fun a => ladderAdaptive a) = 13 * M

/-- The statement of item `KITAEVMBQC` (block `kitaevmbqc`, `N = 2`). -/
def Statement : Prop :=
  TrotterProduct ∧ MBQCForm ∧ Step ∧ Ladder ∧ Adaptive ∧ Counts

end

end QCertBench.KITAEVMBQC
