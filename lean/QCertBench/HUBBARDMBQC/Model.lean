import QCertBench.KITAEVGEN.Model

/-!
# HUBBARDMBQC: the Hubbard chain's measurement pattern (definitions)

Item `HUBBARDMBQC` (`items/HUBBARDMBQC/ITEM.md`), library block `hubbardmbqc` (family MBSIM). This file
only defines; `QCertBench.HUBBARDMBQC.Statement` states the claims. These are the shared definitions of the
Hubbard target (scope option C of 2026-11-16, `items/HUBBARDMBQC/SCOPE_2026-11-16.md`): this item claims
panel Fig. S5(a); items 238 (HUBBARDEND: Fig. S5(b), (S57)) and 239 (HUBBARDGEN: the chain for every `N`,
`M`) use the same definitions, so every definition below is part of the frozen statement.

## Sources

* S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, arXiv:2110.14642v2 (library source
  `LQRSS22`): main text §IV, Eqs. (5)–(7), Fig. 2(b) (pp. 3–4); Table I (p. 5). Supplemental Material
  (SM page `k` is PDF page `k + 7`): §III.B, Eqs. (S54)–(S97), Figs. S5–S6 (SM pp. 9–13); §V.B (SM p. 15).
* R. Raussendorf, D. E. Browne, H. J. Briegel, arXiv:quant-ph/0301052v2 (`RBB03`): Scheme 1 and the
  concatenation of gate simulations (item KITAEVCHAIN's framework).

Formulas checked against rendered PDF pages on 2026-11-16: Fig. S5 and its key at 400 dpi (PDF p. 17),
(S58)–(S73) at 220 dpi (PDF pp. 17–18), (S72)–(S90) at 220 and 300 dpi (PDF p. 19), (S90)–(S97) and
Fig. S6 at 220 and 400 dpi (PDF p. 20).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Panels.** Fig. S5(a) (`V_g^{(j)}`, `vSites`, 165 drawn sites) and Fig. S5(b) (`W_g^{(N−1)}`,
  `wSites`, 179), in the coordinates `(c, r)` of the figure (item ZZPATTERN's `sq c r`). A panel acts on
  the paper's qubits `(j_1, j_2, j_3, j_4) = (2j − 1, 2j, 2j + 1, 2j + 2)`, its local wires `0, 1, 2, 3`.
* **Information flow inside a panel.** The drawn sites `(15,3)`, `(39,1)`, `(33,5)` (inputs at the end of
  a red arrow) are the same qubits as `(11,3)`, `(23,1)`, `(29,5)` (`hMerge`).
* **Angles** (Eq. (7), (S60), (S87)): the boxes with symbols (`vSymbols`, `wSymbols`) are measured in the
  `x`–`y` plane at `P_θ · value`, `P_θ = (−1)^{S_θ}`, with the values `ψ^r ∈ {±α, ±β, ±γ, ±λ}`,
  `χ̄^± = ±P(λ + α)`, `φ̄^± = ±P[g_Uφ_M + (1 ± 1)γ/2]`, `φ̄^±_{j,k,l} = −Pφ_M`, `φ̄_{j,k} = −Pg_Uφ_M`, and
  `−λ = −α = β = γ = π/2`; every other qubit along `x̂`.
* **The sums** are (S61)–(S73), (S88)–(S90) as printed, one `def` per printed line, with:
  - (S89) read with the prefix `S^{(N−1)}_{ψ̄^{−3}_{2N}}` given by (S72) for `j = N − 1` (issue MBS-13);
  - the byproduct `f` that enters the panel (exponents `f.z w`, `f.x w` on its local wire `w`) added by
    Pauli propagation: to the first sum of each hierarchy, `f.z w` for the `R_x`-type angles and
    `f.x w` for the `R_z`-type ones (so every later sum of that hierarchy gains it once, as (S94)–(S97)),
    and the `X` exponents of its wires to the multi-qubit angles (as (S91)–(S93), and also to (S63),
    (S64), which (S91)–(S97) omit, issue MBS-18).
* **Byproducts** after a panel (`panelOut`): (S74)–(S82) for Fig. S5(a), with (S83)–(S86) for Fig. S5(b);
  the entering byproduct is item KITAEVGEN's `ExpsN` read on the panel's wires, its operator `uSigmaN 4`.
* **A panel as a pattern** (`panelPat`, item KITAEVCHAIN's `OPat`): the drawn sites with their lattice
  edges (MBS-8 (c)), placed by `hMerge` (item KITAEVCHAIN's `Panel`, MBS-15); inputs `(1,1)`, `(5,3)`,
  `(1,5)`, `(21,7)` and outputs `(47,3)`, `(47,1)` and `(39,5)`, `(43,7)` (Fig. S5(a)) or `(47,7)`, `(47,5)`
  (Fig. S5(b)), in the order of the wires (the labels of Fig. S5 before the red X, which relabels).
  Outcomes and directions are functions on the qubits; the sums read the outcome of the drawn site `p`
  as that of its qubit `hMerge p`.
* **Gates**: (S58) (`vGate`), (S59) (`wGate`), on four consecutive wires `i, …, i + 3` of `n`.
* **The Trotter step** (Eq. (6), (S54); MBS-8 (b), MBS-17): the hopping factors
  `R_xzx^{(k)}(φ_M) R_yzy^{(k)}(φ_M)` in the time order `k = 1, …, 2N − 2` (`k = 1` first), then the
  on-site factors `R_zz^{(2j−1,2j)}(g_Uφ_M) R_z^{(2j−1)}(g_Uφ_M) R_z^{(2j)}(g_Uφ_M)`; item JORDANWIGNER's
  `pauliRot` of the strings, as in its claim `TrotterFactors`.
-/

namespace QCertBench.HUBBARDMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN
  QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN QCertBench.KITAEVGEN
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## The panels of Fig. S5 -/

/-- Row `r`, columns `a, …, b` of Fig. S5. -/
def seg (r a b : ℤ) : Finset (Site 2) :=
  (Finset.Icc a b).image fun c => sq c r

/-- **The 165 drawn sites of Fig. S5(a)** (`V_g^{(j)}`): row 1, columns 1–23 and 39–47; row 2, columns
6–9, 16–19, 44–45; row 3, columns 5–11 and 15–47; row 4, columns 6–9, 16–19, 24–27, 34–37; row 5,
columns 1–29 and 33–39; row 6, columns 24–27, 34–37; row 7, columns 21–43. -/
def vSites : Finset (Site 2) :=
  seg 1 1 23 ∪ seg 1 39 47 ∪ seg 2 6 9 ∪ seg 2 16 19 ∪ seg 2 44 45 ∪ seg 3 5 11 ∪ seg 3 15 47 ∪
    seg 4 6 9 ∪ seg 4 16 19 ∪ seg 4 24 27 ∪ seg 4 34 37 ∪ seg 5 1 29 ∪ seg 5 33 39 ∪ seg 6 24 27 ∪
    seg 6 34 37 ∪ seg 7 21 43

/-- **The 179 drawn sites of Fig. S5(b)** (`W_g^{(N−1)}`): Fig. S5(a) with row 5, columns 40–47; row 6,
columns 44–45; row 7, columns 44–47. -/
def wSites : Finset (Site 2) :=
  vSites ∪ seg 5 40 47 ∪ seg 6 44 45 ∪ seg 7 44 47

/-- **The drawn sites of a panel**: Fig. S5(b) when `last` (`W_g^{(N−1)}`, the last panel of a step),
Fig. S5(a) otherwise (`V_g^{(j)}`). -/
def hSites (last : Bool) : Finset (Site 2) :=
  if last then wSites else vSites

/-- **Information flow inside a panel**: the input at the end of each red arrow of Fig. S5 is the qubit at
its start, `(15,3) ↦ (11,3)`, `(39,1) ↦ (23,1)`, `(33,5) ↦ (29,5)`; every other site is its own qubit. -/
def hMerge (p : Site 2) : Site 2 :=
  if p = sq 15 3 then sq 11 3 else if p = sq 39 1 then sq 23 1 else if p = sq 33 5 then sq 29 5 else p

/-- **The 34 boxes with symbols of Fig. S5(a)**, measured in the `x`–`y` plane. -/
def vSymbols : Finset (Site 2) :=
  {sq 2 1, sq 3 1, sq 4 1, sq 12 1, sq 13 1, sq 14 1, sq 22 1, sq 41 1, sq 44 2,
    sq 7 3, sq 17 3, sq 22 3, sq 30 3, sq 31 3, sq 32 3, sq 40 3, sq 41 3, sq 42 3,
    sq 2 5, sq 3 5, sq 4 5, sq 12 5, sq 13 5, sq 14 5, sq 22 5, sq 25 5, sq 35 5,
    sq 22 7, sq 30 7, sq 31 7, sq 32 7, sq 40 7, sq 41 7, sq 42 7}

/-- **The 36 boxes with symbols of Fig. S5(b)**: those of Fig. S5(a) (with `φ̄^+_{2N}` at `(40,7)` in place of
`ψ̄^3_{2j+2}`), `φ̄^−_{2N−1}` at `(41,5)` and `φ̄_{2N−1,2N}` at `(44,6)`. -/
def wSymbols : Finset (Site 2) :=
  vSymbols ∪ {sq 41 5, sq 44 6}

/-- The boxes with symbols of a panel (`last`: Fig. S5(b)). -/
def hSymbols (last : Bool) : Finset (Site 2) :=
  if last then wSymbols else vSymbols

/-! ## The outcome sums (S61)–(S73), (S88)–(S90)

For one panel: `t p` is the outcome of its drawn site `p` (the paper's `s^{(j)}_p`), and `f` the byproduct
that enters it, `f.z w`, `f.x w` on its local wire `w` (`w = 0, 1, 2, 3` for the paper's `2j − 1, …, 2j + 2`).
Each `def` is one printed line; the terms in `f` are the propagated byproduct. -/

section Sums

variable (f : ExpsN) (t : Site 2 → Fin 2)

/-- (S61) `S_{φ̄^−_{2j−1,2j,2j+1}} = s(2,1)+s(2,5)+s(4,1)+s(4,5)+s(6,1)+s(6,3)+s(6,5)+s(8,1)+s(8,5)+s(9,2)+s(9,4)`,
plus `f.x` on wires 0, 1, 2 ((S91) for wires 0, 1). -/
def sPhiM012 : Fin 2 :=
  t (sq 2 1) + t (sq 2 5) + t (sq 4 1) + t (sq 4 5) + t (sq 6 1) + t (sq 6 3) + t (sq 6 5) +
    t (sq 8 1) + t (sq 8 5) + t (sq 9 2) + t (sq 9 4) + (f.x 0 + f.x 1 + f.x 2)

/-- (S62) `S_{φ̄^+_{2j−1,2j,2j+1}}`, as printed, plus `f.x` on wires 0, 1, 2 ((S92) for wires 0, 1). -/
def sPhiP012 : Fin 2 :=
  t (sq 2 1) + t (sq 2 5) + t (sq 4 1) + t (sq 4 5) + t (sq 6 1) + t (sq 6 3) + t (sq 6 5) +
    t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 10 1) + t (sq 10 3) + t (sq 10 5) + t (sq 12 1) +
    t (sq 12 5) + t (sq 14 1) + t (sq 14 5) + t (sq 16 1) + t (sq 16 3) + t (sq 16 5) + t (sq 18 1) +
    t (sq 18 5) + t (sq 19 2) + t (sq 19 4) + (f.x 0 + f.x 1 + f.x 2)

/-- (S63) `S_{φ̄^−_{2j,2j+1,2j+2}}`, as printed, plus `f.x` on wires 1, 2, 3 (not in (S91)–(S97); issue
MBS-18). -/
def sPhiM123 : Fin 2 :=
  t (sq 2 5) + t (sq 4 5) + t (sq 6 3) + t (sq 6 5) + t (sq 7 2) + t (sq 8 1) + t (sq 8 5) +
    t (sq 9 4) + t (sq 10 1) + t (sq 10 3) + t (sq 12 1) + t (sq 14 1) + t (sq 16 1) + t (sq 16 3) +
    t (sq 17 4) + t (sq 18 1) + t (sq 18 5) + t (sq 19 2) + t (sq 20 3) + t (sq 20 5) + t (sq 22 3) +
    t (sq 22 5) + t (sq 22 7) + t (sq 24 3) + t (sq 24 5) + t (sq 24 7) + t (sq 26 3) + t (sq 26 7) +
    t (sq 27 4) + t (sq 27 6) + (f.x 1 + f.x 2 + f.x 3)

/-- (S64) `S_{φ̄^+_{2j,2j+1,2j+2}}`, as printed, plus `f.x` on wires 1, 2, 3 (issue MBS-18). -/
def sPhiP123 : Fin 2 :=
  t (sq 2 5) + t (sq 4 5) + t (sq 6 3) + t (sq 6 5) + t (sq 7 2) + t (sq 8 1) + t (sq 8 5) +
    t (sq 9 4) + t (sq 10 1) + t (sq 10 3) + t (sq 12 1) + t (sq 14 1) + t (sq 16 1) + t (sq 16 3) +
    t (sq 17 4) + t (sq 18 1) + t (sq 18 5) + t (sq 19 2) + t (sq 20 3) + t (sq 20 5) + t (sq 22 3) +
    t (sq 22 5) + t (sq 22 7) + t (sq 24 3) + t (sq 24 5) + t (sq 24 7) + t (sq 26 3) + t (sq 26 5) +
    t (sq 26 7) + t (sq 28 3) + t (sq 28 5) + t (sq 28 7) + t (sq 30 3) + t (sq 30 7) + t (sq 32 3) +
    t (sq 32 7) + t (sq 34 3) + t (sq 34 5) + t (sq 34 7) + t (sq 36 3) + t (sq 36 7) + t (sq 37 4) +
    t (sq 37 6) + (f.x 1 + f.x 2 + f.x 3)

/-- (S65) `S_{φ̄_{2j−1,2j}}`, as printed, plus `f.x` on wires 0, 1 ((S93)). -/
def sPhi01 : Fin 2 :=
  t (sq 2 1) + t (sq 4 1) + t (sq 6 1) + t (sq 6 3) + t (sq 7 4) + t (sq 8 1) + t (sq 8 5) +
    t (sq 9 2) + t (sq 10 3) + t (sq 10 5) + t (sq 12 5) + t (sq 14 5) + t (sq 16 3) + t (sq 16 5) +
    t (sq 17 2) + t (sq 18 1) + t (sq 18 5) + t (sq 19 4) + t (sq 20 1) + t (sq 20 3) + t (sq 22 1) +
    t (sq 22 3) + t (sq 24 3) + t (sq 25 4) + t (sq 26 5) + t (sq 27 6) + t (sq 28 7) + t (sq 30 7) +
    t (sq 32 7) + t (sq 34 7) + t (sq 35 6) + t (sq 36 5) + t (sq 37 4) + t (sq 38 3) + t (sq 40 1) +
    t (sq 40 3) + t (sq 42 1) + t (sq 42 3) + t (sq 44 1) + t (sq 44 3) + t (sq 45 2) +
    (f.x 0 + f.x 1)

/-- (S66) `S_{ψ̄^{−1}_{2j−1}} = s(1,1)`, plus `f.z 0`. -/
def sPsiM1a : Fin 2 :=
  t (sq 1 1) + f.z 0

/-- (S66) `S_{ψ̄^{−3}_{2j−1}} = S_{ψ̄^{−1}_{2j−1}} + s(3,1)`. -/
def sPsiM3a : Fin 2 :=
  sPsiM1a f t + t (sq 3 1)

/-- (S66) `S_{ψ̄^3_{2j−1}} = S_{ψ̄^{−3}_{2j−1}} + s(5,1)+s(6,2)+s(7,3)+s(8,4)+s(9,5)+s(11,5)`. -/
def sPsi3a : Fin 2 :=
  sPsiM3a f t + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 8 4) + t (sq 9 5) + t (sq 11 5)

/-- (S66) `S_{χ̄^+_{2j−1}} = S_{ψ̄^3_{2j−1}} + s(13,5)`. -/
def sChiPa : Fin 2 :=
  sPsi3a f t + t (sq 13 5)

/-- (S66) `S_{ψ̄^{−4}_{2j−1}} = S_{χ̄^+_{2j−1}} + s(15,5)+s(16,4)+s(17,3)+s(18,2)+s(19,1)+s(21,1)`. -/
def sPsiM4a : Fin 2 :=
  sChiPa f t + t (sq 15 5) + t (sq 16 4) + t (sq 17 3) + t (sq 18 2) + t (sq 19 1) + t (sq 21 1)

/-- (S67) `S_{ψ̄^{−2}_{2j−1}} = s(2,1)`, plus `f.x 0`. -/
def sPsiM2a : Fin 2 :=
  t (sq 2 1) + f.x 0

/-- (S67) `S_{ψ̄^2_{2j−1}} = S_{ψ̄^{−2}_{2j−1}} + s(4,1)+s(6,1)+s(7,2)+s(8,3)+s(9,4)+s(10,5)+s(12,5)`. -/
def sPsi2a : Fin 2 :=
  sPsiM2a f t + t (sq 4 1) + t (sq 6 1) + t (sq 7 2) + t (sq 8 3) + t (sq 9 4) + t (sq 10 5) +
    t (sq 12 5)

/-- (S67) `S_{φ̄^−_{2j−1}} = S_{ψ̄^2_{2j−1}} + s(14,5)+s(16,5)+s(17,4)+s(18,3)+s(19,2)+s(20,1)+s(22,1)+s(40,1)`. -/
def sPhiMa : Fin 2 :=
  sPsi2a f t + t (sq 14 5) + t (sq 16 5) + t (sq 17 4) + t (sq 18 3) + t (sq 19 2) + t (sq 20 1) +
    t (sq 22 1) + t (sq 40 1)

/-- (S68) `S_{ψ̄^4_{2j}}`, as printed, plus `f.z 1`. -/
def sPsi4b : Fin 2 :=
  t (sq 5 3) + t (sq 6 2) + t (sq 6 4) + t (sq 7 1) + t (sq 7 3) + t (sq 7 5) + t (sq 8 2) +
    t (sq 8 4) + t (sq 9 3) + t (sq 15 3) + t (sq 16 2) + t (sq 16 4) + t (sq 17 1) + t (sq 17 3) +
    t (sq 17 5) + t (sq 18 2) + t (sq 18 4) + t (sq 19 3) + t (sq 21 3) + f.z 1

/-- (S68) `S_{χ̄^−_{2j}} = S_{ψ̄^4_{2j}} + s(23,3)+s(24,4)+s(25,5)+s(26,6)+s(27,7)+s(29,7)`. -/
def sChiMb : Fin 2 :=
  sPsi4b f t + t (sq 23 3) + t (sq 24 4) + t (sq 25 5) + t (sq 26 6) + t (sq 27 7) + t (sq 29 7)

/-- (S68) `S_{ψ̄^{−3}_{2j}} = S_{χ̄^−_{2j}} + s(31,7)`. -/
def sPsiM3b : Fin 2 :=
  sChiMb f t + t (sq 31 7)

/-- (S68) `S_{φ̄^+_{2j}} = S_{ψ̄^{−3}_{2j}} + s(33,7)+s(34,6)+s(35,5)+s(36,4)+s(37,3)+s(39,3)`. -/
def sPhiPb : Fin 2 :=
  sPsiM3b f t + t (sq 33 7) + t (sq 34 6) + t (sq 35 5) + t (sq 36 4) + t (sq 37 3) + t (sq 39 3)

/-- (S68) `S_{ψ̄^1_{2j}} = S_{φ̄^+_{2j}} + s(41,3)`. -/
def sPsi1b : Fin 2 :=
  sPhiPb f t + t (sq 41 3)

/-- (S69) `S_{ψ̄^{−2}_{2j}}`, as printed, plus `f.x 1`. -/
def sPsiM2b : Fin 2 :=
  t (sq 6 3) + t (sq 7 2) + t (sq 7 4) + t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 9 2) +
    t (sq 9 4) + t (sq 10 3) + t (sq 16 3) + t (sq 17 2) + t (sq 17 4) + t (sq 18 1) + t (sq 18 3) +
    t (sq 18 5) + t (sq 19 2) + t (sq 19 4) + t (sq 20 3) + t (sq 22 3) + t (sq 24 3) + t (sq 25 4) +
    t (sq 26 5) + t (sq 27 6) + t (sq 28 7) + t (sq 30 7) + f.x 1

/-- (S69) `S_{ψ̄^2_{2j}} = S_{ψ̄^{−2}_{2j}} + s(32,7)+s(34,7)+s(35,6)+s(36,5)+s(37,4)+s(38,3)+s(40,3)`. -/
def sPsi2b : Fin 2 :=
  sPsiM2b f t + t (sq 32 7) + t (sq 34 7) + t (sq 35 6) + t (sq 36 5) + t (sq 37 4) + t (sq 38 3) +
    t (sq 40 3)

/-- (S70) `S_{ψ̄^{−1}_{2j+1}} = s(1,5)`, plus `f.z 2`. -/
def sPsiM1c : Fin 2 :=
  t (sq 1 5) + f.z 2

/-- (S70) `S_{ψ̄^{−3}_{2j+1}} = S_{ψ̄^{−1}_{2j+1}} + s(3,5)`. -/
def sPsiM3c : Fin 2 :=
  sPsiM1c f t + t (sq 3 5)

/-- (S70) `S_{ψ̄^3_{2j+1}} = S_{ψ̄^{−3}_{2j+1}} + s(5,5)+s(6,4)+s(7,3)+s(8,2)+s(9,1)+s(11,1)`. -/
def sPsi3c : Fin 2 :=
  sPsiM3c f t + t (sq 5 5) + t (sq 6 4) + t (sq 7 3) + t (sq 8 2) + t (sq 9 1) + t (sq 11 1)

/-- (S70) `S_{χ̄^+_{2j+1}} = S_{ψ̄^3_{2j+1}} + s(13,1)`. -/
def sChiPc : Fin 2 :=
  sPsi3c f t + t (sq 13 1)

/-- (S70) `S_{ψ̄^{−4}_{2j+1}} = S_{χ̄^+_{2j+1}} + s(15,1)+s(16,2)+s(17,3)+s(18,4)+s(19,5)+s(21,5)`. -/
def sPsiM4c : Fin 2 :=
  sChiPc f t + t (sq 15 1) + t (sq 16 2) + t (sq 17 3) + t (sq 18 4) + t (sq 19 5) + t (sq 21 5)

/-- (S71) `S_{ψ̄^{−2}_{2j+1}} = s(2,5)`, plus `f.x 2`. -/
def sPsiM2c : Fin 2 :=
  t (sq 2 5) + f.x 2

/-- (S71) `S_{ψ̄^2_{2j+1}} = S_{ψ̄^{−2}_{2j+1}} + s(4,5)+s(6,5)+s(7,4)+s(8,3)+s(9,2)+s(10,1)+s(12,1)`. -/
def sPsi2c : Fin 2 :=
  sPsiM2c f t + t (sq 4 5) + t (sq 6 5) + t (sq 7 4) + t (sq 8 3) + t (sq 9 2) + t (sq 10 1) +
    t (sq 12 1)

/-- (S72) `S_{ψ̄^4_{2j+2}} = s(21,7)`, plus `f.z 3`. -/
def sPsi4d : Fin 2 :=
  t (sq 21 7) + f.z 3

/-- (S72) `S_{χ̄^−_{2j+2}} = S_{ψ̄^4_{2j+2}} + s(23,7)+s(24,6)+s(25,5)+s(26,4)+s(27,3)+s(29,3)`. -/
def sChiMd : Fin 2 :=
  sPsi4d f t + t (sq 23 7) + t (sq 24 6) + t (sq 25 5) + t (sq 26 4) + t (sq 27 3) + t (sq 29 3)

/-- (S72) `S_{ψ̄^{−3}_{2j+2}} = S_{χ̄^−_{2j+2}} + s(31,3)`. -/
def sPsiM3d : Fin 2 :=
  sChiMd f t + t (sq 31 3)

/-- (S72) `S_{ψ̄^3_{2j+2}} = S_{ψ̄^{−3}_{2j+2}} + s(33,3)+s(34,4)+s(35,5)+s(36,6)+s(37,7)+s(39,7)`; with (S89)
read by MBS-13, also `S_{φ̄^+_{2N}}` in Fig. S5(b). -/
def sPsi3d : Fin 2 :=
  sPsiM3d f t + t (sq 33 3) + t (sq 34 4) + t (sq 35 5) + t (sq 36 6) + t (sq 37 7) + t (sq 39 7)

/-- (S72) `S_{ψ̄^1_{2j+2}} = S_{ψ̄^3_{2j+2}} + s(41,7)`. -/
def sPsi1d : Fin 2 :=
  sPsi3d f t + t (sq 41 7)

/-- (S73) `S_{ψ̄^{−2}_{2j+2}} = s(22,7)+s(24,7)+s(25,6)+s(26,5)+s(27,4)+s(28,3)+s(30,3)`, plus `f.x 3`. -/
def sPsiM2d : Fin 2 :=
  t (sq 22 7) + t (sq 24 7) + t (sq 25 6) + t (sq 26 5) + t (sq 27 4) + t (sq 28 3) + t (sq 30 3) +
    f.x 3

/-- (S73) `S_{ψ̄^2_{2j+2}} = S_{ψ̄^{−2}_{2j+2}} + s(32,3)+s(34,3)+s(35,4)+s(36,5)+s(37,6)+s(38,7)+s(40,7)`. -/
def sPsi2d : Fin 2 :=
  sPsiM2d f t + t (sq 32 3) + t (sq 34 3) + t (sq 35 4) + t (sq 36 5) + t (sq 37 6) + t (sq 38 7) +
    t (sq 40 7)

/-! ### The byproduct after a panel (S74)–(S86) -/

/-- (S75) `S_{Z_{2j−1}} = S_{ψ̄^{−4}_{2j−1}} + s(39,1)+s(41,1)+s(43,1)+s(44,2)+s(45,3)`. -/
def sZa : Fin 2 :=
  sPsiM4a f t + t (sq 39 1) + t (sq 41 1) + t (sq 43 1) + t (sq 44 2) + t (sq 45 3)

/-- (S76) `S_{X_{2j−1}} = S_{φ̄^−_{2j−1}} + s(42,1)+s(44,1)+s(45,2)+s(46,3)`. -/
def sXa : Fin 2 :=
  sPhiMa f t + t (sq 42 1) + t (sq 44 1) + t (sq 45 2) + t (sq 46 3)

/-- (S77) `S_{Z_{2j}} = S_{ψ̄^1_{2j}} + s(43,3)+s(44,2)+s(45,1)`. -/
def sZb : Fin 2 :=
  sPsi1b f t + t (sq 43 3) + t (sq 44 2) + t (sq 45 1)

/-- (S78) `S_{X_{2j}} = S_{ψ̄^2_{2j}} + s(42,3)+s(44,3)+s(45,2)+s(46,1)`. -/
def sXb : Fin 2 :=
  sPsi2b f t + t (sq 42 3) + t (sq 44 3) + t (sq 45 2) + t (sq 46 1)

/-- (S79) `S_{Z_{2j+1}} = S_{ψ̄^{−4}_{2j+1}} + s(23,5)+s(24,4)+s(24,6)+s(25,3)+s(25,5)+s(25,7)+s(26,4)+s(26,6)
+s(27,5)+s(33,5)+s(34,4)+s(34,6)+s(35,3)+s(35,5)+s(35,7)+s(36,4)+s(36,6)+s(37,5)`. -/
def sZc : Fin 2 :=
  sPsiM4c f t + t (sq 23 5) + t (sq 24 4) + t (sq 24 6) + t (sq 25 3) + t (sq 25 5) + t (sq 25 7) +
    t (sq 26 4) + t (sq 26 6) + t (sq 27 5) + t (sq 33 5) + t (sq 34 4) + t (sq 34 6) + t (sq 35 3) +
    t (sq 35 5) + t (sq 35 7) + t (sq 36 4) + t (sq 36 6) + t (sq 37 5)

/-- (S80) `S_{X_{2j+1}} = S_{ψ̄^2_{2j+1}} + s(14,1)+s(16,1)+s(17,2)+s(18,3)+s(19,4)+s(20,5)+s(22,5)+s(24,5)
+s(25,4)+s(25,6)+s(26,3)+s(26,5)+s(26,7)+s(27,4)+s(27,6)+s(28,5)+s(34,5)+s(35,4)+s(35,6)+s(36,3)+s(36,5)
+s(36,7)+s(37,4)+s(37,6)+s(38,5)`. -/
def sXc : Fin 2 :=
  sPsi2c f t + t (sq 14 1) + t (sq 16 1) + t (sq 17 2) + t (sq 18 3) + t (sq 19 4) + t (sq 20 5) +
    t (sq 22 5) + t (sq 24 5) + t (sq 25 4) + t (sq 25 6) + t (sq 26 3) + t (sq 26 5) + t (sq 26 7) +
    t (sq 27 4) + t (sq 27 6) + t (sq 28 5) + t (sq 34 5) + t (sq 35 4) + t (sq 35 6) + t (sq 36 3) +
    t (sq 36 5) + t (sq 36 7) + t (sq 37 4) + t (sq 37 6) + t (sq 38 5)

/-- (S81) `S_{Z_{2j+2}} = S_{ψ̄^1_{2j+2}}`. -/
def sZd : Fin 2 :=
  sPsi1d f t

/-- (S82) `S_{X_{2j+2}} = S_{ψ̄^2_{2j+2}} + s(42,7)`. -/
def sXd : Fin 2 :=
  sPsi2d f t + t (sq 42 7)

/-- (S83) `S̃_{Z_{2N−1}} = S_{Z_{2N−1}} + s(39,5)+s(41,5)+s(43,5)+s(44,6)+s(45,7)`. -/
def sZcW : Fin 2 :=
  sZc f t + t (sq 39 5) + t (sq 41 5) + t (sq 43 5) + t (sq 44 6) + t (sq 45 7)

/-- (S84) `S̃_{X_{2N−1}} = S_{X_{2N−1}} + s(40,5)+s(42,5)+s(44,5)+s(45,6)+s(46,7)`. -/
def sXcW : Fin 2 :=
  sXc f t + t (sq 40 5) + t (sq 42 5) + t (sq 44 5) + t (sq 45 6) + t (sq 46 7)

/-- (S85) `S̃_{Z_{2N}} = S_{Z_{2N}} + s(43,7)+s(44,6)+s(45,5)`. -/
def sZdW : Fin 2 :=
  sZd f t + t (sq 43 7) + t (sq 44 6) + t (sq 45 5)

/-- (S86) `S̃_{X_{2N}} = S_{X_{2N}} + s(44,7)+s(45,6)+s(46,5)`. -/
def sXdW : Fin 2 :=
  sXd f t + t (sq 44 7) + t (sq 45 6) + t (sq 46 5)

/-! ### The extra angles of Fig. S5(b) (S88)–(S90) -/

/-- (S88) `S_{φ̄^−_{2N−1}} = S_{X_{2N−1}} + s(40,5)`. -/
def sPhiMc : Fin 2 :=
  sXc f t + t (sq 40 5)

/-- (S89), read with the prefix `S_{ψ̄^{−3}_{2N}}` (issue MBS-13; printed: `S_{ψ̄^{−3}_{2N−2}}`):
`S_{φ̄^+_{2N}} = S_{ψ̄^{−3}_{2N}} + s(33,3)+s(34,4)+s(35,5)+s(36,6)+s(37,7)+s(39,7)`. -/
def sPhiPd : Fin 2 :=
  sPsiM3d f t + t (sq 33 3) + t (sq 34 4) + t (sq 35 5) + t (sq 36 6) + t (sq 37 7) + t (sq 39 7)

/-- (S90) `S_{φ̄_{2N−1,2N}}`, as printed, plus `f.x` on wires 2, 3. -/
def sPhi23 : Fin 2 :=
  t (sq 2 5) + t (sq 4 5) + t (sq 6 5) + t (sq 7 4) + t (sq 8 3) + t (sq 9 2) + t (sq 10 1) +
    t (sq 12 1) + t (sq 14 1) + t (sq 16 1) + t (sq 17 2) + t (sq 18 3) + t (sq 19 4) + t (sq 20 5) +
    t (sq 22 5) + t (sq 22 7) + t (sq 24 5) + t (sq 24 7) + t (sq 25 4) + t (sq 26 3) + t (sq 26 7) +
    t (sq 27 6) + t (sq 28 5) + t (sq 28 3) + t (sq 30 3) + t (sq 32 3) + t (sq 34 3) + t (sq 34 5) +
    t (sq 35 6) + t (sq 36 3) + t (sq 36 7) + t (sq 37 4) + t (sq 38 5) + t (sq 38 7) + t (sq 40 5) +
    t (sq 40 7) + t (sq 42 5) + t (sq 42 7) + t (sq 44 5) + t (sq 44 7) + t (sq 45 6) + (f.x 2 + f.x 3)

end Sums

/-- **The byproduct after a panel** on its four wires: (S75)–(S82) for Fig. S5(a) (`last = false`), with
(S83)–(S86) on wires 2, 3 for Fig. S5(b) (`last = true`). -/
def panelOut (last : Bool) (f : ExpsN) (t : Site 2 → Fin 2) : ExpsN :=
  ⟨fun w => if w = 0 then sZa f t else if w = 1 then sZb f t
      else if w = 2 then (if last then sZcW f t else sZc f t)
      else if w = 3 then (if last then sZdW f t else sZd f t) else 0,
    fun w => if w = 0 then sXa f t else if w = 1 then sXb f t
      else if w = 2 then (if last then sXcW f t else sXc f t)
      else if w = 3 then (if last then sXdW f t else sXd f t) else 0⟩

/-! ## Measurement angles (Eq. (7), (S60), (S87)) -/

/-- `λ` of (S55)–(S56): `λ = α = −π/2`. -/
def lamE : ℝ :=
  αE

/-- **The measured angle at the drawn site `p` of a panel** (`last`: Fig. S5(b)), with `φ = φ_M`, `g = g_U`,
the entering byproduct `f` and the panel's outcomes `t`: `P_θ · value`, `P_θ = (−1)^{S_θ}` (`0` at the
sites measured along `x̂`). -/
def hAngle (last : Bool) (φ g : ℝ) (f : ExpsN) (t : Site 2 → Fin 2) (p : Site 2) : ℝ :=
  -- the `R_zzz` and `R_zz` centres
  if p = sq 7 3 then -(psign (sPhiM012 f t) * φ)
  else if p = sq 17 3 then -(psign (sPhiP012 f t) * φ)
  else if p = sq 25 5 then -(psign (sPhiM123 f t) * φ)
  else if p = sq 35 5 then -(psign (sPhiP123 f t) * φ)
  else if p = sq 44 2 then -(psign (sPhi01 f t) * (g * φ))
  -- qubit `2j − 1` (local wire 0)
  else if p = sq 2 1 then psign (sPsiM1a f t) * (-αE)
  else if p = sq 3 1 then psign (sPsiM2a f t) * (-βE)
  else if p = sq 4 1 then psign (sPsiM3a f t) * (-γE)
  else if p = sq 12 5 then psign (sPsi3a f t) * γE
  else if p = sq 13 5 then psign (sPsi2a f t) * βE
  else if p = sq 14 5 then psign (sChiPa f t) * (lamE + αE)
  else if p = sq 22 1 then psign (sPsiM4a f t) * (-lamE)
  else if p = sq 41 1 then -(psign (sPhiMa f t) * (g * φ))
  -- qubit `2j` (local wire 1)
  else if p = sq 22 3 then psign (sPsi4b f t) * lamE
  else if p = sq 30 7 then -(psign (sChiMb f t) * (lamE + αE))
  else if p = sq 31 7 then psign (sPsiM2b f t) * (-βE)
  else if p = sq 32 7 then psign (sPsiM3b f t) * (-γE)
  else if p = sq 40 3 then psign (sPhiPb f t) * (g * φ + γE)
  else if p = sq 41 3 then psign (sPsi2b f t) * βE
  else if p = sq 42 3 then psign (sPsi1b f t) * αE
  -- qubit `2j + 1` (local wire 2)
  else if p = sq 2 5 then psign (sPsiM1c f t) * (-αE)
  else if p = sq 3 5 then psign (sPsiM2c f t) * (-βE)
  else if p = sq 4 5 then psign (sPsiM3c f t) * (-γE)
  else if p = sq 12 1 then psign (sPsi3c f t) * γE
  else if p = sq 13 1 then psign (sPsi2c f t) * βE
  else if p = sq 14 1 then psign (sChiPc f t) * (lamE + αE)
  else if p = sq 22 5 then psign (sPsiM4c f t) * (-lamE)
  -- qubit `2j + 2` (local wire 3)
  else if p = sq 22 7 then psign (sPsi4d f t) * lamE
  else if p = sq 30 3 then -(psign (sChiMd f t) * (lamE + αE))
  else if p = sq 31 3 then psign (sPsiM2d f t) * (-βE)
  else if p = sq 32 3 then psign (sPsiM3d f t) * (-γE)
  else if p = sq 40 7 then
    (if last then psign (sPhiPd f t) * (g * φ + γE) else psign (sPsi3d f t) * γE)
  else if p = sq 41 7 then psign (sPsi2d f t) * βE
  else if p = sq 42 7 then psign (sPsi1d f t) * αE
  -- Fig. S5(b) only
  else if p = sq 41 5 then -(psign (sPhiMc f t) * (g * φ))
  else if p = sq 44 6 then -(psign (sPhi23 f t) * (g * φ))
  else 0

/-- **The measurement direction at the drawn site `p` of a panel**: `𝓑(hAngle …)` at its boxes with symbols,
`x̂` elsewhere. -/
def hDir (last : Bool) (φ g : ℝ) (f : ExpsN) (t : Site 2 → Fin 2) (p : Site 2) :
    EuclideanSpace ℝ (Fin 3) :=
  if p ∈ hSymbols last then xyDir (hAngle last φ g f t p) else xDir

/-! ## The panel as a pattern on four wires -/

/-- **A drawn panel placed by `hMerge`** (item KITAEVCHAIN's `Panel`): its drawn sites, each the qubit
`hMerge p`. -/
def hPanel (last : Bool) : Panel (Site 2) 2 :=
  ⟨hSites last, hMerge⟩

/-- **The inputs of a panel**, in the order of its wires `0, 1, 2, 3` (the paper's `j_1, …, j_4`):
`(1,1)`, `(5,3)`, `(1,5)`, `(21,7)` (the open circles of Fig. S5). -/
def hIn : Fin 4 → Site 2 :=
  ![sq 1 1, sq 5 3, sq 1 5, sq 21 7]

/-- **The outputs of a panel**, in the order of its wires: `j_1` at `(47,3)` and `j_2` at `(47,1)` (the
labels before the red X of Fig. S5); `j_3`, `j_4` at `(39,5)`, `(43,7)` in Fig. S5(a), and at `(47,7)`,
`(47,5)` in Fig. S5(b). -/
def hOut (last : Bool) : Fin 4 → Site 2 :=
  ![sq 47 3, sq 47 1, if last then sq 47 7 else sq 39 5, if last then sq 47 5 else sq 43 7]

lemma mem_seg {r a b c : ℤ} : sq c r ∈ seg r a b ↔ a ≤ c ∧ c ≤ b := by
  constructor
  · intro h
    obtain ⟨c', hc', he⟩ := Finset.mem_image.1 h
    have h0 := congrFun he 0
    simp only [ZZPATTERN.sq, Matrix.cons_val_zero] at h0
    exact h0 ▸ Finset.mem_Icc.1 hc'
  · intro h
    exact Finset.mem_image.2 ⟨c, Finset.mem_Icc.2 h, rfl⟩

lemma vSites_sub_wSites : vSites ⊆ wSites := by
  intro p hp
  unfold wSites
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))

lemma hMerge_eq_self {p : Site 2} (h1 : p ≠ sq 15 3) (h2 : p ≠ sq 39 1) (h3 : p ≠ sq 33 5) :
    hMerge p = p := by
  simp [hMerge, h1, h2, h3]

lemma hIn_mem (last : Bool) (i : Fin 4) : hIn i ∈ (hPanel last).verts := by
  have hv : hIn i ∈ vSites := by
    fin_cases i <;> simp [hIn, vSites, mem_seg]
  refine Finset.mem_image.2 ⟨hIn i, ?_, hMerge_eq_self ?_ ?_ ?_⟩
  · cases last
    · exact hv
    · exact vSites_sub_wSites hv
  all_goals fin_cases i <;> decide

lemma hOut_mem (last : Bool) (i : Fin 4) : hOut last i ∈ (hPanel last).verts := by
  refine Finset.mem_image.2 ⟨hOut last i, ?_, hMerge_eq_self ?_ ?_ ?_⟩
  · cases last
    · fin_cases i <;> simp [hPanel, hSites, hOut, vSites, mem_seg]
    · fin_cases i <;> simp [hPanel, hSites, hOut, wSites, vSites, mem_seg]
  all_goals cases last <;> fin_cases i <;> decide

lemma hPanel_edges_sub (last : Bool) : (hPanel last).edges ⊆ (hPanel last).verts.sym2 := by
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
  rw [Finset.mem_sym2_iff]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 ha
  exact Finset.mem_image_of_mem _ (Finset.mem_sym2_iff.1 (latEdges_sub _ he') b hb)

/-- **A panel as a pattern on four wires** (item KITAEVCHAIN's `OPat`): the qubits and edges of the drawn
panel placed by `hMerge` (its lattice edges, MBS-8 (c), joined at the three red arrows; MBS-15), the
inputs `hIn` and the outputs `hOut last`. -/
def panelPat (last : Bool) : OPat (Site 2) 4 where
  C := (hPanel last).verts
  E := (hPanel last).edges
  edges_sub := hPanel_edges_sub last
  inp := ⟨fun i => ⟨hIn i, hIn_mem last i⟩, fun i j h => by
    have h' := congrArg Subtype.val h
    simp only at h'
    revert h'
    fin_cases i <;> fin_cases j <;> decide⟩
  out := ⟨fun i => ⟨hOut last i, hOut_mem last i⟩, fun i j h => by
    have h' := congrArg Subtype.val h
    simp only at h'
    revert h'
    cases last <;> fin_cases i <;> fin_cases j <;> decide⟩

/-! ## Gates on wires -/

/-- **`R_zzz^{(i,i+1,i+2)}(θ)`** on the wires `i, i + 1, i + 2` of `n`: item JORDANWIGNER's `pauliRot` of
`σ_z^{(i)} σ_z^{(i+1)} σ_z^{(i+2)}`, and the identity when `i + 2 ≥ n`. -/
def rzzzW (n i : ℕ) (θ : ℝ) : Op n :=
  if h : i + 2 < n then pauliRot (str3 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, h⟩ 3 3 3) θ else 1

/-- `R_x(c) R_z(b) R_x(a)` on wire `i` (time order: `R_x(a)` first). -/
def eulW (n i : ℕ) (a b c : ℝ) : Op n :=
  onW n i (rxMat c) * onW n i (rzMat b) * onW n i (rxMat a)

/-- The four factors of (S58) and (S59) after the last `R_zz` (identical in both), on the wires
`i, …, i + 3` of `n` (the paper's `2j − 1, …, 2j + 2`): the four `R_zzz` factors and the rotations between
them, as printed. -/
def hopPart (n i : ℕ) (φ : ℝ) : Op n :=
  rzzzW n (i + 1) φ * eulW n (i + 1) (lamE + αE) βE γE * eulW n (i + 3) (lamE + αE) βE γE *
    rzzzW n (i + 1) φ * onW n i (rxMat αE) * onW n (i + 1) (rxMat (-αE)) * onW n (i + 2) (rxMat αE) *
      onW n (i + 3) (rxMat (-αE)) *
    rzzzW n i φ * eulW n i (-γE) (-βE) (-lamE - αE) * eulW n (i + 2) (-γE) (-βE) (-lamE - αE) *
    rzzzW n i φ * eulW n i αE βE γE * eulW n (i + 2) αE βE γE

/-- **Eq. (S58)** `V_g^{(j)}`, on the wires `i, …, i + 3` of `n` (the paper's `2j − 1, …, 2j + 2`), with
`φ = φ_M`, `g = g_U`:
`R_zz^{(2j−1,2j)}(gφ) R_z^{(2j−1)}(gφ) R_x^{(2j)}(−α)R_z^{(2j)}(−β)R_x^{(2j)}(−gφ−γ) R_x^{(2j+2)}(−α)R_z^{(2j+2)}(−β)R_x^{(2j+2)}(−γ)`
times `hopPart`. -/
def vGate (n i : ℕ) (φ g : ℝ) : Op n :=
  rzzW n i (g * φ) * onW n i (rzMat (g * φ)) * eulW n (i + 1) (-(g * φ) - γE) (-βE) (-αE) *
    eulW n (i + 3) (-γE) (-βE) (-αE) * hopPart n i φ

/-- **Eq. (S59)** `W_g^{(N−1)}`, on the wires `i, …, i + 3` of `n` (the paper's `2N − 3, …, 2N`):
`R_zz^{(2N−3,2N−2)}(gφ) R_z^{(2N−3)}(gφ) R_x^{(2N−2)}(−α)R_z^{(2N−2)}(−β)R_x^{(2N−2)}(−gφ−γ)
× R_zz^{(2N−1,2N)}(gφ) R_z^{(2N−1)}(gφ) R_x^{(2N)}(−α)R_z^{(2N)}(−β)R_x^{(2N)}(−gφ−γ)` times `hopPart`. -/
def wGate (n i : ℕ) (φ g : ℝ) : Op n :=
  rzzW n i (g * φ) * onW n i (rzMat (g * φ)) * eulW n (i + 1) (-(g * φ) - γE) (-βE) (-αE) *
    (rzzW n (i + 2) (g * φ) * onW n (i + 2) (rzMat (g * φ)) *
      eulW n (i + 3) (-(g * φ) - γE) (-βE) (-αE)) * hopPart n i φ

/-! ## The Trotter step Eq. (6) -/

/-- **`g_U = U/(2w)`** (below Eq. (6)). -/
def gU (w U : ℝ) : ℝ :=
  U / (2 * w)

/-- **The hopping factor** `R_xzx^{(k,k+1,k+2)}(θ) R_yzy^{(k,k+1,k+2)}(θ)` on the wires `k, k + 1, k + 2` of `n`
(the paper's `k + 1, k + 2, k + 3`), and the identity when `k + 2 ≥ n`. -/
def hopW (n k : ℕ) (θ : ℝ) : Op n :=
  if h : k + 2 < n then
    pauliRot (str3 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, h⟩ 1 3 1) θ *
      pauliRot (str3 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, h⟩ 2 3 2) θ
  else 1

/-- **The on-site factor** `R_zz^{(2j−1,2j)}(θ) R_z^{(2j−1)}(θ) R_z^{(2j)}(θ)` of site `j` (the wires `2j − 2`,
`2j − 1`; `j` counted from 1), as item JORDANWIGNER's `pauliRot` of the strings. -/
def siteW (n j : ℕ) (θ : ℝ) : Op n :=
  if h : 2 * j - 1 < n ∧ 1 ≤ j then
    pauliRot (str2 ⟨2 * j - 2, by omega⟩ ⟨2 * j - 1, h.1⟩ 3 3) θ *
      pauliRot (str1 ⟨2 * j - 2, by omega⟩ 3) θ * pauliRot (str1 ⟨2 * j - 1, h.1⟩ 3) θ
  else 1

/-- **The Trotter step Eq. (6)** on `2N` wires, with `φ = φ_M = wt/M` and `g_U = U/(2w)`: the hopping factors
`k = 1, …, 2N − 2` in time order (`k = 1` first; MBS-8 (b), MBS-17), then the on-site factors of the sites
`1, …, N` (which commute). -/
def hubbardStep (N : ℕ) (w U t : ℝ) (M : ℕ) : Op (2 * N) :=
  ((List.range N).map fun j => siteW (2 * N) (j + 1) (gU w U * phiM w t M)).prod *
    ((List.range (2 * N - 2)).reverse.map fun k => hopW (2 * N) k (phiM w t M)).prod

end

end QCertBench.HUBBARDMBQC
