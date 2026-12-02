import QCertBench.ZZPATTERN.Model

/-!
# KITAEVMBQC: measurement-based Trotter steps of the Kitaev chain, `N = 2` (definitions)

Item `KITAEVMBQC` (`items/KITAEVMBQC/ITEM.md`), library block `kitaevmbqc` (family MBSIM), first part:
`N = 2` and every `M` (scope decision of 2026-11-16, `items/KITAEVMBQC/SCOPE_2026-11-16.md`; general
`N` is item KITAEVCHAIN). This file only defines; `QCertBench.KITAEVMBQC.Statement` states the claims.
Later MBSIM items (ANGLEERROR, KITAEVCHAIN, HUBBARDMBQC) build on these definitions, so every
definition below is part of the frozen statement.

## Sources

* S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, *Measurement-based time evolution for
  quantum simulation of fermionic systems*, arXiv:2110.14642v2 (library source `LQRSS22`): main text
  §III, Eqs. (1)–(4), Fig. 2(a) (p. 3); Table I (p. 5). Supplemental Material (SM page `k` is PDF
  page `k + 7`): §III.A, Eqs. (S30)–(S45), Fig. S3 (SM pp. 6–8); §V.A (SM p. 14).
* R. Raussendorf, D. E. Browne, H. J. Briegel, arXiv:quant-ph/0301052v2 (library source `RBB03`):
  Procedure 2 (the Euler legs, item CLUSTERGATES; Eq. (S8), item ZZPATTERN's `EulerLeg`) and the
  concatenation of gate simulations (item CLUSTER2DUNIV).

Formulas checked against rendered PDF pages on 2026-11-16 (LQRSS22 PDF pp. 3, 13–16, 21; Figs. 2(a),
S3, S4 at 400 dpi).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The Trotter step** (Eq. (2), (S30)) for any `N`: `U_g = ∏_j R_xx^{(j,j+1)}(−2φ_M) ∏_k R_z^{(k)}(−2g_μ φ_M)`
  with `φ_M = wt/M` (Eq. (3)) and `g_μ = μ/(2w)`, the rotations of item JORDANWIGNER (`pauliRot`), the
  paper's qubits `1, …, N` the wires `0, …, N − 1`; the products are in increasing order (the factors
  of each product commute).
* **The step pattern** is Fig. S3(a), drawn on the sites `(c, r)` (column `c`, row `r`) of item
  ZZPATTERN (`sq c r`): rows `1` and `3`, columns `1`–`13`, and `(6,2)`, `(7,2)` (28 sites, `kSites`),
  with the lattice graph induced on them (item CLUSTER, MBS-8 (c)). It is RBB03's 5-qubit Euler legs on
  columns `1`–`5` and `9`–`13` of each row and item ZZPATTERN's `R_zz` pattern of Fig. S1(a) on columns
  `5`–`9` (centre `(6,2)`).
* **Logical qubits.** Qubit `1` enters at `(1,1)` and qubit `2` at `(1,3)`; the `R_zz` pattern swaps
  them, so qubit `1` leaves at `(13,3)` (label `1` of Fig. S3(a)) and qubit `2` at `(13,1)` (`kGate`).
  The X of the figure after the outputs is this relabelling.
* **Measurements.** The open boxes and the inputs are measured along `x̂` (`σ_x`); the 13 boxes with
  symbols (`kSymbols`) in the `x`–`y` plane at the angles of Eq. (4)/(S38), the basis `𝓑(φ̄)` of item
  ZZPATTERN (item CLUSTERGATES' `xyDir`): `φ̄_{1,2} = 2P φ_M` at `(6,2)`, `φ̄_j = −P(2g_μ φ_M + γ)` and
  `ψ̄_j^r = P ψ^r` with `ψ^{±1} = ±α`, `ψ^{±2} = ±β`, `ψ^3 = γ`, `−α = β = γ = π/2`, and
  `P_θ = (−1)^{S_θ}`. The sites of the symbols are those of Fig. S3(a): qubit `q`'s first leg is on row
  `rowA q` (`1` for qubit `1`, `3` for qubit `2`), columns `2, 3, 4` (`ψ̄^{−1}, ψ̄^{−2}, φ̄`), and its
  second leg on row `rowB q`, columns `10, 11, 12` (`ψ̄^3, ψ̄^2, ψ̄^1`).
* **The outcome sums** `S_θ` are (S39)–(S43) as printed, with the byproduct `Z^{z_q}X^{x_q}` that
  arrives from the previous step added to the first sums of each qubit (`S_{ψ̄^{−1}}`, `S_{ψ̄^{−2}}`) and so
  to `S_{φ̄_{1,2}}` (the step-to-step propagation, not printed; a local derivation like (S53)). With no
  incoming byproduct they are the printed sums (`Sanity.lean`). The byproduct after the step is (S44)
  with the exponents (S45) (`stepOut`); `U_Σ = Z_1^{z_1} X_1^{x_1} Z_2^{z_2} X_2^{x_2}` (`uSigma`).
* **`M` steps** ("repeated `M` times along the information flow"): step `m = 0, …, M − 1` is
  Fig. S3(a) moved `12m` columns to the right and, for odd `m`, reflected in row `2` (`stepMap m`), so
  that its inputs are the outputs of step `m − 1` (qubit `1` at the same site, qubit `2` at the same
  site). The cluster is the union (`ladder M`, two rows of `12M + 1` sites with two rungs per step);
  the shared sites are measured along `x̂` as inputs of the later step. Directions and outcome sums of
  step `m` are read in its own coordinates (`stepUnmap m`), with the byproduct of the first `m` steps
  (`kExps s m`). Outcome strings are functions on `ℤ²`; only their values on the cluster are read.
* **Counts** (SM §V.A, MBS-8 (e)), for any gate cluster: `slcsCount` is the number of measured sites
  (inputs and body) that are not inputs of a step; `ccsCount` is the number of measured sites measured
  off `x̂` (the boxes with symbols), "all Pauli-`x` measurements in the body section of SLCS are
  excluded".
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## The Trotter step (Eqs. (2), (3), (S30)), any `N` -/

/-- **`φ_M = wt/M`** (Eq. (3)), the measurement angle of one Trotter step. -/
def phiM (w t : ℝ) (M : ℕ) : ℝ :=
  w * t / M

/-- **`g_μ = μ/(2w)`** (below Eq. (2)). -/
def gMu (w μ : ℝ) : ℝ :=
  μ / (2 * w)

/-- `∏_{j=1}^{N−1} R_xx^{(j,j+1)}(θ)`: item JORDANWIGNER's `pauliRot` of `σ_x^{(j)} σ_x^{(j+1)}`, the
factors in increasing order of `j`. -/
def xxLayer (N : ℕ) (θ : ℝ) : Op N :=
  ((List.finRange N).map fun j : Fin N =>
    if h : (j : ℕ) + 1 < N then pauliRot (str2 j ⟨(j : ℕ) + 1, h⟩ 1 1) θ else 1).prod

/-- `∏_{k=1}^{N} R_z^{(k)}(θ)`, the factors in increasing order of `k`. -/
def zLayer (N : ℕ) (θ : ℝ) : Op N :=
  ((List.finRange N).map fun k : Fin N => pauliRot (str1 k 3) θ).prod

/-- **One first-order Trotter step** (Eq. (2) inside the bracket; SM Eq. (S30)):
`U_g = ∏_{j=1}^{N−1} R_xx^{(j,j+1)}(−2φ_M) ∏_{k=1}^{N} R_z^{(k)}(−2g_μ φ_M)` on `N` qubits. Eq. (2) is
its `M`-th power. -/
def trotterStep (N : ℕ) (w μ t : ℝ) (M : ℕ) : Op N :=
  xxLayer N (-2 * phiM w t M) * zLayer N (-2 * gMu w μ * phiM w t M)

/-! ## Angles, signs and byproducts -/

/-- `α` of the Euler decomposition `R_y(λ) = R_x(γ) R_z(β) R_x(α)` (SM p. 6): `−α = π/2`. -/
def αE : ℝ :=
  -(Real.pi / 2)

/-- `β = π/2` (SM p. 6). -/
def βE : ℝ :=
  Real.pi / 2

/-- `γ = π/2` (SM p. 6). -/
def γE : ℝ :=
  Real.pi / 2

/-- **`P_θ = (−1)^{S_θ}`** (Eq. (4), (S38)) for a sum `S_θ` of outcome bits modulo `2`, a real sign. -/
def psign (k : Fin 2) : ℝ :=
  (-1) ^ (k : ℕ)

/-- **The exponents of a byproduct** `Z_1^{z_1} X_1^{x_1} Z_2^{z_2} X_2^{x_2}` on the two logical qubits
(Eq. (S44)): `z q`, `x q` for logical qubit `q + 1`. -/
@[ext]
structure Exps where
  /-- The exponent of `Z` on each logical qubit (`S_{Z_1}`, `S_{Z_2}`). -/
  z : Fin 2 → Fin 2
  /-- The exponent of `X` on each logical qubit (`S_{X_1}`, `S_{X_2}`). -/
  x : Fin 2 → Fin 2

/-- No byproduct. -/
instance : Zero Exps :=
  ⟨⟨0, 0⟩⟩

/-- **The byproduct operator** (Eq. (S44)): `U_Σ = Z_1^{z_1} X_1^{x_1} Z_2^{z_2} X_2^{x_2}` on two qubits
(item VREG's `siteProd`). -/
def uSigma (e : Exps) : Op 2 :=
  siteProd fun q : Fin 2 => pauliZMat ^ ((e.z q : Fin 2) : ℕ) * pauliXMat ^ ((e.x q : Fin 2) : ℕ)

/-! ## The step pattern (Fig. S3(a)) -/

/-- **The 28 sites of Fig. S3(a)**: columns `1`–`13` of rows `1` and `3`, and `(6,2)`, `(7,2)`. -/
def kSites : Finset (Site 2) :=
  {sq 1 1, sq 2 1, sq 3 1, sq 4 1, sq 5 1, sq 6 1, sq 7 1, sq 8 1, sq 9 1, sq 10 1, sq 11 1,
    sq 12 1, sq 13 1, sq 6 2, sq 7 2,
    sq 1 3, sq 2 3, sq 3 3, sq 4 3, sq 5 3, sq 6 3, sq 7 3, sq 8 3, sq 9 3, sq 10 3, sq 11 3,
    sq 12 3, sq 13 3}

/-- The qubit at the printed site `(c, r)` of Fig. S3(a). -/
def kq (c r : ℤ) (h : sq c r ∈ kSites := by decide) : kSites :=
  ⟨sq c r, h⟩

/-- **The gate cluster of Fig. S3(a)** in the order of the logical qubits: inputs `(1,1)` (qubit `1`)
and `(1,3)` (qubit `2`); outputs `(13,3)` (qubit `1`, label `1`) and `(13,1)` (qubit `2`, label `2`). -/
def kGate : GateCluster kSites 2 where
  inp := ⟨![kq 1 1, kq 1 3], by decide⟩
  out := ⟨![kq 13 3, kq 13 1], by decide⟩
  disj := by decide

/-- **The 13 boxes with symbols of Fig. S3(a)**, measured in the `x`–`y` plane: the legs (columns
`2, 3, 4` and `10, 11, 12` of rows `1` and `3`) and the `R_zz` centre `(6,2)`. Every other measured
site is an open box or an input, measured along `x̂`. -/
def kSymbols : Finset (Site 2) :=
  {sq 2 1, sq 3 1, sq 4 1, sq 10 1, sq 11 1, sq 12 1, sq 6 2,
    sq 2 3, sq 3 3, sq 4 3, sq 10 3, sq 11 3, sq 12 3}

/-- The row of logical qubit `q + 1` before the `R_zz` pattern (its first leg): `1` for qubit `1`,
`3` for qubit `2`. -/
def rowA (q : Fin 2) : ℤ :=
  if q = 0 then 1 else 3

/-- The row of logical qubit `q + 1` after the `R_zz` pattern (its second leg): `3` for qubit `1`,
`1` for qubit `2`. -/
def rowB (q : Fin 2) : ℤ :=
  if q = 0 then 3 else 1

/-! ### The outcome sums (S39)–(S45), with the incoming byproduct `e`

`s` is the outcome string in the step's own coordinates; `q` is logical qubit `q + 1`. With `e = 0`,
the sums for `q = 0` are (S40), (S41) and for `q = 1` (S42), (S43). -/

/-- `S_{ψ̄_q^{−1}} = s(1, rowA q)` ((S40), (S42), first lines), plus the incoming `Z` exponent. -/
def sPsiM1 (e : Exps) (s : Site 2 → Fin 2) (q : Fin 2) : Fin 2 :=
  s (sq 1 (rowA q)) + e.z q

/-- `S_{φ̄_q} = S_{ψ̄_q^{−1}} + s(3, rowA q)` ((S40), (S42)). -/
def sPhi (e : Exps) (s : Site 2 → Fin 2) (q : Fin 2) : Fin 2 :=
  sPsiM1 e s q + s (sq 3 (rowA q))

/-- `S_{ψ̄_q^3} = S_{φ̄_q} + s(5, rowA q) + s(6,2) + s(7, rowB q) + s(9, rowB q)` ((S40), (S42)). -/
def sPsi3 (e : Exps) (s : Site 2 → Fin 2) (q : Fin 2) : Fin 2 :=
  sPhi e s q + s (sq 5 (rowA q)) + s (sq 6 2) + s (sq 7 (rowB q)) + s (sq 9 (rowB q))

/-- `S_{ψ̄_q^1} = S_{ψ̄_q^3} + s(11, rowB q)` ((S40), (S42)). -/
def sPsi1 (e : Exps) (s : Site 2 → Fin 2) (q : Fin 2) : Fin 2 :=
  sPsi3 e s q + s (sq 11 (rowB q))

/-- `S_{ψ̄_q^{−2}} = s(2, rowA q)` ((S41), (S43), first lines), plus the incoming `X` exponent. -/
def sPsiM2 (e : Exps) (s : Site 2 → Fin 2) (q : Fin 2) : Fin 2 :=
  s (sq 2 (rowA q)) + e.x q

/-- `S_{ψ̄_q^2} = S_{ψ̄_q^{−2}} + s(4, rowA q) + s(6, rowA q) + s(7,2) + s(8, rowB q) + s(10, rowB q)`
((S41), (S43)). -/
def sPsi2 (e : Exps) (s : Site 2 → Fin 2) (q : Fin 2) : Fin 2 :=
  sPsiM2 e s q + s (sq 4 (rowA q)) + s (sq 6 (rowA q)) + s (sq 7 2) + s (sq 8 (rowB q)) +
    s (sq 10 (rowB q))

/-- `S_{φ̄_{1,2}} = s(2,1) + s(2,3) + s(4,1) + s(4,3) + s(6,1) + s(6,3) + s(7,2)` (S39), plus the
incoming `X` exponents of both qubits. -/
def sPhi12 (e : Exps) (s : Site 2 → Fin 2) : Fin 2 :=
  s (sq 2 1) + s (sq 2 3) + s (sq 4 1) + s (sq 4 3) + s (sq 6 1) + s (sq 6 3) + s (sq 7 2) +
    (e.x 0 + e.x 1)

/-- **The byproduct after the step** (S45): `S_{Z_q} = S_{ψ̄_q^1}`, `S_{X_1} = S_{ψ̄_1^2} + s(12,3)`,
`S_{X_2} = S_{ψ̄_2^2} + s(12,1)`. -/
def stepOut (e : Exps) (s : Site 2 → Fin 2) : Exps :=
  ⟨fun q => sPsi1 e s q, fun q => sPsi2 e s q + s (sq 12 (rowB q))⟩

/-- **The measurement angles** (Eq. (4), (S38)) at the boxes with symbols of Fig. S3(a), in the step's
coordinates, with `φ = φ_M`, `g = g_μ`: `ψ̄^{−1} = P(−α)`, `ψ̄^{−2} = P(−β)`, `φ̄_q = −P(2gφ + γ)` on the first
legs, `ψ̄^3 = Pγ`, `ψ̄^2 = Pβ`, `ψ̄^1 = Pα` on the second legs, and `φ̄_{1,2} = 2Pφ` at `(6,2)`, each `P` the
sign of its sum. (`0` at the other sites, which are measured along `x̂`.) -/
def kAngle (φ g : ℝ) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) : ℝ :=
  -- qubit 1: first leg on row 1, second leg on row 3
  if p = sq 2 1 then psign (sPsiM1 e s 0) * (-αE)
  else if p = sq 3 1 then psign (sPsiM2 e s 0) * (-βE)
  else if p = sq 4 1 then -(psign (sPhi e s 0) * (2 * g * φ + γE))
  else if p = sq 10 3 then psign (sPsi3 e s 0) * γE
  else if p = sq 11 3 then psign (sPsi2 e s 0) * βE
  else if p = sq 12 3 then psign (sPsi1 e s 0) * αE
  -- qubit 2: first leg on row 3, second leg on row 1
  else if p = sq 2 3 then psign (sPsiM1 e s 1) * (-αE)
  else if p = sq 3 3 then psign (sPsiM2 e s 1) * (-βE)
  else if p = sq 4 3 then -(psign (sPhi e s 1) * (2 * g * φ + γE))
  else if p = sq 10 1 then psign (sPsi3 e s 1) * γE
  else if p = sq 11 1 then psign (sPsi2 e s 1) * βE
  else if p = sq 12 1 then psign (sPsi1 e s 1) * αE
  -- the R_zz centre
  else if p = sq 6 2 then 2 * psign (sPhi12 e s) * φ
  else 0

/-- **The measurement directions of Fig. S3(a)**: `𝓑(kAngle …)` (item CLUSTERGATES' `xyDir`) at the
boxes with symbols, `x̂` elsewhere. -/
def kDir (φ g : ℝ) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) : EuclideanSpace ℝ (Fin 3) :=
  if p ∈ kSymbols then xyDir (kAngle φ g e s p) else xDir

/-! ## `M` steps along the information flow -/

/-- **The placement of step `m`** (`m = 0, 1, …`): `(c, r) ↦ (c + 12m, r)` for even `m` and
`(c + 12m, 4 − r)` (reflected in row `2`) for odd `m`. -/
def stepMap (m : ℕ) (p : Site 2) : Site 2 :=
  sq (p 0 + 12 * m) (if m % 2 = 1 then 4 - p 1 else p 1)

/-- The inverse of `stepMap m`: a site in the coordinates of step `m`. -/
def stepUnmap (m : ℕ) (a : Site 2) : Site 2 :=
  sq (a 0 - 12 * m) (if m % 2 = 1 then 4 - a 1 else a 1)

lemma stepMap_injective (m : ℕ) : Function.Injective (stepMap m) := by
  intro p p' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [stepMap, ZZPATTERN.sq, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  funext i
  fin_cases i
  · simpa using h0
  · split_ifs at h1 <;> simp only [Fin.mk_one, Fin.isValue] <;> omega

/-- **The step of a site** (column `c`): `⌊(c − 2)/12⌋` (and `0` for `c ≤ 1`), so that step `m` holds the
columns `12m + 2, …, 12m + 13`; column `12m + 1` (`m ≥ 1`) is read as the output column `13` of
step `m − 1`, which is measured along `x̂` as an input of step `m`. -/
def stepIdx (a : Site 2) : ℕ :=
  ((a 0 - 2) / 12).toNat

/-- **The cluster of `M` steps**: the union of the placed copies of Fig. S3(a) (two rows of
`12M + 1` sites, rows `1` and `3`, and the rungs `(12m + 6, 2)`, `(12m + 7, 2)`), with the lattice graph
induced on it (item CLUSTER). -/
def ladder (M : ℕ) : Finset (Site 2) :=
  (Finset.range M).biUnion fun m => kSites.map ⟨stepMap m, stepMap_injective m⟩

lemma stepMap_mem_ladder {M m : ℕ} (hm : m < M) {p : Site 2} (hp : p ∈ kSites) :
    stepMap m p ∈ ladder M :=
  Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hm, Finset.mem_map_of_mem _ hp⟩

lemma stepMap_apply_zero (m : ℕ) (p : Site 2) : stepMap m p 0 = p 0 + 12 * m :=
  rfl

/-- **The input of logical qubit `i + 1`** of the `M`-step pattern: `(1, 2i + 1)` of step `0`, that is
`(1,1)` and `(1,3)`. -/
def ladderIn (i : Fin 2) : Site 2 :=
  stepMap 0 (sq 1 (2 * ((i : ℕ) : ℤ) + 1))

/-- **The output of logical qubit `i + 1`** of the `M`-step pattern: the image of `(13, 3 − 2i)` in step
`M − 1`, that is of `(13,3)` (qubit `1`) and `(13,1)` (qubit `2`). -/
def ladderOut (M : ℕ) (i : Fin 2) : Site 2 :=
  stepMap (M - 1) (sq 13 (3 - 2 * ((i : ℕ) : ℤ)))

lemma ladderIn_mem {M : ℕ} (hM : 1 ≤ M) (i : Fin 2) : ladderIn i ∈ ladder M :=
  stepMap_mem_ladder hM (by fin_cases i <;> decide)

lemma ladderOut_mem {M : ℕ} (hM : 1 ≤ M) (i : Fin 2) : ladderOut M i ∈ ladder M :=
  stepMap_mem_ladder (by omega) (by fin_cases i <;> decide)

/-- **The gate cluster of `M` steps** (`M ≥ 1`): the inputs of step `0` and the outputs of step `M − 1`,
in the order of the logical qubits (`ladderIn`, `ladderOut`). -/
def ladderGate (M : ℕ) (hM : 1 ≤ M) : GateCluster (ladder M) 2 where
  inp := ⟨fun i => ⟨ladderIn i, ladderIn_mem hM i⟩, fun i j h => by
    have h1 := congrArg (fun a : ladder M => (a : Site 2) 1) h
    simp only [ladderIn, stepMap, ZZPATTERN.sq, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    split_ifs at h1 <;> exact Fin.ext (by omega)⟩
  out := ⟨fun i => ⟨ladderOut M i, ladderOut_mem hM i⟩, fun i j h => by
    have h1 := congrArg (fun a : ladder M => (a : Site 2) 1) h
    simp only [ladderOut, stepMap, ZZPATTERN.sq, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    split_ifs at h1 <;> exact Fin.ext (by omega)⟩
  disj i j h := by
    have h0 := congrArg (fun a : ladder M => (a : Site 2) 0) h
    simp only [Function.Embedding.coeFn_mk, ladderIn, ladderOut, stepMap, ZZPATTERN.sq,
      Matrix.cons_val_zero] at h0
    omega

/-- **The inputs of the steps**: the images of `(1,1)` and `(1,3)` under `stepMap m`, `m < M` (the
"input qubits lying at the end of information flow", SM §V.A). -/
def stepInputs (M : ℕ) : Finset (Site 2) :=
  (Finset.range M).biUnion fun m => {stepMap m (sq 1 1), stepMap m (sq 1 3)}

/-- **The byproduct after the first `m` steps** on the branch `s` (outcomes on `ℤ²`): `0` before step `0`,
and the step's (S45) with its incoming byproduct and its outcomes in its own coordinates. -/
def kExps (s : Site 2 → Fin 2) : ℕ → Exps
  | 0 => 0
  | m + 1 => stepOut (kExps s m) fun p => s (stepMap m p)

/-- **The measurement directions of the `M`-step pattern** on the branch `s`: at a site of step
`m = stepIdx a`, the direction of Fig. S3(a) at its site in step `m`'s coordinates, with the byproduct
of the first `m` steps and step `m`'s outcomes. -/
def ladderDir (φ g : ℝ) (s : Site 2 → Fin 2) (a : Site 2) : EuclideanSpace ℝ (Fin 3) :=
  kDir φ g (kExps s (stepIdx a)) (fun p => s (stepMap (stepIdx a) p)) (stepUnmap (stepIdx a) a)

/-- **A site measured off `x̂`** in the `M`-step pattern: its site in its step's coordinates is a box
with a symbol (`ladderDir` uses `xyDir` there and `x̂` elsewhere). -/
def ladderAdaptive (a : Site 2) : Prop :=
  stepUnmap (stepIdx a) a ∈ kSymbols

instance : DecidablePred ladderAdaptive := fun a =>
  inferInstanceAs (Decidable (stepUnmap (stepIdx a) a ∈ kSymbols))

/-- **The measurement round of a site of Fig. S3(a)** (step coordinates): columns `1`–`5` in rounds
`1`–`5`; the open boxes `(6,1), (6,3), (7,1), (7,2), (7,3), (8,1), (8,3)` of the `R_zz` pattern in round
`6`; its centre `(6,2)` in round `7` (the second round of item ZZPATTERN); columns `9`–`13` in rounds
`8`–`12`. -/
def localRank (p : Site 2) : ℕ :=
  if p 0 ≤ 5 then (p 0).toNat
  else if p = sq 6 2 then 7
  else if p 0 ≤ 8 then 6
  else (p 0 - 1).toNat

/-- **The measurement round of a site of the `M`-step pattern**: step `m` uses rounds `13m + 1` to
`13m + 12`. -/
def measRank (a : Site 2) : ℕ :=
  13 * stepIdx a + localRank (stepUnmap (stepIdx a) a)

/-! ## Measurement counts (SM §V.A, MBS-8 (e)), any gate cluster -/

/-- **The SLCS measurement count**: the measured sites (the inputs and the body) that are not inputs
of a step (`stepIn`): "we don't count measurements on input qubits lying at the end of information
flow". -/
def slcsCount {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (g : GateCluster V n)
    (stepIn : V → Prop) [DecidablePred stepIn] : ℕ :=
  ((g.CI ∪ g.CM).filter fun a => ¬ stepIn a).card

/-- **The CCS measurement count**: the measured sites measured off `x̂` (`adaptive`): "all Pauli-`x`
measurements in the body section of SLCS are excluded", and the inputs at the end of the information
flow, measured along `x̂`, are not counted. -/
def ccsCount {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (g : GateCluster V n)
    (adaptive : V → Prop) [DecidablePred adaptive] : ℕ :=
  ((g.CI ∪ g.CM).filter adaptive).card

end

end QCertBench.KITAEVMBQC
