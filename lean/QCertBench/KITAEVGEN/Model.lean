import QCertBench.KITAEVCHAIN.Model

/-!
# KITAEVGEN: the Kitaev chain's measurement pattern for every `N` and `M` (definitions)

Item `KITAEVGEN` (`items/KITAEVGEN/ITEM.md`), library block `kitaevmbqc` (family MBSIM), third part:
the pattern of Figs. S4(a), (N−3)×S4(b), S4(c) (Fig. S3(a) for `N = 2`), repeated `M` times, on the
glued graph of item KITAEVCHAIN (issue MBS-15). This file only defines;
`QCertBench.KITAEVGEN.Statement` states the claims.

## Sources

* S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, arXiv:2110.14642v2 (library source
  `LQRSS22`): main text §III, Eqs. (1)–(4), Fig. 2(a) (p. 3); Table I (p. 5). Supplemental Material
  (SM page `k` is PDF page `k + 7`): §III.A, Eqs. (S30)–(S53), Figs. S3–S4 (SM pp. 6–9); §V.A (SM p. 14).
* R. Raussendorf, D. E. Browne, H. J. Briegel, arXiv:quant-ph/0301052v2 (`RBB03`): Scheme 1 and the
  concatenation of gate simulations (item KITAEVCHAIN's framework).

Formulas checked against rendered PDF pages on 2026-11-16 (LQRSS22 PDF pp. 3, 13–16, 21; Fig. S4 at
400 dpi, (S47)–(S53) at 300 dpi).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Panels.** Panel `j` (`1 ≤ j ≤ N − 1`) acts on the paper's qubits `j, j + 1` (wires `j − 1, j`). Its
  sites (`panelSites`), in the coordinates `(c, r)` of Figs. S3–S4 (item ZZPATTERN's `sq c r`), are those
  of Fig. S4(b) (`coreSites`: row 1, columns 5–9; `(6,2)`, `(7,2)`; row 3, columns 1–13), with row 1,
  columns 1–4 added when `j = 1` (Fig. S4(a)) and row 1, columns 10–13 added when `j = N − 1`
  (Fig. S4(c)). For `N = 2` the one panel is Fig. S3(a).
* **The glued graph** (item KITAEVCHAIN's `gluedGraph`, MBS-15). Step `m` (`0 ≤ m < M`) has the panels
  `1, …, N − 1`. Panel `(m, j)` is placed by `kPlace N m j`: its site `p` is the qubit `(m, j, p)`,
  except the sites it shares with earlier panels, which are the earlier panel's qubit:
  - its input `(5,1)` (`j ≥ 2`, qubit `j`) is panel `j − 1`'s output `(9,1)`;
  - for `m ≥ 1`, its inputs `(1,1)` (`j = 1`, qubit 1) and `(1,3)` (qubit `j + 1`) are the outputs of the
    same qubits in step `m − 1`: qubit `k ≤ N − 1` leaves at `(13,3)` of panel `k`, qubit `N` at `(13,1)`
    of panel `N − 1`.
  The edges are the union of the panels' lattice edges (`Panel.edges`).
* **Logical qubits.** Wire `k` (the paper's qubit `k + 1`) enters at `(1,1)` of panel 1 (`k = 0`) or
  `(1,3)` of panel `k` (`k ≥ 1`) of step 0, and leaves at `(13,3)` of panel `k + 1` (`k ≤ N − 2`) or
  `(13,1)` of panel `N − 1` (`k = N − 1`) of step `M − 1` (the labels after the X of Fig. S4).
* **Measurements.** Every qubit that is not an output is measured. The boxes with symbols of each
  panel (`panelSymbols`) are measured in the `x`–`y` plane (item CLUSTERGATES' `xyDir`) at the angles
  of Eq. (4)/(S38)/(S46): `ψ̄^{−1}` at `(2, r)`, `ψ̄^{−2}` at `(3, r)`, `φ̄` at `(4, r)` on the first legs,
  `ψ̄^3`, `ψ̄^2`, `ψ̄^1` at `(10, r)`, `(11, r)`, `(12, r)` on the second legs, `φ̄_{j,j+1}` at `(6,2)`; all other
  qubits along `x̂` (`gDir`).
* **The outcome sums** are (S47)–(S52) as printed, read per panel (`t`: the outcomes of panel `j`, the
  paper's `s^{(j)}`; `tp`: those of panel `j − 1`), with:
  - (S53) read as a substitution of values: `S_{ψ̄_j^3}` gains `S_{Z_j}^{(j−1)}` (so `S_{ψ̄_j^1} = S_{ψ̄_j^3} + s_{(11,3)}`
    gains it once), `S_{ψ̄_j^2}` and `S_{φ̄_{j,j+1}}` gain `S_{X_j}^{(j−1)}`;
  - the byproduct `Z^{z_k} X^{x_k}` that arrives from the previous step (not printed; a local derivation)
    added to the first sums of each qubit's first leg (`S_{ψ̄^{−1}}`, `S_{ψ̄^{−2}}`), and its `X` exponents
    of the qubits whose first legs feed the `R_zz` pattern of panel `j` added to `S_{φ̄_{j,j+1}}`.
  The byproduct after a step is (S52) (`stepOutN`); `U_Σ = ∏_k Z_k^{z_k} X_k^{x_k}` (`uSigmaN`); the byproduct
  after the first `m` steps is `kExpsN`.
* **Rounds** (`chainRank`): panel `(m, j)` uses rounds `13(m(N − 1) + j − 1) + localRank p`, with item
  KITAEVMBQC's rounds `localRank` of Fig. S3(a).
* **Counts** (SM §V.A, MBS-8 (e)) use item KITAEVMBQC's `slcsCount` and `ccsCount` unchanged, on the gate
  cluster `kGateN` of the glued graph: the step inputs (`chainInputs`) are not counted, and the
  compactified count keeps the boxes with symbols (`chainAdaptive`).
-/

namespace QCertBench.KITAEVGEN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.ZZPATTERN QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## The panels of Figs. S3(a) and S4 -/

/-- **The 20 sites of Fig. S4(b)** (`V_g^{(j)}`): row 1, columns 5–9; `(6,2)`, `(7,2)`; row 3, columns 1–13. -/
def coreSites : Finset (Site 2) :=
  {sq 5 1, sq 6 1, sq 7 1, sq 8 1, sq 9 1, sq 6 2, sq 7 2,
    sq 1 3, sq 2 3, sq 3 3, sq 4 3, sq 5 3, sq 6 3, sq 7 3, sq 8 3, sq 9 3, sq 10 3, sq 11 3, sq 12 3,
    sq 13 3}

/-- Row 1, columns 1–4: qubit 1's input and first leg, in Figs. S4(a) and S3(a). -/
def headSites : Finset (Site 2) :=
  {sq 1 1, sq 2 1, sq 3 1, sq 4 1}

/-- Row 1, columns 10–13: qubit `N`'s second leg and output, in Figs. S4(c) and S3(a). -/
def tailSites : Finset (Site 2) :=
  {sq 10 1, sq 11 1, sq 12 1, sq 13 1}

/-- **The sites of panel `j`** of the chain of `N` qubits: Fig. S4(b), with row 1, columns 1–4 when
`j = 1` (Fig. S4(a)) and row 1, columns 10–13 when `j = N − 1` (Fig. S4(c)); Fig. S3(a) when `N = 2`. -/
def panelSites (N j : ℕ) : Finset (Site 2) :=
  coreSites ∪ (if j = 1 then headSites else ∅) ∪ (if j = N - 1 then tailSites else ∅)

/-- The boxes with symbols of Fig. S4(b): qubit `j + 1`'s first leg `(2,3)`, `(3,3)`, `(4,3)`, the `R_zz`
centre `(6,2)`, qubit `j`'s second leg `(10,3)`, `(11,3)`, `(12,3)`. -/
def coreSymbols : Finset (Site 2) :=
  {sq 2 3, sq 3 3, sq 4 3, sq 6 2, sq 10 3, sq 11 3, sq 12 3}

/-- Qubit 1's first leg `(2,1)`, `(3,1)`, `(4,1)` (Figs. S4(a), S3(a)). -/
def headSymbols : Finset (Site 2) :=
  {sq 2 1, sq 3 1, sq 4 1}

/-- Qubit `N`'s second leg `(10,1)`, `(11,1)`, `(12,1)` (Figs. S4(c), S3(a)). -/
def tailSymbols : Finset (Site 2) :=
  {sq 10 1, sq 11 1, sq 12 1}

/-- **The boxes with symbols of panel `j`**, measured in the `x`–`y` plane. -/
def panelSymbols (N j : ℕ) : Finset (Site 2) :=
  coreSymbols ∪ (if j = 1 then headSymbols else ∅) ∪ (if j = N - 1 then tailSymbols else ∅)

/-! ## The glued graph -/

/-- The qubit names: `(m, j, p)` is the site `p` of panel `j` of step `m`. -/
abbrev KQ : Type :=
  ℕ × ℕ × Site 2

/-- **The qubit that the site `p` of panel `j` of step `m` is** (`N` qubits): `(m, j, p)`, except the
sites shared with an earlier panel, which are named after it:
* the input `(5,1)` of panel `j ≥ 2` (qubit `j`) is panel `j − 1`'s output `(9,1)`;
* for `m ≥ 1`, the input `(1,1)` of panel 1 (qubit 1) is step `m − 1`'s output of qubit 1, `(13,3)` of
  panel 1, and the input `(1,3)` of panel `j` (qubit `j + 1`) is step `m − 1`'s output of qubit `j + 1`:
  `(13,3)` of panel `j + 1` if `j + 1 ≤ N − 1`, and `(13,1)` of panel `N − 1` if `j = N − 1`. -/
def kPlace (N m j : ℕ) (p : Site 2) : KQ :=
  if 2 ≤ j ∧ p = sq 5 1 then (m, j - 1, sq 9 1)
  else if 1 ≤ m ∧ j = 1 ∧ p = sq 1 1 then (m - 1, 1, sq 13 3)
  else if 1 ≤ m ∧ p = sq 1 3 then
    (if j + 1 < N then (m - 1, j + 1, sq 13 3) else (m - 1, j, sq 13 1))
  else (m, j, p)

/-- **Panel `j` of step `m`**, drawn (`panelSites`) and placed in the glued graph (`kPlace`). -/
def kPanel (N m j : ℕ) : Panel KQ 2 :=
  ⟨panelSites N j, kPlace N m j⟩

/-- The panels: steps `0, …, M − 1`, and panels `1, …, N − 1` in each. -/
def kIdx (N M : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range M ×ˢ Finset.Icc 1 (N - 1)

/-- **The qubits of the glued graph** of the `M`-step pattern (item KITAEVCHAIN's `gluedVerts`). -/
abbrev kVerts (N M : ℕ) : Finset KQ :=
  gluedVerts (kIdx N M) fun i => kPanel N i.1 i.2

/-- **The edges of the glued graph** (item KITAEVCHAIN's `gluedEdges`). -/
abbrev kEdges (N M : ℕ) : Finset (Sym2 KQ) :=
  gluedEdges (kIdx N M) fun i => kPanel N i.1 i.2

/-- **The input of wire `k` of step `m`** (the paper's qubit `k + 1`): the site `(1,1)` of panel 1 for
`k = 0`, `(1,3)` of panel `k` for `k ≥ 1`. -/
def kInAt (N m k : ℕ) : KQ :=
  if k = 0 then kPlace N m 1 (sq 1 1) else kPlace N m k (sq 1 3)

/-- **The output of wire `k` of step `m`**: `(13,3)` of panel `k + 1` for `k + 1 ≤ N − 1`, `(13,1)` of
panel `N − 1` for `k = N − 1`. -/
def kOutAt (N m k : ℕ) : KQ :=
  if k + 1 < N then kPlace N m (k + 1) (sq 13 3) else kPlace N m (N - 1) (sq 13 1)

lemma sq_eq_sq {c r c' r' : ℤ} : sq c r = sq c' r' ↔ c = c' ∧ r = r' := by
  constructor
  · intro h
    exact ⟨by simpa [ZZPATTERN.sq] using congrFun h 0, by simpa [ZZPATTERN.sq] using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma kPlace_own (N m j : ℕ) (p : Site 2) (h5 : p ≠ sq 5 1) (h1 : p ≠ sq 1 1) (h3 : p ≠ sq 1 3) :
    kPlace N m j p = (m, j, p) := by
  simp [kPlace, h5, h1, h3]

lemma kInAt_zero (N k : ℕ) : kInAt N 0 k = if k = 0 then (0, 1, sq 1 1) else (0, k, sq 1 3) := by
  unfold kInAt
  split_ifs with hk <;> simp [kPlace, sq_eq_sq]

lemma kOutAt_eq (N m k : ℕ) :
    kOutAt N m k = if k + 1 < N then (m, k + 1, sq 13 3) else (m, N - 1, sq 13 1) := by
  unfold kOutAt
  split_ifs <;> exact kPlace_own _ _ _ _ (by decide) (by decide) (by decide)

lemma mem_kVerts {N M m j : ℕ} (hm : m < M) (hj1 : 1 ≤ j) (hjN : j ≤ N - 1) {p : Site 2}
    (hp : p ∈ panelSites N j) : kPlace N m j p ∈ kVerts N M :=
  Finset.mem_biUnion.2 ⟨(m, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hm,
    Finset.mem_Icc.2 ⟨hj1, hjN⟩⟩, Finset.mem_image_of_mem _ hp⟩

lemma kInAt_mem {N M m : ℕ} (hN : 2 ≤ N) (hm : m < M) (k : Fin N) : kInAt N m k ∈ kVerts N M := by
  unfold kInAt
  split_ifs with hk
  · exact mem_kVerts hm le_rfl (by omega) (by simp [panelSites, headSites])
  · exact mem_kVerts hm (by omega) (by omega) (by simp [panelSites, coreSites])

lemma kOutAt_mem {N M m : ℕ} (hN : 2 ≤ N) (hm : m < M) (k : Fin N) : kOutAt N m k ∈ kVerts N M := by
  unfold kOutAt
  split_ifs with hk
  · exact mem_kVerts hm (by omega) (by omega) (by simp [panelSites, coreSites])
  · exact mem_kVerts hm (by omega) le_rfl (by simp [panelSites, tailSites])

lemma kInAt_zero_injective (N : ℕ) : Function.Injective (kInAt N 0) := by
  intro k k' h
  rw [kInAt_zero, kInAt_zero] at h
  split_ifs at h <;> simp_all [Prod.ext_iff, sq_eq_sq]

lemma kOutAt_inj (N m : ℕ) {k k' : ℕ} (hk : k < N) (hk' : k' < N) (h : kOutAt N m k = kOutAt N m k') :
    k = k' := by
  rw [kOutAt_eq, kOutAt_eq] at h
  split_ifs at h <;> simp_all [Prod.ext_iff, sq_eq_sq]
  omega

/-- **The gate cluster of the `M`-step pattern** (item GADGETTHM's `GateCluster` on the glued graph):
the inputs of step 0 and the outputs of step `M − 1`, in the order of the wires. -/
def kGateN (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) : GateCluster (kVerts N M) N where
  inp := ⟨fun k => ⟨kInAt N 0 k, kInAt_mem hN (by omega) k⟩,
    fun _ _ h => Fin.ext (kInAt_zero_injective N (congrArg Subtype.val h))⟩
  out := ⟨fun k => ⟨kOutAt N (M - 1) k, kOutAt_mem hN (by omega) k⟩,
    fun i j h => Fin.ext (kOutAt_inj N (M - 1) i.2 j.2 (congrArg Subtype.val h))⟩
  disj i j h := by
    have h' := congrArg (fun a : kVerts N M => (a : KQ).2.2 0) h
    simp only [Function.Embedding.coeFn_mk, kInAt_zero, kOutAt_eq] at h'
    split_ifs at h' <;> simp [ZZPATTERN.sq] at h'

/-- **The `M`-step pattern on the glued graph** (item KITAEVCHAIN's `OPat`): the qubits and edges of the
glued graph, the inputs of step 0 and the outputs of step `M − 1`. -/
def kPat (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) : OPat KQ N where
  C := kVerts N M
  E := kEdges N M
  edges_sub := gluedEdges_sub _ _
  inp := (kGateN N M hN hM).inp
  out := (kGateN N M hN hM).out

/-! ## Byproducts -/

/-- **The exponents of a byproduct on `N` wires** `∏_k Z_k^{z_k} X_k^{x_k}`: `z k`, `x k` for wire `k` (the
paper's qubit `k + 1`; `S_{Z_{k+1}}`, `S_{X_{k+1}}` of (S52)). -/
@[ext]
structure ExpsN where
  /-- The exponent of `Z` on each wire. -/
  z : ℕ → Fin 2
  /-- The exponent of `X` on each wire. -/
  x : ℕ → Fin 2

/-- No byproduct. -/
instance : Zero ExpsN :=
  ⟨⟨0, 0⟩⟩

/-- **The byproduct operator** `U_Σ = ∏_k Z_k^{z_k} X_k^{x_k}` on `N` wires (Eq. (S44) for `N` qubits; item VREG's
`siteProd`). -/
def uSigmaN (N : ℕ) (e : ExpsN) : Op N :=
  siteProd fun k : Fin N => pauliZMat ^ ((e.z k : Fin 2) : ℕ) * pauliXMat ^ ((e.x k : Fin 2) : ℕ)

/-! ## The outcome sums (S47)–(S53)

For panel `j`: `e` is the byproduct that arrives from the previous step, `t p` the outcome of the
panel's site `p` (the paper's `s^{(j)}_p`), `tp` that of panel `j − 1` (`s^{(j−1)}`). Qubit `j + 1` (wire `j`)
enters at `(1,3)`, takes its first leg on row 3 and leaves the `R_zz` pattern at `(9,1)`; qubit `j` (wire
`j − 1`) enters on row 1 (at `(1,1)` for `j = 1`, at `(5,1)` otherwise) and takes its second leg on row 3. -/

/-- (S50) `S_{ψ̄_{j+1}^{−1}}^{(j)} = s_{(1,3)}`, plus the incoming `Z` exponent of qubit `j + 1`. -/
def sLoM1 (j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  t (sq 1 3) + e.z j

/-- (S50) `S_{φ̄_{j+1}}^{(j)} = S_{ψ̄_{j+1}^{−1}}^{(j)} + s_{(3,3)}`. -/
def sLoPhi (j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  sLoM1 j e t + t (sq 3 3)

/-- (S50) `S_{ψ̄_{j+1}^3}^{(j)} = S_{φ̄_{j+1}}^{(j)} + s_{(5,3)} + s_{(6,2)} + s_{(7,1)} + s_{(9,1)} δ_{j,N−1}`. -/
def sLo3 (N j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  sLoPhi j e t + t (sq 5 3) + t (sq 6 2) + t (sq 7 1) + if j = N - 1 then t (sq 9 1) else 0

/-- (S50) `S_{ψ̄_{j+1}^1}^{(j)} = S_{ψ̄_{j+1}^3}^{(j)} + s_{(11,1)} δ_{j,N−1}`. -/
def sLo1 (N j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  sLo3 N j e t + if j = N - 1 then t (sq 11 1) else 0

/-- (S51) `S_{ψ̄_{j+1}^{−2}}^{(j)} = s_{(2,3)}`, plus the incoming `X` exponent of qubit `j + 1`. -/
def sLoM2 (j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  t (sq 2 3) + e.x j

/-- (S51) `S_{ψ̄_{j+1}^2}^{(j)} = S_{ψ̄_{j+1}^{−2}}^{(j)} + s_{(4,3)} + s_{(6,3)} + s_{(7,2)} + s_{(8,1)} + s_{(10,1)} δ_{j,N−1}`. -/
def sLo2 (N j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  sLoM2 j e t + t (sq 4 3) + t (sq 6 3) + t (sq 7 2) + t (sq 8 1) + if j = N - 1 then t (sq 10 1) else 0

/-- (S52) `S_{Z_{j+1}}^{(j)} = S_{ψ̄_{j+1}^1}^{(j)}`. -/
def sZLo (N j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  sLo1 N j e t

/-- (S52) `S_{X_{j+1}}^{(j)} = S_{ψ̄_{j+1}^2}^{(j)} + s_{(12,1)} δ_{j,N−1}`. -/
def sXLo (N j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  sLo2 N j e t + if j = N - 1 then t (sq 12 1) else 0

/-- (S48) `S_{ψ̄_j^{−1}}^{(j)} = s_{(1,1)}^{(1)} δ_{j,1}`, plus the incoming `Z` exponent of qubit 1. -/
def sUpM1 (j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  if j = 1 then t (sq 1 1) + e.z 0 else 0

/-- (S48) `S_{φ̄_j}^{(j)} = S_{ψ̄_j^{−1}}^{(j)} + s_{(3,1)}^{(1)} δ_{j,1}`. -/
def sUpPhi (j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  sUpM1 j e t + if j = 1 then t (sq 3 1) else 0

/-- (S48) `S_{ψ̄_j^3}^{(j)} = S_{φ̄_j}^{(j)} + s_{(5,1)} + s_{(6,2)} + s_{(7,3)} + s_{(9,3)}`, with (S53): plus
`S_{Z_j}^{(j−1)}` for `j ≥ 2`. -/
def sUp3 (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Fin 2 :=
  sUpPhi j e t + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 9 3) +
    if 2 ≤ j then sZLo N (j - 1) e tp else 0

/-- (S48) `S_{ψ̄_j^1}^{(j)} = S_{ψ̄_j^3}^{(j)} + s_{(11,3)}` (with (S53), `S_{Z_j}^{(j−1)}` once, through `S_{ψ̄_j^3}`). -/
def sUp1 (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Fin 2 :=
  sUp3 N j e t tp + t (sq 11 3)

/-- (S49) `S_{ψ̄_j^{−2}}^{(j)} = s_{(2,1)}^{(1)} δ_{j,1}`, plus the incoming `X` exponent of qubit 1. -/
def sUpM2 (j : ℕ) (e : ExpsN) (t : Site 2 → Fin 2) : Fin 2 :=
  if j = 1 then t (sq 2 1) + e.x 0 else 0

/-- (S49) `S_{ψ̄_j^2}^{(j)} = S_{ψ̄_j^{−2}}^{(j)} + s_{(4,1)}^{(1)} δ_{j,1} + s_{(6,1)} + s_{(7,2)} + s_{(8,3)} + s_{(10,3)}`,
with (S53): plus `S_{X_j}^{(j−1)}` for `j ≥ 2`. -/
def sUp2 (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Fin 2 :=
  sUpM2 j e t + (if j = 1 then t (sq 4 1) else 0) + t (sq 6 1) + t (sq 7 2) + t (sq 8 3) +
    t (sq 10 3) + if 2 ≤ j then sXLo N (j - 1) e tp else 0

/-- (S52) `S_{Z_j}^{(j)} = S_{ψ̄_j^1}^{(j)}`. -/
def sZUp (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Fin 2 :=
  sUp1 N j e t tp

/-- (S52) `S_{X_j}^{(j)} = S_{ψ̄_j^2}^{(j)} + s_{(12,3)}`. -/
def sXUp (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Fin 2 :=
  sUp2 N j e t tp + t (sq 12 3)

/-- (S47) `S_{φ̄_{j,j+1}}^{(j)} = [s_{(2,1)}^{(1)} + s_{(4,1)}^{(1)}] δ_{j,1} + s_{(2,3)} + s_{(4,3)} + s_{(6,1)} + s_{(6,3)} + s_{(7,2)}`,
with (S53): plus `S_{X_j}^{(j−1)}` for `j ≥ 2`; plus the incoming `X` exponents of qubit `j + 1` and, for
`j = 1`, of qubit 1. -/
def sPhiJ (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Fin 2 :=
  (if j = 1 then t (sq 2 1) + t (sq 4 1) else 0) + t (sq 2 3) + t (sq 4 3) + t (sq 6 1) + t (sq 6 3) +
    t (sq 7 2) + (if 2 ≤ j then sXLo N (j - 1) e tp else 0) + (e.x j + if j = 1 then e.x 0 else 0)

/-- **The byproduct after a step** (S52), with `sl j` the outcomes of panel `j`: wire `k ≤ N − 2` (qubit
`k + 1`) leaves panel `k + 1` with `S_{Z_{k+1}}^{(k+1)}`, `S_{X_{k+1}}^{(k+1)}`; wire `N − 1` leaves panel `N − 1` with
`S_{Z_N}^{(N−1)}`, `S_{X_N}^{(N−1)}`. -/
def stepOutN (N : ℕ) (e : ExpsN) (sl : ℕ → Site 2 → Fin 2) : ExpsN :=
  ⟨fun k => if k + 1 < N then sZUp N (k + 1) e (sl (k + 1)) (sl k) else sZLo N (N - 1) e (sl (N - 1)),
    fun k => if k + 1 < N then sXUp N (k + 1) e (sl (k + 1)) (sl k) else sXLo N (N - 1) e (sl (N - 1))⟩

/-- The outcomes of panel `j` of step `m`, read from an outcome string `s` on the qubits of the glued
graph: `p ↦ s(kPlace N m j p)`. -/
def kOutcomes (N m : ℕ) (s : KQ → Fin 2) (j : ℕ) (p : Site 2) : Fin 2 :=
  s (kPlace N m j p)

/-- **The byproduct after the first `m` steps** on the branch `s`: none before step 0, and (S52) for
each step with the byproduct that arrives at it. -/
def kExpsN (N : ℕ) (s : KQ → Fin 2) : ℕ → ExpsN
  | 0 => 0
  | m + 1 => stepOutN N (kExpsN N s m) (kOutcomes N m s)

/-! ## Measurement angles (Eqs. (4), (S38), (S46)) -/

/-- **The measured angle at the site `p` of panel `j`**, with `φ = φ_M`, `g = g_μ`: `ψ̄^r = P_{ψ̄^r} ψ^r` with
`ψ^{−1} = −α`, `ψ^{−2} = −β`, `ψ^3 = γ`, `ψ^2 = β`, `ψ^1 = α`; `φ̄ = −P_{φ̄}(2g φ + γ)`; `φ̄_{j,j+1} = 2P_{φ̄_{j,j+1}} φ` (S46);
`P_θ = (−1)^{S_θ}`. (`0` at the sites measured along `x̂`.) -/
def gAngle (N : ℕ) (φ g : ℝ) (j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) (p : Site 2) : ℝ :=
  -- qubit `j`: first leg on row 1 (panel 1 only), second leg on row 3
  if p = sq 2 1 then psign (sUpM1 j e t) * (-αE)
  else if p = sq 3 1 then psign (sUpM2 j e t) * (-βE)
  else if p = sq 4 1 then -(psign (sUpPhi j e t) * (2 * g * φ + γE))
  else if p = sq 10 3 then psign (sUp3 N j e t tp) * γE
  else if p = sq 11 3 then psign (sUp2 N j e t tp) * βE
  else if p = sq 12 3 then psign (sUp1 N j e t tp) * αE
  -- qubit `j + 1`: first leg on row 3, second leg on row 1 (panel `N − 1` only)
  else if p = sq 2 3 then psign (sLoM1 j e t) * (-αE)
  else if p = sq 3 3 then psign (sLoM2 j e t) * (-βE)
  else if p = sq 4 3 then -(psign (sLoPhi j e t) * (2 * g * φ + γE))
  else if p = sq 10 1 then psign (sLo3 N j e t) * γE
  else if p = sq 11 1 then psign (sLo2 N j e t) * βE
  else if p = sq 12 1 then psign (sLo1 N j e t) * αE
  -- the `R_zz` centre
  else if p = sq 6 2 then 2 * psign (sPhiJ N j e t tp) * φ
  else 0

/-- **The measurement direction at the site `p` of panel `j`**: `𝓑(gAngle …)` (item CLUSTERGATES' `xyDir`)
at the boxes with symbols, `x̂` elsewhere. -/
def gDir (N : ℕ) (φ g : ℝ) (j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) (p : Site 2) :
    EuclideanSpace ℝ (Fin 3) :=
  if p ∈ panelSymbols N j then xyDir (gAngle N φ g j e t tp p) else xDir

/-- **The measurement direction of the qubit `(m, j, p)`** of the glued graph on the branch `s`: that of
the site `p` of panel `j` of step `m`, with the byproduct of the first `m` steps, the outcomes of panel
`j` and those of panel `j − 1`. -/
def chainDir (N : ℕ) (φ g : ℝ) (s : KQ → Fin 2) (a : KQ) : EuclideanSpace ℝ (Fin 3) :=
  gDir N φ g a.2.1 (kExpsN N s a.1) (kOutcomes N a.1 s a.2.1) (kOutcomes N a.1 s (a.2.1 - 1)) a.2.2

/-! ## Rounds and counts -/

/-- **The measurement round of the qubit `(m, j, p)`**: panel `j` of step `m` uses the rounds
`13(m(N − 1) + j − 1) + 1` to `13(m(N − 1) + j − 1) + 12` (item KITAEVMBQC's `localRank` of Fig. S3(a)). -/
def chainRank (N : ℕ) (a : KQ) : ℕ :=
  13 * (a.1 * (N - 1) + (a.2.1 - 1)) + localRank a.2.2

/-- **The inputs of the steps** ("input qubits lying at the end of information flow", SM §V.A): the
inputs of the `N` wires of every step `m < M`. -/
def chainInputs (N M : ℕ) : Finset KQ :=
  (Finset.range M).biUnion fun m => (Finset.range N).image (kInAt N m)

/-- **A qubit measured off `x̂`**: its site is a box with a symbol of its panel. -/
def chainAdaptive (N : ℕ) (a : KQ) : Prop :=
  a.2.2 ∈ panelSymbols N a.2.1

instance (N : ℕ) : DecidablePred (chainAdaptive N) := fun a =>
  inferInstanceAs (Decidable (a.2.2 ∈ panelSymbols N a.2.1))

end

end QCertBench.KITAEVGEN
