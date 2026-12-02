import QCertBench.HUBBARDEND.Statement

/-!
# HUBBARDGEN: the Hubbard chain's measurement pattern for every `N` and `M` (definitions)

Item `HUBBARDGEN` (`items/HUBBARDGEN/ITEM.md`), library block `hubbardmbqc` (family MBSIM), third of three
parts (scope option C of 2026-11-16, `items/HUBBARDMBQC/SCOPE_2026-11-16.md`): the pattern of Fig. 2(b) /
Fig. S5 on `2N` wires, panels `V_g^{(1)}, …, V_g^{(N−2)}` then `W_g^{(N−1)}` (`W_g^{(1)}` alone for `N = 2`),
repeated `M` times, on item KITAEVCHAIN's glued graph (issue MBS-15). This file only defines;
`QCertBench.HUBBARDGEN.Statement` states the claims. The panels, sums, angles, gates and the Trotter step
are item HUBBARDMBQC's frozen definitions; (S57) is item HUBBARDEND's.

## Sources

* S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, arXiv:2110.14642v2 (library source
  `LQRSS22`): main text §IV, Eqs. (5)–(7), Fig. 2(b) (p. 4: "The Hubbard chain measurement pattern can also
  be concatenated to time-evolve larger `N` or `M`"); Table I (p. 5). Supplemental Material (SM page `k`
  is PDF page `k + 7`): §III.B, Eqs. (S54)–(S97), Figs. S5–S6 (SM pp. 9–13); §V.B (SM pp. 14–15).
* R. Raussendorf, D. E. Browne, H. J. Briegel, arXiv:quant-ph/0301052v2 (`RBB03`): Scheme 1 and the
  concatenation of gate simulations (item KITAEVCHAIN's framework).

Checked against rendered PDF pages on 2026-11-16: (S91)–(S97) at 300 dpi and Fig. S6 at 220 dpi (PDF
p. 20), main text p. 4 at 110 dpi, SM §V.B in layout text (PDF pp. 21–22).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Panels.** Panel `j` (`1 ≤ j ≤ N − 1`) of a step acts on the paper's qubits `2j − 1, …, 2j + 2`, the
  wires `2j − 2, …, 2j + 1` of `2N` (its local wires `0, …, 3`). It is Fig. S5(b) (`W_g^{(N−1)}`,
  HUBBARDMBQC's `last = true`) when `j = N − 1` (`isW`), and Fig. S5(a) (`V_g^{(j)}`) otherwise.
* **The glued graph** (item KITAEVCHAIN's `gluedVerts`, `gluedEdges`; MBS-15). The qubit names are
  `(m, j, q)`: the qubit `q` of panel `j` of step `m`, where `q` is a drawn site after the panel's own red
  arrows (HUBBARDMBQC's `hMerge`). The drawn site `p` of panel `(m, j)` is the qubit
  `hPlace N m j p = hQubit N m j (hMerge p)`; `hQubit` names the inputs shared with earlier panels after
  them:
  - panel `j ≥ 2`'s inputs `(1,1)`, `(5,3)` (qubits `2j − 1`, `2j`) are panel `j − 1`'s outputs `(39,5)`,
    `(43,7)` (Fig. S6; panel `j` sits at offset `(38, 4)` from panel `j − 1`);
  - for `m ≥ 1`, panel 1's inputs `(1,1)`, `(5,3)` (qubits 1, 2) and panel `j`'s inputs `(1,5)`, `(21,7)`
    (qubits `2j + 1`, `2j + 2`) are step `m − 1`'s outputs of the same qubits: qubit `2i − 1` at `(47,3)`
    and qubit `2i` at `(47,1)` of panel `i ≤ N − 1`; qubits `2N − 1`, `2N` at `(47,7)`, `(47,5)` of panel
    `N − 1`.
  The edges are the images of the panels' lattice edges (`Panel.edges`, MBS-8 (c)).
* **Logical qubits.** Wire `k` (the paper's qubit `k + 1`) enters step `m` at `hInAt N m k` and leaves it at
  `hOutAt N m k`; the pattern's inputs are those of step 0, its outputs those of step `M − 1`.
* **Measurements** (Eq. (7), (S60), (S87)). Every qubit that is not an output is measured. The site `p` of
  panel `(m, j)` is measured at HUBBARDMBQC's `hDir` with the panel's outcomes and the byproduct that
  enters the panel (`hChainDir`); a shared qubit is measured along `x̂` from both panels.
* **The byproduct that enters a panel** (`hEnter`; (S91)–(S97) with MBS-18, and the step-to-step
  propagation). On its local wires `0, 1` panel `j ≥ 2` receives panel `j − 1`'s byproduct on that panel's
  wires `2, 3` ((S79)–(S82): `S_{Z_{2j−1}}^{(j−1)}`, `S_{X_{2j−1}}^{(j−1)}`, `S_{Z_{2j}}^{(j−1)}`, `S_{X_{2j}}^{(j−1)}`); on
  its other wires (all four for panel 1) it receives the byproduct that arrived at the step. HUBBARDMBQC's
  sums add an entering byproduct by Pauli propagation, so for `j ≥ 2` this is (S91)–(S97), with (S63),
  (S64) also gaining `S_{X_{2j}}^{(j−1)}` (MBS-18); the step-to-step propagation (not printed) is the same
  rule.
* **The byproduct after a step** (`hStepOut`): wire `k ≤ 2N − 3` leaves panel `⌊k/2⌋ + 1` on its local
  wire `k mod 2` ((S75)–(S78)); wires `2N − 2`, `2N − 1` leave panel `N − 1` on its local wires 2, 3
  ((S83)–(S86)). `hExps N s m` is the byproduct after the first `m` steps.
* **Rounds** (`hRank`, `hChainRank`): panel `(m, j)` uses the rounds `48(m(N − 1) + j − 1) + hRank p`; within
  a panel the round of a site is its column, three later at the six centres of the `R_zzz` and `R_zz`
  patterns.
* **Counts** (SM §V.B, MBS-8 (e)) use item KITAEVMBQC's `slcsCount` and `ccsCount` unchanged, on the gate
  cluster `hGateN` of the glued graph: the step inputs (`hChainInputs`) are not counted, and the
  compactified count keeps the boxes with symbols (`hChainAdaptive`).
* **The exact Trotter product** (`hubbardExact`). Eq. (6) is "the first-order Trotterized form of
  `exp(−iH_H t)`" with the on-site identity terms left out. `hubbardExact` keeps every term of the qubit
  form of `H_H` (item JORDANWIGNER's `hubbardQubit`, expanded by its `QubitHamiltonians`):
  `e^{−iτh}` for `h = (w/2) σ_x σ_z σ_x`, `(w/2) σ_y σ_z σ_y` on the qubits `k, k + 1, k + 2` and
  `h = (U/4) I`, `(U/4) Z_{2j−1} Z_{2j}`, `(U/4) Z_{2j−1}`, `(U/4) Z_{2j}` for each site `j`, `τ = t/M`, in the
  order of HUBBARDMBQC's `hubbardStep`.
-/

namespace QCertBench.HUBBARDGEN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.ZZPATTERN QCertBench.JORDANWIGNER QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN
  QCertBench.KITAEVGEN QCertBench.HUBBARDMBQC

noncomputable section

/-! ## The panels of a step -/

/-- **Panel `j` of a step is Fig. S5(b)** (`W_g^{(N−1)}`) when `j = N − 1`, Fig. S5(a) (`V_g^{(j)}`)
otherwise. -/
def isW (N j : ℕ) : Bool :=
  decide (j = N - 1)

/-! ## The glued graph -/

/-- The qubit names: `(m, j, q)` is the qubit `q` (a drawn site, after the panel's red arrows) of panel
`j` of step `m`. -/
abbrev HQ : Type :=
  ℕ × ℕ × Site 2

/-- **The qubit that the qubit `q` of panel `j` of step `m` is** (`N` sites): `(m, j, q)`, except the
inputs shared with an earlier panel, named after it:
* panel `j ≥ 2`'s inputs `(1,1)`, `(5,3)` are panel `j − 1`'s outputs `(39,5)`, `(43,7)`;
* for `m ≥ 1`, panel 1's inputs `(1,1)`, `(5,3)` are step `m − 1`'s outputs `(47,3)`, `(47,1)` of panel 1,
  and panel `j`'s inputs `(1,5)`, `(21,7)` (the paper's qubits `2j + 1`, `2j + 2`) are step `m − 1`'s outputs
  of these qubits: `(47,3)`, `(47,1)` of panel `j + 1` if `j + 1 ≤ N − 1`, and `(47,7)`, `(47,5)` of panel
  `N − 1` if `j = N − 1`. -/
def hQubit (N m j : ℕ) (q : Site 2) : HQ :=
  if 2 ≤ j ∧ q = sq 1 1 then (m, j - 1, sq 39 5)
  else if 2 ≤ j ∧ q = sq 5 3 then (m, j - 1, sq 43 7)
  else if 1 ≤ m ∧ j = 1 ∧ q = sq 1 1 then (m - 1, 1, sq 47 3)
  else if 1 ≤ m ∧ j = 1 ∧ q = sq 5 3 then (m - 1, 1, sq 47 1)
  else if 1 ≤ m ∧ q = sq 1 5 then
    (if j + 1 < N then (m - 1, j + 1, sq 47 3) else (m - 1, j, sq 47 7))
  else if 1 ≤ m ∧ q = sq 21 7 then
    (if j + 1 < N then (m - 1, j + 1, sq 47 1) else (m - 1, j, sq 47 5))
  else (m, j, q)

/-- **The qubit that the drawn site `p` of panel `j` of step `m` is**: the panel's red arrows first
(HUBBARDMBQC's `hMerge`), then `hQubit`. -/
def hPlace (N m j : ℕ) (p : Site 2) : HQ :=
  hQubit N m j (hMerge p)

/-- **Panel `j` of step `m`**, drawn (HUBBARDMBQC's `hSites`) and placed in the glued graph (`hPlace`). -/
def hPanelAt (N m j : ℕ) : Panel HQ 2 :=
  ⟨hSites (isW N j), hPlace N m j⟩

/-- The panels: steps `0, …, M − 1`, and panels `1, …, N − 1` in each. -/
def hIdx (N M : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range M ×ˢ Finset.Icc 1 (N - 1)

/-- **The qubits of the glued graph** of the `M`-step pattern (item KITAEVCHAIN's `gluedVerts`). -/
abbrev hVerts (N M : ℕ) : Finset HQ :=
  gluedVerts (hIdx N M) fun i => hPanelAt N i.1 i.2

/-- **The edges of the glued graph** (item KITAEVCHAIN's `gluedEdges`). -/
abbrev hEdges (N M : ℕ) : Finset (Sym2 HQ) :=
  gluedEdges (hIdx N M) fun i => hPanelAt N i.1 i.2

/-- **The input of wire `k` of step `m`** (the paper's qubit `k + 1`): `(1,1)`, `(5,3)` of panel 1 for
`k = 0, 1`; `(1,5)` (`k` even) or `(21,7)` (`k` odd) of panel `⌊k/2⌋` for `k ≥ 2`. -/
def hInAt (N m k : ℕ) : HQ :=
  if k = 0 then hPlace N m 1 (sq 1 1)
  else if k = 1 then hPlace N m 1 (sq 5 3)
  else hPlace N m (k / 2) (if k % 2 = 0 then sq 1 5 else sq 21 7)

/-- **The output of wire `k` of step `m`**: `(47,3)` (`k` even) or `(47,1)` (`k` odd) of panel
`⌊k/2⌋ + 1` for `k ≤ 2N − 3`; `(47,7)`, `(47,5)` of panel `N − 1` for `k = 2N − 2`, `2N − 1` (the labels
before the red X of Fig. S5). -/
def hOutAt (N m k : ℕ) : HQ :=
  if k + 2 < 2 * N then hPlace N m (k / 2 + 1) (if k % 2 = 0 then sq 47 3 else sq 47 1)
  else hPlace N m (N - 1) (if k % 2 = 0 then sq 47 7 else sq 47 5)

lemma hQubit_own (N m j : ℕ) (q : Site 2) (h1 : q ≠ sq 1 1) (h2 : q ≠ sq 5 3) (h3 : q ≠ sq 1 5)
    (h4 : q ≠ sq 21 7) : hQubit N m j q = (m, j, q) := by
  simp [hQubit, h1, h2, h3, h4]

lemma hMerge_fix : hMerge (sq 1 1) = sq 1 1 ∧ hMerge (sq 5 3) = sq 5 3 ∧ hMerge (sq 1 5) = sq 1 5 ∧
    hMerge (sq 21 7) = sq 21 7 ∧ hMerge (sq 47 3) = sq 47 3 ∧ hMerge (sq 47 1) = sq 47 1 ∧
    hMerge (sq 47 7) = sq 47 7 ∧ hMerge (sq 47 5) = sq 47 5 ∧ hMerge (sq 39 5) = sq 39 5 ∧
    hMerge (sq 43 7) = sq 43 7 := by
  decide

lemma hInAt_zero (N k : ℕ) :
    hInAt N 0 k = if k = 0 then (0, 1, sq 1 1) else if k = 1 then (0, 1, sq 5 3)
      else (0, k / 2, if k % 2 = 0 then sq 1 5 else sq 21 7) := by
  obtain ⟨m11, m53, m15, m217, -⟩ := hMerge_fix
  unfold hInAt hPlace
  split_ifs with h0 h1 h2
  · rw [m11]; simp [hQubit]
  · rw [m53]; simp [hQubit, sq_eq_sq]
  · rw [m15]; simp [hQubit, sq_eq_sq]
  · rw [m217]; simp [hQubit, sq_eq_sq]

lemma hOutAt_eq (N m k : ℕ) :
    hOutAt N m k = if k + 2 < 2 * N then (m, k / 2 + 1, if k % 2 = 0 then sq 47 3 else sq 47 1)
      else (m, N - 1, if k % 2 = 0 then sq 47 7 else sq 47 5) := by
  obtain ⟨-, -, -, -, m473, m471, m477, m475, -⟩ := hMerge_fix
  unfold hOutAt hPlace
  split_ifs
  · rw [m473]; exact hQubit_own _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [m471]; exact hQubit_own _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [m477]; exact hQubit_own _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · rw [m475]; exact hQubit_own _ _ _ _ (by decide) (by decide) (by decide) (by decide)

lemma mem_hVerts {N M m j : ℕ} (hm : m < M) (hj1 : 1 ≤ j) (hjN : j ≤ N - 1) {p : Site 2}
    (hp : p ∈ hSites (isW N j)) : hPlace N m j p ∈ hVerts N M :=
  Finset.mem_biUnion.2 ⟨(m, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hm,
    Finset.mem_Icc.2 ⟨hj1, hjN⟩⟩, Finset.mem_image_of_mem _ hp⟩

/-- The inputs and outputs of a panel are drawn sites. -/
lemma io_mem (last : Bool) : sq 1 1 ∈ hSites last ∧ sq 5 3 ∈ hSites last ∧ sq 1 5 ∈ hSites last ∧
    sq 21 7 ∈ hSites last ∧ sq 47 3 ∈ hSites last ∧ sq 47 1 ∈ hSites last := by
  cases last <;> simp [hSites, wSites, vSites, mem_seg]

lemma io_mem_w : sq 47 7 ∈ hSites true ∧ sq 47 5 ∈ hSites true := by
  simp [hSites, wSites, vSites, mem_seg]

lemma hInAt_mem {N M m : ℕ} (hN : 2 ≤ N) (hm : m < M) (k : Fin (2 * N)) : hInAt N m k ∈ hVerts N M := by
  obtain ⟨k, hk⟩ := k
  show hInAt N m k ∈ hVerts N M
  unfold hInAt
  split_ifs with h0 h1 h2
  · exact mem_hVerts hm le_rfl (by omega) (io_mem _).1
  · exact mem_hVerts hm le_rfl (by omega) (io_mem _).2.1
  · exact mem_hVerts hm (by omega) (by omega) (io_mem _).2.2.1
  · exact mem_hVerts hm (by omega) (by omega) (io_mem _).2.2.2.1

lemma hOutAt_mem {N M m : ℕ} (hN : 2 ≤ N) (hm : m < M) (k : Fin (2 * N)) : hOutAt N m k ∈ hVerts N M := by
  obtain ⟨k, hk⟩ := k
  show hOutAt N m k ∈ hVerts N M
  have hw : isW N (N - 1) = true := by simp [isW]
  unfold hOutAt
  split_ifs with h0 h1 h2
  · exact mem_hVerts hm (by omega) (by omega) (io_mem _).2.2.2.2.1
  · exact mem_hVerts hm (by omega) (by omega) (io_mem _).2.2.2.2.2
  · exact mem_hVerts hm (by omega) le_rfl (hw ▸ io_mem_w.1)
  · exact mem_hVerts hm (by omega) le_rfl (hw ▸ io_mem_w.2)

lemma hInAt_zero_injective (N : ℕ) : Function.Injective (hInAt N 0) := by
  intro k k' h
  rw [hInAt_zero, hInAt_zero] at h
  split_ifs at h <;> simp_all [Prod.ext_iff, sq_eq_sq] <;> omega

lemma hOutAt_inj (N m : ℕ) {k k' : ℕ} (hk : k < 2 * N) (hk' : k' < 2 * N)
    (h : hOutAt N m k = hOutAt N m k') : k = k' := by
  rw [hOutAt_eq, hOutAt_eq] at h
  split_ifs at h <;> simp_all [Prod.ext_iff, sq_eq_sq] <;> omega

/-- **The gate cluster of the `M`-step pattern** (item GADGETTHM's `GateCluster` on the glued graph): the
inputs of step 0 and the outputs of step `M − 1`, in the order of the wires. -/
def hGateN (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) : GateCluster (hVerts N M) (2 * N) where
  inp := ⟨fun k => ⟨hInAt N 0 k, hInAt_mem hN (by omega) k⟩,
    fun _ _ h => Fin.ext (hInAt_zero_injective N (congrArg Subtype.val h))⟩
  out := ⟨fun k => ⟨hOutAt N (M - 1) k, hOutAt_mem hN (by omega) k⟩,
    fun i j h => Fin.ext (hOutAt_inj N (M - 1) i.2 j.2 (congrArg Subtype.val h))⟩
  disj i j h := by
    have h' := congrArg (fun a : hVerts N M => (a : HQ).2.2 0) h
    simp only [Function.Embedding.coeFn_mk, hInAt_zero, hOutAt_eq] at h'
    split_ifs at h' <;> simp [ZZPATTERN.sq] at h'

/-- **The `M`-step pattern on the glued graph** (item KITAEVCHAIN's `OPat`): the qubits and edges of the
glued graph, the inputs of step 0 and the outputs of step `M − 1`. -/
def hPat (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) : OPat HQ (2 * N) where
  C := hVerts N M
  E := hEdges N M
  edges_sub := gluedEdges_sub _ _
  inp := (hGateN N M hN hM).inp
  out := (hGateN N M hN hM).out

/-! ## Byproducts -/

/-- **The byproduct entering panel `j` of a step**, on its local wires `w = 0, …, 3` (the global wires
`2j − 2 + w`): with `e` the byproduct that arrived at the step and `sl i` the outcomes of panel `i`. Panel
`j ≥ 2` receives on its wires `0, 1` panel `j − 1`'s byproduct (HUBBARDMBQC's `panelOut`, (S75)–(S82)) on
that panel's wires `2, 3` ((S91)–(S97) with MBS-18); every other wire carries `e`. -/
def hEnter (N : ℕ) (e : ExpsN) (sl : ℕ → Site 2 → Fin 2) : ℕ → ExpsN
  | 0 => 0
  | j + 1 =>
    ⟨fun w => if 1 ≤ j ∧ w < 2 then (panelOut (isW N j) (hEnter N e sl j) (sl j)).z (w + 2)
        else e.z (2 * j + w),
      fun w => if 1 ≤ j ∧ w < 2 then (panelOut (isW N j) (hEnter N e sl j) (sl j)).x (w + 2)
        else e.x (2 * j + w)⟩

/-- **The byproduct after panel `j` of a step** on its four wires (HUBBARDMBQC's `panelOut`). -/
def hPOut (N : ℕ) (e : ExpsN) (sl : ℕ → Site 2 → Fin 2) (j : ℕ) : ExpsN :=
  panelOut (isW N j) (hEnter N e sl j) (sl j)

/-- **The byproduct after a step** on the `2N` wires: wire `k ≤ 2N − 3` leaves panel `⌊k/2⌋ + 1` on its local
wire `k mod 2`; wires `2N − 2`, `2N − 1` leave panel `N − 1` on its local wires `2`, `3`. -/
def hStepOut (N : ℕ) (e : ExpsN) (sl : ℕ → Site 2 → Fin 2) : ExpsN :=
  ⟨fun k => if k + 2 < 2 * N then (hPOut N e sl (k / 2 + 1)).z (k % 2)
      else (hPOut N e sl (N - 1)).z (k + 4 - 2 * N),
    fun k => if k + 2 < 2 * N then (hPOut N e sl (k / 2 + 1)).x (k % 2)
      else (hPOut N e sl (N - 1)).x (k + 4 - 2 * N)⟩

/-- The outcomes of panel `j` of step `m`, read from an outcome string `s` on the qubits of the glued
graph: `p ↦ s(hPlace N m j p)` (the paper's `s^{(j)}_p`). -/
def hOutcomes (N m : ℕ) (s : HQ → Fin 2) (j : ℕ) (p : Site 2) : Fin 2 :=
  s (hPlace N m j p)

/-- **The byproduct after the first `m` steps** on the branch `s`: none before step 0, then `hStepOut` for
each step with the byproduct that arrives at it. -/
def hExps (N : ℕ) (s : HQ → Fin 2) : ℕ → ExpsN
  | 0 => 0
  | m + 1 => hStepOut N (hExps N s m) (hOutcomes N m s)

/-! ## Measurement directions -/

/-- **The measurement direction of the qubit `(m, j, q)`** of the glued graph on the branch `s`, with
`φ = φ_M`, `g = g_U`: HUBBARDMBQC's `hDir` of panel `j` (Fig. S5(b) when `j = N − 1`) at the site `q`, with
the byproduct entering the panel and the panel's outcomes. -/
def hChainDir (N : ℕ) (φ g : ℝ) (s : HQ → Fin 2) (a : HQ) : EuclideanSpace ℝ (Fin 3) :=
  hDir (isW N a.2.1) φ g (hEnter N (hExps N s a.1) (hOutcomes N a.1 s) a.2.1)
    (hOutcomes N a.1 s a.2.1) a.2.2

/-! ## Rounds and counts -/

/-- **The round of the site `p` within its panel**: its column, three later at the centres `(7,3)`,
`(17,3)`, `(25,5)`, `(35,5)` of the `R_zzz` patterns and `(44,2)`, `(44,6)` of the `R_zz` patterns. -/
def hRank (p : Site 2) : ℕ :=
  if p = sq 7 3 ∨ p = sq 17 3 ∨ p = sq 25 5 ∨ p = sq 35 5 ∨ p = sq 44 2 ∨ p = sq 44 6 then
    (p 0).toNat + 3
  else (p 0).toNat

/-- **The measurement round of the qubit `(m, j, q)`**: panel `j` of step `m` uses the rounds
`48(m(N − 1) + j − 1) + hRank q`. -/
def hChainRank (N : ℕ) (a : HQ) : ℕ :=
  48 * (a.1 * (N - 1) + (a.2.1 - 1)) + hRank a.2.2

/-- **The inputs of the steps** ("input qubits lying at the end of information flow", SM §V.B): the inputs
of the `2N` wires of every step `m < M`. -/
def hChainInputs (N M : ℕ) : Finset HQ :=
  (Finset.range M).biUnion fun m => (Finset.range (2 * N)).image (hInAt N m)

/-- **A qubit measured off `x̂`**: its site is a box with a symbol of its panel. -/
def hChainAdaptive (N : ℕ) (a : HQ) : Prop :=
  a.2.2 ∈ hSymbols (isW N a.2.1)

instance (N : ℕ) : DecidablePred (hChainAdaptive N) := fun a =>
  inferInstanceAs (Decidable (a.2.2 ∈ hSymbols (isW N a.2.1)))

/-! ## The exact Trotter product of `exp(−iH_H t)` -/

/-- `e^{−iτh}`, `τ = t/M`. -/
def tExp {n : ℕ} (t : ℝ) (M : ℕ) (h : Op n) : Op n :=
  NormedSpace.exp ((-(Complex.I * ((t / M : ℝ) : ℂ))) • h)

/-- **The hopping terms** `e^{−iτ(w/2)σ_x σ_z σ_x} e^{−iτ(w/2)σ_y σ_z σ_y}` on the wires `k, k + 1, k + 2` of `n`, and
the identity when `k + 2 ≥ n`. -/
def hopE (n k : ℕ) (w t : ℝ) (M : ℕ) : Op n :=
  if h : k + 2 < n then
    tExp t M (((w : ℂ) / 2) • pauliString (str3 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, h⟩ 1 3 1)) *
      tExp t M (((w : ℂ) / 2) • pauliString (str3 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, h⟩ 2 3 2))
  else 1

/-- **The on-site terms of site `j`** (`j` counted from 1; the wires `2j − 2`, `2j − 1`):
`e^{−iτ(U/4)I} e^{−iτ(U/4)Z Z} e^{−iτ(U/4)Z} e^{−iτ(U/4)Z}`, from `(U/4)(I + Z_{2j−1})(I + Z_{2j})`. -/
def siteE (n j : ℕ) (U t : ℝ) (M : ℕ) : Op n :=
  if h : 2 * j - 1 < n ∧ 1 ≤ j then
    tExp t M (((U : ℂ) / 4) • (1 : Op n)) *
      tExp t M (((U : ℂ) / 4) • pauliString (str2 ⟨2 * j - 2, by omega⟩ ⟨2 * j - 1, h.1⟩ 3 3)) *
      tExp t M (((U : ℂ) / 4) • pauliString (str1 ⟨2 * j - 2, by omega⟩ 3)) *
      tExp t M (((U : ℂ) / 4) • pauliString (str1 ⟨2 * j - 1, h.1⟩ 3))
  else 1

/-- **The first-order Trotter step of `exp(−iH_H t)` with every term of `H_H`** (main text p. 4, Eq. (6);
item JORDANWIGNER's `hubbardQubit`): the hopping terms `k = 1, …, 2N − 2` in time order, then the on-site
terms of the sites `1, …, N`, each `e^{−iτh}` with `τ = t/M`. Eq. (6) (`hubbardStep`) is this without the
factors `e^{−iτ(U/4)I}`. -/
def hubbardExact (N : ℕ) (w U t : ℝ) (M : ℕ) : Op (2 * N) :=
  ((List.range N).map fun j => siteE (2 * N) (j + 1) U t M).prod *
    ((List.range (2 * N - 2)).reverse.map fun k => hopE (2 * N) k w t M).prod

end

end QCertBench.HUBBARDGEN
