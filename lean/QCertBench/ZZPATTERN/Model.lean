import QCertBench.JORDANWIGNER.Model
import QCertBench.CLUSTER2DUNIV.Model

/-!
# ZZPATTERN: measurement patterns for `R_zz` and `R_zzz` on square-lattice cluster states (definitions)

Item `ZZPATTERN` (`items/ZZPATTERN/ITEM.md`), library block `zzpattern` (family MBSIM). This file only
defines; `QCertBench.ZZPATTERN.Statement` states the item's claims. Later MBSIM items (`compactify`,
`kitaevmbqc`, `hubbardmbqc`) build on these definitions, so every definition below is part of the
frozen statement.

## Sources

* S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, *Measurement-based time evolution for
  quantum simulation of fermionic systems*, arXiv:2110.14642v2 (library source `LQRSS22`). Main text
  p. 2 (Fig. 1(c) and the counts). Supplemental Material (SM page `k` is PDF page `k + 7`): §I,
  Eqs. (S1)–(S5), (S8) (SM pp. 1–2); §I.A, Eqs. (S9)–(S15), Fig. S1(a) (SM pp. 2–3); §I.B,
  Eqs. (S16)–(S24), Fig. S1(b) (SM pp. 3–4).
* R. Raussendorf, D. E. Browne, H. J. Briegel, arXiv:quant-ph/0301052v2 (library source `RBB03`):
  Theorem 1 (item GADGETTHM) and Procedure 2 (item CLUSTERGATES), which the SM cites as [3].

Formulas checked against rendered PDF pages on 2026-11-16 (LQRSS22 PDF pp. 2, 8–11, Fig. S1 at
300 dpi).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Sites.** The site `(c, r)` of Fig. S1 (column `c`, along which information flows, and row `r`,
  as the source's subscripts `s_{(c,r)}` print them) is the vector `![c, r]` of item CLUSTER's lattice
  `ℤ²` (`sq c r`). Only differences of sites matter for the lattice, so the printed coordinates are
  kept.
* **The clusters** are item CLUSTER's: the 12 sites of Fig. S1(a) (`sites₂`) and the 29 sites of
  Fig. S1(b) (`sites₃`), with the lattice graph induced on them (MBS-8 (c)); `|G_SLCS⟩` of Eq. (S1)
  is `clusterState`. `q2 c r`, `q3 c r` name the qubit at a printed site.
* **Gate clusters** are item GADGETTHM's, in the order of the logical qubits that (S14) and (S23)
  use (`Z_1 ≡ Z_{(5,1)}`, …): inputs `(1,1), (1,3)` and outputs `(5,1), (5,3)` for Fig. S1(a);
  inputs `(1,1), (1,3), (1,5)` and outputs `(7,1), (7,3), (7,5)` for Fig. S1(b).
* **Measurements.** The first-round body qubits are measured along `x̂` (`σ_x`): the seven printed
  sites of Fig. S1(a) (`round1₂`) and, in Fig. S1(b), every body qubit but `(3,3)` (`round1₃`). The
  central qubit `(2,2)`, resp. `(3,3)`, is measured in the basis `𝓑(φ̄)` of the source (above (S3)):
  `|φ̄, s⟩ = [|0⟩ + (−1)^s e^{iφ̄}|1⟩]/√2`, the eigenvalue `(−1)^s` of `cos φ̄ σ_x + sin φ̄ σ_y`, which is
  item CLUSTERGATES' direction `xyDir φ̄` with item GADGETTHM's projector `(1 + (−1)^s r⃗·σ⃗)/2`
  (`dir₂ φ̄`, `dir₃ φ̄`). The inputs are measured along `x̂` by GADGETTHM's `gadgetOut`; the outputs
  are not measured (their direction is not used).
* **Projected states.** `|G_proj⟩` (the first-round projected SLCS) is the cluster state with the
  first-round projectors applied (`gproj₂ s`, `gproj₃ s`); `|G'_proj⟩` (the second-round projected
  SLCS) has the projectors of all body qubits, the inputs not yet measured (`gproj₂' φ̄ s`,
  `gproj₃' φ̄ s`), which is RBB03 Theorem 1's `P^{(C_M)}_{{s}}|φ⟩_C` (MBS-11: the derivation projects
  the body only; the general text above (S3) also puts the inputs in the projector).
* **Outcomes** are one bit per qubit, `s : C → Fin 2`; a run's bits on the body are its body
  outcomes and the bits on the inputs are the input outcomes. Unnormalized post-measurement vectors,
  as in RBB03 and item GADGETTHM.
* **Operators.** `X_a`, `Z_a` are item VREG's `onSite a σ_x`, `onSite a σ_z` (`xAt`, `zAt`);
  `R_z^{(a)}(φ)` is `onSite a (rzMat φ)` with item EXACTUNIV's `rzMat φ = e^{−iφσ_z/2}` (Eq. (S6) for one
  qubit; item JORDANWIGNER's `OneQubitRotations`); `R_zz(θ)` and `R_zzz(θ)` are item JORDANWIGNER's
  `pauliRot` of the strings `zz` and `zzz` on two and three wires (Eq. (S6)), wire `i` the source's
  qubit `i + 1` (`rzz`, `rzzz`), placed on the outputs by item VREG's `place`.
* **Swaps.** `U_swap^{(1,2)}` is item CIRCUIT's `swapMat`. `U_swap^{(1,2,3)}` exchanges qubits `1` and
  `3` and leaves `2` ("2: idle"), with the same entry convention (`swap13`).
* **Signs.** `P_φ̄` is a real sign `(−1)^k` (`pSign₂`, `pSign₃`); an eigenvalue `(−1)^k` is `sgn k`.
* **Byproducts** (S14), (S23) are `n`-qubit operators in item GADGETTHM's form
  `⊗_i σ_z^{e_i} σ_x^{f_i}` (`byprod₂`, `byprod₃`); after "switching `U_g` and `U_Σ`" the byproduct is
  `U_swap U_Σ U_swap`, the same exponents on the exchanged qubits (`byprodOut₂`, `byprodOut₃`).
* **Adaptive angles** (S15), (S24) are functions of the outcome bits (`angle₂`, `angle₃`); they read
  only first-round outcomes, so on a branch the central basis is chosen before the central
  measurement, and the branch's output is `gadgetOut` with the pattern `dir₂ (angle₂ θ s)` (the
  projectors act on different qubits and commute; the reading of item CLUSTERGATES).
-/

namespace QCertBench.ZZPATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.EXACTUNIV QCertBench.JORDANWIGNER

noncomputable section

/-! ## Common notation -/

/-- **The site `(c, r)` of LQRSS22 Fig. S1**: column `c`, row `r`, a vector of item CLUSTER's lattice
`ℤ²`. -/
def sq (c r : ℤ) : Site 2 :=
  ![c, r]

/-- `X_a`: `σ_x` on the qubit `a`, the identity elsewhere (item VREG's `onSite`). -/
abbrev xAt {V : Type*} [Fintype V] [DecidableEq V] (a : V) : VOp V :=
  onSite a pauliXMat

/-- `Z_a`: `σ_z` on the qubit `a`, the identity elsewhere. -/
abbrev zAt {V : Type*} [Fintype V] [DecidableEq V] (a : V) : VOp V :=
  onSite a pauliZMat

/-- `R_z^{(a)}(φ) = e^{−iφσ_z/2}` on the qubit `a` (item EXACTUNIV's `rzMat`). -/
abbrev rzAt {V : Type*} [Fintype V] [DecidableEq V] (a : V) (φ : ℝ) : VOp V :=
  onSite a (rzMat φ)

/-- The sign `(−1)^k` of an outcome bit, or of a sum of outcome bits modulo `2`. -/
def sgn (k : Fin 2) : ℂ :=
  (-1) ^ (k : ℕ)

/-- **`R_zz^{(1,2)}(θ) = exp(−i(θ/2) σ_z^{(1)} σ_z^{(2)})`** (Eq. (S6), `N = 2`): item JORDANWIGNER's
`pauliRot` of the string `zz` on two wires. -/
def rzz (θ : ℝ) : Op 2 :=
  pauliRot (str2 0 1 3 3) θ

/-- **`R_zzz^{(1,2,3)}(θ) = exp(−i(θ/2) σ_z^{(1)} σ_z^{(2)} σ_z^{(3)})`** (Eq. (S6), `N = 3`). -/
def rzzz (θ : ℝ) : Op 3 :=
  pauliRot (str3 0 1 2 3 3 3) θ

/-- **`U_swap^{(1,2,3)}`** (SM p. 4): exchanges qubits `1` and `3`, qubit `2` idle. Entry `(x, y)` is
`1` exactly when `x` is `y` with its first and last bits exchanged (item CIRCUIT's `swapMat`
convention). -/
def swap13 : Op 3 :=
  Matrix.of fun x y => if x = ![y 2, y 1, y 0] then 1 else 0

/-! ## The two-site pattern (SM §I.A, Fig. S1(a)) -/

/-- **The 12 sites of Fig. S1(a)**: columns `1–5` of rows `1` and `3`, and `(2,2)`, `(3,2)`. -/
def sites₂ : Finset (Site 2) :=
  {sq 1 1, sq 2 1, sq 3 1, sq 4 1, sq 5 1, sq 2 2, sq 3 2, sq 1 3, sq 2 3, sq 3 3, sq 4 3, sq 5 3}

/-- The qubit at the printed site `(c, r)` of Fig. S1(a). -/
def q2 (c r : ℤ) (h : sq c r ∈ sites₂ := by decide) : sites₂ :=
  ⟨sq c r, h⟩

/-- **The gate cluster of Fig. S1(a)**: inputs `(1,1), (1,3)` (logical qubits `1, 2`), outputs
`(5,1), (5,3)` (`Z_1 ≡ Z_{(5,1)}`, `Z_2 ≡ Z_{(5,3)}` in (S14)). -/
def g₂ : GateCluster sites₂ 2 where
  inp := ⟨![q2 1 1, q2 1 3], by decide⟩
  out := ⟨![q2 5 1, q2 5 3], by decide⟩
  disj := by decide

/-- The central qubit `(2,2)` (the star of Fig. S1(a)). -/
def center₂ : sites₂ :=
  q2 2 2

/-- **The first round of Fig. S1(a)** (SM p. 2): `σ_x` on `(2,1), (3,1), (4,1), (3,2), (2,3), (3,3),
(4,3)`. -/
def round1₂ : Finset sites₂ :=
  {q2 2 1, q2 3 1, q2 4 1, q2 3 2, q2 2 3, q2 3 3, q2 4 3}

/-- **The measurement directions of Fig. S1(a)** with the central angle `φ̄_{1,2}`: `𝓑(φ̄)` on
`(2,2)`, `σ_x` on the other qubits (the outputs' direction is not used). -/
def dir₂ (φ : ℝ) (a : sites₂) : EuclideanSpace ℝ (Fin 3) :=
  if a = center₂ then xyDir φ else xDir

/-- **`|G_proj⟩`** (SM p. 2): the cluster state of Fig. S1(a) projected on the seven first-round
`σ_x` outcomes. -/
def gproj₂ (s : sites₂ → Fin 2) : VState sites₂ :=
  vact (measProj round1₂ (fun _ => xDir) s) (clusterState sites₂)

/-- **`|G'_proj⟩`** (SM p. 3): projected on all eight body outcomes, `(2,2)` in `𝓑(φ̄_{1,2})`, the inputs
not measured: RBB03 Theorem 1's `P^{(C_M)}_{{s}}|φ⟩_C`. -/
def gproj₂' (φ : ℝ) (s : sites₂ → Fin 2) : VState sites₂ :=
  vact (measProj g₂.CM (dir₂ φ) s) (clusterState sites₂)

/-- **`P_φ̄ = (−1)^{s(3,2)+s(4,1)+s(4,3)}`** (SM p. 3), a real sign. -/
def pSign₂ (s : sites₂ → Fin 2) : ℝ :=
  (-1) ^ ((s (q2 3 2) + s (q2 4 1) + s (q2 4 3) : Fin 2) : ℕ)

/-- **`U_g = R_zz^{(1,2)}(−P_φ̄ φ̄_{1,2}) U_swap^{(1,2)}`** (SM p. 3). -/
def gate₂ (φ : ℝ) (s : sites₂ → Fin 2) : Op 2 :=
  rzz (-(pSign₂ s * φ)) * swapMat

/-- **The byproduct (S14)**: `U_Σ = Z_1^{s(1,1)+s(2,2)+s(3,3)} X_1^{s(2,1)+s(3,2)+s(4,3)}
Z_2^{s(1,3)+s(2,2)+s(3,1)} X_2^{s(2,3)+s(3,2)+s(4,1)}`, exponents modulo `2`. -/
def byprod₂ (s : sites₂ → Fin 2) : Op 2 :=
  siteProd fun i : Fin 2 =>
    pauliZMat ^ ((![s (q2 1 1) + s (q2 2 2) + s (q2 3 3),
        s (q2 1 3) + s (q2 2 2) + s (q2 3 1)] i : Fin 2) : ℕ) *
      pauliXMat ^ ((![s (q2 2 1) + s (q2 3 2) + s (q2 4 3),
        s (q2 2 3) + s (q2 3 2) + s (q2 4 1)] i : Fin 2) : ℕ)

/-- **The byproduct after switching `U_g` and `U_Σ`**: `U_swap U_Σ U_swap`, the exponents of (S14) on
the exchanged qubits. -/
def byprodOut₂ (s : sites₂ → Fin 2) : Op 2 :=
  siteProd fun i : Fin 2 =>
    pauliZMat ^ ((![s (q2 1 3) + s (q2 2 2) + s (q2 3 1),
        s (q2 1 1) + s (q2 2 2) + s (q2 3 3)] i : Fin 2) : ℕ) *
      pauliXMat ^ ((![s (q2 2 3) + s (q2 3 2) + s (q2 4 1),
        s (q2 2 1) + s (q2 3 2) + s (q2 4 3)] i : Fin 2) : ℕ)

/-- **The adaptive angle (S15)**: `φ̄_{1,2} = −(−1)^{s(2,1)+s(2,3)+s(3,2)} θ`. -/
def angle₂ (θ : ℝ) (s : sites₂ → Fin 2) : ℝ :=
  -((-1) ^ ((s (q2 2 1) + s (q2 2 3) + s (q2 3 2) : Fin 2) : ℕ) * θ)

/-! ## The three-site pattern (SM §I.B, Fig. S1(b)) -/

/-- **The 29 sites of Fig. S1(b)**: columns `1–7` of rows `1, 3, 5`, and columns `2–5` of rows
`2, 4`. -/
def sites₃ : Finset (Site 2) :=
  {sq 1 1, sq 2 1, sq 3 1, sq 4 1, sq 5 1, sq 6 1, sq 7 1,
    sq 2 2, sq 3 2, sq 4 2, sq 5 2,
    sq 1 3, sq 2 3, sq 3 3, sq 4 3, sq 5 3, sq 6 3, sq 7 3,
    sq 2 4, sq 3 4, sq 4 4, sq 5 4,
    sq 1 5, sq 2 5, sq 3 5, sq 4 5, sq 5 5, sq 6 5, sq 7 5}

/-- The qubit at the printed site `(c, r)` of Fig. S1(b). -/
def q3 (c r : ℤ) (h : sq c r ∈ sites₃ := by decide) : sites₃ :=
  ⟨sq c r, h⟩

/-- **The gate cluster of Fig. S1(b)**: inputs `(1,1), (1,3), (1,5)` (logical qubits `1, 2, 3`),
outputs `(7,1), (7,3), (7,5)` (`Z_1 ≡ Z_{(7,1)}`, `Z_2 ≡ Z_{(7,3)}`, `Z_3 ≡ Z_{(7,5)}` in (S23)). -/
def g₃ : GateCluster sites₃ 3 where
  inp := ⟨![q3 1 1, q3 1 3, q3 1 5], by decide⟩
  out := ⟨![q3 7 1, q3 7 3, q3 7 5], by decide⟩
  disj := by decide

/-- The central qubit `(3,3)` (the star of Fig. S1(b)). -/
def center₃ : sites₃ :=
  q3 3 3

/-- **The first round of Fig. S1(b)** (SM p. 3): "all sites but (3,3) in the body section". -/
def round1₃ : Finset sites₃ :=
  g₃.CM.erase center₃

/-- **The measurement directions of Fig. S1(b)** with the central angle `φ̄_{1,2,3}`: `𝓑(φ̄)` on
`(3,3)`, `σ_x` on the other qubits. -/
def dir₃ (φ : ℝ) (a : sites₃) : EuclideanSpace ℝ (Fin 3) :=
  if a = center₃ then xyDir φ else xDir

/-- **`|G_proj⟩`** (SM p. 3): the cluster state of Fig. S1(b) projected on the 22 first-round `σ_x`
outcomes. -/
def gproj₃ (s : sites₃ → Fin 2) : VState sites₃ :=
  vact (measProj round1₃ (fun _ => xDir) s) (clusterState sites₃)

/-- **`|G'_proj⟩`** (SM p. 3): projected on all 23 body outcomes, `(3,3)` in `𝓑(φ̄_{1,2,3})`, the inputs
not measured. -/
def gproj₃' (φ : ℝ) (s : sites₃ → Fin 2) : VState sites₃ :=
  vact (measProj g₃.CM (dir₃ φ) s) (clusterState sites₃)

/-- **`P_φ̄ = (−1)^{s(4,3)+s(5,2)+s(5,4)+s(6,1)+s(6,3)+s(6,5)}`** (SM p. 3), a real sign. -/
def pSign₃ (s : sites₃ → Fin 2) : ℝ :=
  (-1) ^ ((s (q3 4 3) + s (q3 5 2) + s (q3 5 4) + s (q3 6 1) + s (q3 6 3) + s (q3 6 5) : Fin 2) : ℕ)

/-- **`U_g = R_zzz^{(1,2,3)}(−P_φ̄ φ̄_{1,2,3}) U_swap^{(1,2,3)}`** (SM p. 4). -/
def gate₃ (φ : ℝ) (s : sites₃ → Fin 2) : Op 3 :=
  rzzz (-(pSign₃ s * φ)) * swap13

/-- The exponent of `Z_1` in (S23): `s(1,1)+s(2,2)+s(3,3)+s(4,4)+s(5,5)`. -/
def e31 (s : sites₃ → Fin 2) : Fin 2 :=
  s (q3 1 1) + s (q3 2 2) + s (q3 3 3) + s (q3 4 4) + s (q3 5 5)

/-- The exponent of `X_1` in (S23): `s(2,1)+s(3,2)+s(4,3)+s(5,4)+s(6,5)`. -/
def f31 (s : sites₃ → Fin 2) : Fin 2 :=
  s (q3 2 1) + s (q3 3 2) + s (q3 4 3) + s (q3 5 4) + s (q3 6 5)

/-- The exponent of `Z_2` in (S23): `s(1,3)+s(2,2)+s(2,4)+s(3,1)+s(3,3)+s(3,5)+s(4,2)+s(4,4)+s(5,3)`. -/
def e32 (s : sites₃ → Fin 2) : Fin 2 :=
  s (q3 1 3) + s (q3 2 2) + s (q3 2 4) + s (q3 3 1) + s (q3 3 3) + s (q3 3 5) + s (q3 4 2) +
    s (q3 4 4) + s (q3 5 3)

/-- The exponent of `X_2` in (S23): `s(2,3)+s(3,2)+s(3,4)+s(4,1)+s(4,3)+s(4,5)+s(5,2)+s(5,4)+s(6,3)`. -/
def f32 (s : sites₃ → Fin 2) : Fin 2 :=
  s (q3 2 3) + s (q3 3 2) + s (q3 3 4) + s (q3 4 1) + s (q3 4 3) + s (q3 4 5) + s (q3 5 2) +
    s (q3 5 4) + s (q3 6 3)

/-- The exponent of `Z_3` in (S23): `s(1,5)+s(2,4)+s(3,3)+s(4,2)+s(5,1)`. -/
def e33 (s : sites₃ → Fin 2) : Fin 2 :=
  s (q3 1 5) + s (q3 2 4) + s (q3 3 3) + s (q3 4 2) + s (q3 5 1)

/-- The exponent of `X_3` in (S23): `s(2,5)+s(3,4)+s(4,3)+s(5,2)+s(6,1)`. -/
def f33 (s : sites₃ → Fin 2) : Fin 2 :=
  s (q3 2 5) + s (q3 3 4) + s (q3 4 3) + s (q3 5 2) + s (q3 6 1)

/-- **The byproduct (S23)**: `U_Σ = Z_1^{e_1} X_1^{f_1} Z_2^{e_2} X_2^{f_2} Z_3^{e_3} X_3^{f_3}` with the
printed exponents (`e31`, …, `f33`), modulo `2`. -/
def byprod₃ (s : sites₃ → Fin 2) : Op 3 :=
  siteProd fun i : Fin 3 =>
    pauliZMat ^ ((![e31 s, e32 s, e33 s] i : Fin 2) : ℕ) *
      pauliXMat ^ ((![f31 s, f32 s, f33 s] i : Fin 2) : ℕ)

/-- **The byproduct after switching `U_g` and `U_Σ`**: `U_swap U_Σ U_swap`, the exponents of (S23)
with qubits `1` and `3` exchanged. -/
def byprodOut₃ (s : sites₃ → Fin 2) : Op 3 :=
  siteProd fun i : Fin 3 =>
    pauliZMat ^ ((![e33 s, e32 s, e31 s] i : Fin 2) : ℕ) *
      pauliXMat ^ ((![f33 s, f32 s, f31 s] i : Fin 2) : ℕ)

/-- **The adaptive angle (S24)**:
`φ̄_{1,2,3} = −(−1)^{s(2,1)+s(2,3)+s(2,5)+s(4,1)+s(4,5)+s(5,2)+s(5,4)} θ`. -/
def angle₃ (θ : ℝ) (s : sites₃ → Fin 2) : ℝ :=
  -((-1) ^ ((s (q3 2 1) + s (q3 2 3) + s (q3 2 5) + s (q3 4 1) + s (q3 4 5) + s (q3 5 2) +
    s (q3 5 4) : Fin 2) : ℕ) * θ)

end

end QCertBench.ZZPATTERN
