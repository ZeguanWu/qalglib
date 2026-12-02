import QCertBench.GADGETTHM.Model

/-!
# CLUSTERGATES: the cluster-state gadgets for CNOT, rotations, Hadamard and `U_z[π/2]` (definitions)

Item `CLUSTERGATES` (`items/CLUSTERGATES/ITEM.md`), library block `clustergates` (family MBUNIV).
This file only defines; `QCertBench.CLUSTERGATES.Statement` states the item's claims. Every
definition below is part of the frozen statement.

## Source

R. Raussendorf, D. E. Browne, H. J. Briegel, *Measurement-based quantum computation with cluster
states*, arXiv:quant-ph/0301052v2 (library source `RBB03`):
* §II B, pp. 5–6: Fig. 2 (a) (the 15-qubit CNOT cluster and its labels), (d), (e) (the 5-qubit
  chains for `H` and the `π/2`-phase gate); Procedure 1 (CNOT: inputs 1 (control) and 9 (target),
  outputs 7 and 15, "Qubits 1, 9, 10, 11, 13, 14 are measured in the `σ_x`-eigenbasis and qubits 2-6,
  8, 12 in the `σ_y`-eigenbasis"); Eqs. (23)–(24) (`U'_CNOT = U_{Σ,CNOT} CNOT(c,t)` and its byproduct);
  Eqs. (25)–(26) (`U_Rot[ξ, η, ζ] = U_x[ζ] U_z[η] U_x[ξ]`, `U_x[α] = exp(−iα σ_x/2)`,
  `U_z[α] = exp(−iα σ_z/2)`); Eq. (27) (the bases `𝓑_j(φ_j)`, `s_j = 0` for the first state);
  Procedure 2 with Eqs. (28)–(30) (the general rotation on the chain, its adaptive bases and its
  byproduct); Procedure 3 (`H`: `σ_x^{(1)}, σ_y^{(2)}, σ_y^{(3)}, σ_y^{(4)}`; `π/2`-phase gate:
  `σ_x^{(1)}, σ_x^{(2)}, σ_y^{(3)}, σ_x^{(4)}`); Eq. (31) (their byproducts).
* §II G 3–7, pp. 17–20: the proofs (Eqs. (116)–(136)); those of CNOT, `H` and `U_z[π/2]` through
  Theorem 1 (block `gadgetthm`).

Formulas checked against rendered PDF pages on 2026-11-12 (RBB03 pp. 5–6, 16–20).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Clusters** are item CLUSTER's: finite sets of lattice sites, with the cluster state of item
  CLUSTER. The chain of Fig. 2 (d), (e) is the sites `1, …, 5` of `ℤ`; the CNOT cluster of Fig. 2 (a)
  is in `ℤ²`, with qubits `1–7` at `(1, 2), …, (7, 2)`, qubit `8` at `(4, 1)` and qubits `9–15` at
  `(1, 0), …, (7, 0)`, so that its lattice edges are the two rows and `4 – 8 – 12`. The printed labels
  are kept (`chainQ k`, `cnotQ k`).
* **Gate clusters** are item GADGETTHM's: for CNOT the inputs `1, 9` and outputs `7, 15`, logical
  qubit `0` the control and `1` the target; for the chains input `1`, output `5`.
* **Measurements.** The input qubits are measured along `x̂` by item GADGETTHM's `gadgetOut`; the body
  qubits along `x̂` (`σ_x`) or `ŷ = (0, 1, 0)` (`σ_y`) as Procedures 1 and 3 list them (`rCNOT`, `rH`,
  `rS`), and for the rotation in the bases `𝓑(φ)` of Eq. (27), the direction `(cos φ, sin φ, 0)`
  (`xyDir`), with the angles of Eq. (28) (`rRot`). An outcome `s` means the eigenvalue `(−1)^s`, the
  first state of `𝓑(φ)` (item GADGETTHM's `blochProj`; issue MBU-2's convention, for which Eq. (31)'s
  `+1` is right).
* **Adaptivity.** The rotation's bases depend on earlier outcomes. On a branch, a run of Procedure 2
  applies the projectors of the bases chosen on that branch; they act on different qubits and
  commute, so the branch's output is `gadgetOut` with the pattern `rRot ξ η ζ s` and the outcomes `s`.
* **Gates.** `CNOT` is item CIRCUIT's `Gate.CNOT` (control on the first wire); `H` is item CIRCUIT's
  `hadamardMat`; `U_z[α] = diag(e^{−iα/2}, e^{iα/2})` and `U_x[α] = [[cos(α/2), −i sin(α/2)],
  [−i sin(α/2), cos(α/2)]]` are the closed forms of `exp(−iα σ_z/2)` and `exp(−iα σ_x/2)` (Eq. (26),
  `uzMat`, `uxMat`); `U_Rot[ξ, η, ζ] = U_x[ζ] U_z[η] U_x[ξ]` (Eq. (25), `uRot`).
* **Byproducts** as printed: `U_{Σ,CNOT} = σ_x^{(c)γ_x^{(c)}} σ_x^{(t)γ_x^{(t)}} σ_z^{(c)γ_z^{(c)}}
  σ_z^{(t)γ_z^{(t)}}` with the exponents of Eq. (24); `U_{Σ,Rot} = σ_x^{s_2+s_4} σ_z^{s_1+s_3}`
  (Eq. (30)); `U_{Σ,H} = σ_x^{s_1+s_3+s_4} σ_z^{s_2+s_3}` and `U_{Σ,U_z(π/2)} =
  σ_x^{s_2+s_4} σ_z^{s_1+s_2+s_3+1}` (Eq. (31)); exponents modulo 2.
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM

noncomputable section

/-- The direction `ŷ = (0, 1, 0)`: measuring `ŷ·σ⃗ = σ_y`. -/
def yDir : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 1 1

/-- **`U_z[α] = exp(−iα σ_z/2)`** (RBB03 Eq. (26)): `diag(e^{−iα/2}, e^{iα/2})`. -/
def uzMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-((α : ℂ) / 2) * Complex.I), 0; 0, Complex.exp (((α : ℂ) / 2) * Complex.I)]

/-- **`U_x[α] = exp(−iα σ_x/2)`** (RBB03 Eq. (26)):
`[[cos(α/2), −i sin(α/2)], [−i sin(α/2), cos(α/2)]]`. -/
def uxMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (α / 2) : ℂ), -Complex.I * (Real.sin (α / 2) : ℂ);
    -Complex.I * (Real.sin (α / 2) : ℂ), (Real.cos (α / 2) : ℂ)]

/-- **The general rotation** `U_Rot[ξ, η, ζ] = U_x[ζ] U_z[η] U_x[ξ]` (RBB03 Eq. (25)). -/
def uRot (ξ η ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  uxMat ζ * uzMat η * uxMat ξ

/-- **The direction of the basis `𝓑(φ)`** (RBB03 Eq. (27)): `(cos φ, sin φ, 0)`, "the measurement
angle `φ` is the angle between the measurement direction … and the positive `x`-axis"; its first
basis state `(|0⟩ + e^{iφ}|1⟩)/√2` is the eigenvalue `+1` of `r⃗·σ⃗`, the outcome `0`. -/
def xyDir (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ, 0]

/-! ## The chain of five qubits (RBB03 Fig. 2 (d), (e); Procedure 3) -/

/-- The sites `1, …, 5` of `ℤ`, labelled as in Fig. 2 (d), (e). -/
def chain5 : Finset (Site 1) :=
  {![1], ![2], ![3], ![4], ![5]}

/-- Qubit `k` of the chain (`k = 1, …, 5`, the printed label). -/
def chainQ (k : Fin 5) : chain5 :=
  ⟨![(k : ℤ) + 1], by fin_cases k <;> decide⟩

/-- The gate cluster of the chain: input qubit `1`, output qubit `5`. -/
def gChain : GateCluster chain5 1 :=
  ⟨site (chainQ 0), site (chainQ 4), fun _ _ h => by
    have := congrArg (fun a : chain5 => (a : Site 1) 0) h
    simp [site, chainQ] at this⟩

/-- **The measurements of the `H` gadget** (Procedure 3): qubits `2, 3, 4` along `ŷ`; the other
directions are not used (the input is measured along `x̂`, the output is not measured). -/
def rH (a : chain5) : EuclideanSpace ℝ (Fin 3) :=
  if a = chainQ 1 ∨ a = chainQ 2 ∨ a = chainQ 3 then yDir else xDir

/-- **The measurements of the `U_z[π/2]` gadget** (Procedure 3): qubits `2, 4` along `x̂`, qubit `3`
along `ŷ`. -/
def rS (a : chain5) : EuclideanSpace ℝ (Fin 3) :=
  if a = chainQ 2 then yDir else xDir

/-- **The measurements of the rotation gadget on the branch `s`** (RBB03 Procedure 2, Eq. (28)):
qubit `2` in `𝓑(−ξ(−1)^{s_1})`, qubit `3` in `𝓑(−η(−1)^{s_2})`, qubit `4` in `𝓑(−ζ(−1)^{s_1+s_3})`;
qubit `1` is the input, measured in `𝓑(0)`, the `σ_x`-eigenbasis, by `gadgetOut`. The directions
depend only on the outcomes of qubits measured before. -/
def rRot (ξ η ζ : ℝ) (s : chain5 → Fin 2) (a : chain5) : EuclideanSpace ℝ (Fin 3) :=
  if a = chainQ 1 then xyDir (-ξ * (-1) ^ ((s (chainQ 0) : Fin 2) : ℕ))
  else if a = chainQ 2 then xyDir (-η * (-1) ^ ((s (chainQ 1) : Fin 2) : ℕ))
  else if a = chainQ 3 then xyDir (-ζ * (-1) ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ))
  else xDir

/-- **The byproduct of the rotation gadget** (RBB03 Eq. (30)): `σ_x^{s_2+s_4} σ_z^{s_1+s_3}`. -/
def byprodRot (s : chain5 → Fin 2) : Op 1 :=
  op1 (pauliXMat ^ ((s (chainQ 1) + s (chainQ 3) : Fin 2) : ℕ) *
    pauliZMat ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ))

/-- **The byproduct of the `H` gadget** (RBB03 Eq. (31)): `σ_x^{s_1+s_3+s_4} σ_z^{s_2+s_3}`. -/
def byprodH (s : chain5 → Fin 2) : Op 1 :=
  op1 (pauliXMat ^ ((s (chainQ 0) + s (chainQ 2) + s (chainQ 3) : Fin 2) : ℕ) *
    pauliZMat ^ ((s (chainQ 1) + s (chainQ 2) : Fin 2) : ℕ))

/-- **The byproduct of the `U_z[π/2]` gadget** (RBB03 Eq. (31)): `σ_x^{s_2+s_4} σ_z^{s_1+s_2+s_3+1}`. -/
def byprodS (s : chain5 → Fin 2) : Op 1 :=
  op1 (pauliXMat ^ ((s (chainQ 1) + s (chainQ 3) : Fin 2) : ℕ) *
    pauliZMat ^ ((s (chainQ 0) + s (chainQ 1) + s (chainQ 2) + 1 : Fin 2) : ℕ))

/-! ## The CNOT cluster (RBB03 Fig. 2 (a); Procedure 1) -/

/-- The position of qubit `k + 1` of Fig. 2 (a) in `ℤ²`: qubits `1–7` in the row `y = 2`, qubit `8`
at `(4, 1)`, qubits `9–15` in the row `y = 0`. -/
def cnotPos (k : Fin 15) : Site 2 :=
  if (k : ℕ) < 7 then ![(k : ℤ) + 1, 2]
  else if (k : ℕ) = 7 then ![4, 1]
  else ![(k : ℤ) - 7, 0]

/-- The 15 sites of the CNOT cluster. -/
def cnot15 : Finset (Site 2) :=
  {![1, 2], ![2, 2], ![3, 2], ![4, 2], ![5, 2], ![6, 2], ![7, 2], ![4, 1],
    ![1, 0], ![2, 0], ![3, 0], ![4, 0], ![5, 0], ![6, 0], ![7, 0]}

/-- Qubit `k + 1` of Fig. 2 (a) (`cnotQ 0` is qubit `1`, …, `cnotQ 14` is qubit `15`). -/
def cnotQ (k : Fin 15) : cnot15 :=
  ⟨cnotPos k, by fin_cases k <;> decide⟩

lemma cnotQ_injective : Function.Injective cnotQ := by
  intro i j h
  have h' : cnotPos i = cnotPos j := congrArg Subtype.val h
  revert i j
  decide

/-- **The CNOT gate cluster** (Procedure 1): inputs `1` (control) and `9` (target), outputs `7` and
`15`, in the order of the logical qubits (control first). -/
def gCNOT : GateCluster cnot15 2 :=
  ⟨⟨![cnotQ 0, cnotQ 8], fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (cnotQ_injective h) (by decide)⟩,
    ⟨![cnotQ 6, cnotQ 14], fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (cnotQ_injective h) (by decide)⟩,
    fun i j h => by
      fin_cases i <;> fin_cases j <;> exact absurd (cnotQ_injective h) (by decide)⟩

/-- **The measurements of the CNOT gadget** (Procedure 1): qubits `10, 11, 13, 14` along `x̂` and
`2–6, 8, 12` along `ŷ` (qubits `1, 9` are inputs, measured along `x̂` by `gadgetOut`). -/
def rCNOT (a : cnot15) : EuclideanSpace ℝ (Fin 3) :=
  if a ∈ ({cnotQ 1, cnotQ 2, cnotQ 3, cnotQ 4, cnotQ 5, cnotQ 7, cnotQ 11} : Finset cnot15) then yDir
  else xDir

/-- The outcome of printed qubit `k` (`k = 1, …, 15`). -/
def sq (s : cnot15 → Fin 2) (k : ℕ) : Fin 2 :=
  if h : 1 ≤ k ∧ k ≤ 15 then s (cnotQ ⟨k - 1, by omega⟩) else 0

/-- **The byproduct of the CNOT gadget** (RBB03 Eq. (24)):
`σ_x^{(c)γ_x^{(c)}} σ_x^{(t)γ_x^{(t)}} σ_z^{(c)γ_z^{(c)}} σ_z^{(t)γ_z^{(t)}}` on the control (wire `0`) and
the target (wire `1`), with `γ_x^{(c)} = s_2+s_3+s_5+s_6`, `γ_x^{(t)} = s_2+s_3+s_8+s_10+s_12+s_14`,
`γ_z^{(c)} = s_1+s_3+s_4+s_5+s_8+s_9+s_11+1` and `γ_z^{(t)} = s_9+s_11+s_13`. -/
def byprodCNOT (s : cnot15 → Fin 2) : Op 2 :=
  let gxc : Fin 2 := sq s 2 + sq s 3 + sq s 5 + sq s 6
  let gxt : Fin 2 := sq s 2 + sq s 3 + sq s 8 + sq s 10 + sq s 12 + sq s 14
  let gzc : Fin 2 := sq s 1 + sq s 3 + sq s 4 + sq s 5 + sq s 8 + sq s 9 + sq s 11 + 1
  let gzt : Fin 2 := sq s 9 + sq s 11 + sq s 13
  siteProd fun i : Fin 2 =>
    pauliXMat ^ ((![gxc, gxt] i : Fin 2) : ℕ) * pauliZMat ^ ((![gzc, gzt] i : Fin 2) : ℕ)

end

end QCertBench.CLUSTERGATES
