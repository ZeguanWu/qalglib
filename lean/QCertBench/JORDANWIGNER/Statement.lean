import QCertBench.JORDANWIGNER.Model

/-!
# JORDANWIGNER (with PAULIROT): statement

Combined item `JORDANWIGNER` (`items/JORDANWIGNER/ITEM.md`), library blocks `jordanwigner` and
`paulirot`. The definitions are in `QCertBench.JORDANWIGNER.Model`, whose header records the model.
This file states; it proves nothing. `QCertBench.JORDANWIGNER.Main` proves `statement : Statement`.

Source: LQRSS22 = arXiv:2110.14642v2 (main text pp. 2–4; Supplemental Material pp. 2, 6, 9, which
are PDF pp. 9, 13, 16).

## What is stated

* Block `jordanwigner` (`JordanWigner`):
  - `JWOperators`: the JW operators of p. 2 as Pauli strings, and the convention that the occupied
    state of a site is `|0⟩`;
  - `QubitHamiltonians`: the qubit forms of `H_K` and `H_H` are Hermitian, and the on-site factor of
    `H_H` expands into Pauli strings;
  - `TrotterFactors`: the exponential of each term of the qubit forms over one time step is the
    factor that Eq. (2) or Eq. (6) puts in its place.
* Block `paulirot` (`PauliRotations`):
  - `PauliRotClosedForm`, `PauliRotBasics`: `R_s(θ) = cos(θ/2) I - i sin(θ/2) P_s`, the group law,
    adjoint, unitarity, and the exponential of a real multiple of a string;
  - `ByproductPropagation`: Pauli byproducts pass through a rotation up to the sign of its angle;
  - `OneQubitRotations`: the paper's one-qubit rotations are NC's (EXACTUNIV, CIRCUIT);
  - `EulerReduction`: Eq. (S7);
  - `RxxIdentity`: Eq. (S31) and the Euler decomposition of `R_y(λ)`;
  - `HubbardBasisChange`: Eqs. (S55)–(S56);
  - `EulerMerges`: the two one-qubit merges by Pauli propagation stated after Eqs. (S31) and (S56).

Not stated (`ITEM.md`): the fermion-to-qubit identities and the anticommutation relations (issue
MBS-3, rule 5); the Trotter error (MBS-4); the rewriting of Eqs. (S30) and (S54) into the
MBQC-adaptive forms (S32)–(S36) and (S57)–(S59), which items KITAEVMBQC and HUBBARDMBQC carry out
(MBS-4).
-/

namespace QCertBench.JORDANWIGNER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV

noncomputable section

/-! ## Block `jordanwigner` -/

/-- **The JW operators as Pauli strings** (LQRSS22 p. 2):
`c_j† = ((-1)^j/2) (P_{Z⋯ZX} + i P_{Z⋯ZY})` and `c_j = ((-1)^j/2) (P_{Z⋯ZX} - i P_{Z⋯ZY})`, with `Z` on
the wires before `j` (wires from `0`, so `(-1)^j` is the paper's `(-1)^{j-1}`). The site factor
`[σ_x + iσ_y]/2` is `|0⟩⟨1|`: `c_j†` maps `|1⟩` on wire `j` to `±|0⟩`, so the occupied state of a site
is `|0⟩` (in Nie05 Eq. (31), `σ = |0⟩⟨1|` sits in the annihilation operator instead). -/
def JWOperators : Prop :=
  (∀ (n : ℕ) (j : Fin n),
    jwCreate j = ((-1 : ℂ) ^ (j : ℕ) / 2) •
      (pauliString (fun k => if k < j then 3 else if k = j then 1 else 0) +
        Complex.I • pauliString (fun k => if k < j then 3 else if k = j then 2 else 0)) ∧
    jwAnnihilate j = ((-1 : ℂ) ^ (j : ℕ) / 2) •
      (pauliString (fun k => if k < j then 3 else if k = j then 1 else 0) -
        Complex.I • pauliString (fun k => if k < j then 3 else if k = j then 2 else 0))) ∧
  (1 / 2 : ℂ) • (pauliXMat + Complex.I • pauliYMat) = !![0, 1; 0, 0]

/-- **The qubit Hamiltonians are Hermitian combinations of Pauli strings.** `kitaevQubit` is a real
combination of strings by definition. In `hubbardQubit` the on-site factor `(I + Z_a)(I + Z_b)` (`a`,
`b` the wires of `(j, ↑)` and `(j, ↓)`) is `I + Z_a + Z_b + Z_a Z_b`, with `Z_a Z_b` the string
`σ_z^{(a)} σ_z^{(b)}`. These are the terms whose exponentials `TrotterFactors` matches with
Eqs. (2) and (6). -/
def QubitHamiltonians : Prop :=
  (∀ (N : ℕ) (w μ : ℝ), (kitaevQubit N w μ).IsHermitian) ∧
  ∀ (N : ℕ) (w U : ℝ), (hubbardQubit N w U).IsHermitian ∧
    hubbardQubit N w U =
      ((w : ℂ) / 2) • (∑ j : Fin (2 * N), ∑ k : Fin (2 * N), ∑ l : Fin (2 * N),
          if (k : ℕ) = (j : ℕ) + 1 ∧ (l : ℕ) = (j : ℕ) + 2 then
            pauliString (str3 j k l 1 3 1) + pauliString (str3 j k l 2 3 2)
          else 0) +
        ((U : ℂ) / 4) • ∑ j : Fin N,
          (1 + pauliString (str1 (spinWire j 0) 3) + pauliString (str1 (spinWire j 1) 3) +
            pauliString (str2 (spinWire j 0) (spinWire j 1) 3 3))

/-- **The factors of the first-order Trotter steps Eqs. (2) and (6)** (LQRSS22 pp. 3–4; SM
Eqs. (S30), (S54)). With `M ≥ 1` steps of length `τ = t/M`, `φ_M = wt/M` (Eq. (3)), `g_μ = μ/(2w)`
and `g_U = U/(2w)` (`w ≠ 0`), the exponential `e^{-iτh}` of each term `h` of the qubit Hamiltonians is
the factor that Eq. (2) or Eq. (6) puts in its place, on any wires:
* `h = -w X_j X_k` gives `R_xx^{(j,k)}(-2φ_M)` and `h = -(μ/2) Z_j` gives `R_z^{(j)}(-2g_μ φ_M)`
  (Eq. (2));
* `h = (w/2) σ_a^{(j)} σ_z^{(k)} σ_a^{(l)}` gives `R_{aza}^{(j,k,l)}(φ_M)` (Eq. (6) has `a = x, y`),
  `h = (U/4) Z_j Z_k` gives `R_zz^{(j,k)}(g_U φ_M)` and `h = (U/4) Z_j` gives `R_z^{(j)}(g_U φ_M)`;
* `h = (U/4) I` gives the global phase `e^{-iτU/4}`, which Eq. (6) leaves out. -/
def TrotterFactors : Prop :=
  ∀ (n : ℕ) (w μ U t : ℝ) (M : ℕ), w ≠ 0 → 1 ≤ M →
    let τ : ℝ := t / M
    let φ : ℝ := w * t / M
    let gμ : ℝ := μ / (2 * w)
    let gU : ℝ := U / (2 * w)
    (∀ j k : Fin n,
      NormedSpace.exp ((-(Complex.I * τ)) • ((-(w : ℂ)) • pauliString (str2 j k 1 1))) =
        pauliRot (str2 j k 1 1) (-2 * φ)) ∧
    (∀ j : Fin n,
      NormedSpace.exp ((-(Complex.I * τ)) • ((-((μ : ℂ) / 2)) • pauliString (str1 j 3))) =
        pauliRot (str1 j 3) (-2 * gμ * φ)) ∧
    (∀ (j k l : Fin n) (a : Fin 4),
      NormedSpace.exp ((-(Complex.I * τ)) • (((w : ℂ) / 2) • pauliString (str3 j k l a 3 a))) =
        pauliRot (str3 j k l a 3 a) φ) ∧
    (∀ j k : Fin n,
      NormedSpace.exp ((-(Complex.I * τ)) • (((U : ℂ) / 4) • pauliString (str2 j k 3 3))) =
        pauliRot (str2 j k 3 3) (gU * φ)) ∧
    (∀ j : Fin n,
      NormedSpace.exp ((-(Complex.I * τ)) • (((U : ℂ) / 4) • pauliString (str1 j 3))) =
        pauliRot (str1 j 3) (gU * φ)) ∧
    NormedSpace.exp ((-(Complex.I * τ)) • (((U : ℂ) / 4) • (1 : Op n))) =
      Complex.exp (-(Complex.I * τ * U / 4)) • (1 : Op n)

/-! ## Block `paulirot` -/

/-- **The closed form** (the library's design note): `R_s(θ) = cos(θ/2) I - i sin(θ/2) P_s`. -/
def PauliRotClosedForm : Prop :=
  ∀ (n : ℕ) (s : PauliIndex n) (θ : ℝ),
    pauliRot s θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Op n) - (Complex.I * Real.sin (θ / 2)) • pauliString s

/-- **Rotations about one string form a one-parameter unitary group**, and the exponential of a real
multiple of a string is a rotation: `R_s(0) = I`, `R_s(θ) R_s(θ') = R_s(θ + θ')`,
`R_s(θ)† = R_s(-θ)`, `R_s(θ)` is unitary, and `exp(-iτ c P_s) = R_s(2cτ)`. For the identity string,
`R_I(θ) = e^{-iθ/2} I`. -/
def PauliRotBasics : Prop :=
  (∀ (n : ℕ) (s : PauliIndex n),
    pauliRot s 0 = 1 ∧
    (∀ θ θ' : ℝ, pauliRot s θ * pauliRot s θ' = pauliRot s (θ + θ')) ∧
    (∀ θ : ℝ, (pauliRot s θ)ᴴ = pauliRot s (-θ)) ∧
    (∀ θ : ℝ, pauliRot s θ ∈ unitaryGroup (Qubits n) ℂ) ∧
    (∀ c τ : ℝ, NormedSpace.exp ((-(Complex.I * τ)) • ((c : ℂ) • pauliString s)) =
      pauliRot s (2 * c * τ))) ∧
  ∀ (n : ℕ) (θ : ℝ),
    pauliRot (fun _ : Fin n => (0 : Fin 4)) θ =
      Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) • (1 : Op n)

/-- **Pauli byproducts pass through rotations** (the block: "the commutation of Pauli rotations with
Pauli byproducts up to the sign of the angle", used throughout SM §III):
`P_t R_s(θ) = R_s((-1)^m θ) P_t`, where `m` is the number of wires on which the letters of `s` and `t`
anticommute (PAULI's `anticommCount`). -/
def ByproductPropagation : Prop :=
  ∀ (n : ℕ) (s t : PauliIndex n) (θ : ℝ),
    pauliString t * pauliRot s θ = pauliRot s ((-1 : ℝ) ^ anticommCount s t * θ) * pauliString t

/-- **The one-qubit rotations are Nielsen–Chuang's** (Eq. (S6) for one qubit,
`R_a(θ) = e^{-iθσ_a/2}`): on wire `j`, `R_x`, `R_y`, `R_z` are EXACTUNIV's `rxMat` (NC Eq. (4.4)),
CIRCUIT's `ryMat` (NC Eq. (4.5)) and EXACTUNIV's `rzMat` (NC Eq. (4.6)). -/
def OneQubitRotations : Prop :=
  ∀ (n : ℕ) (j : Fin n) (θ : ℝ),
    pauliRot (str1 j 1) θ = onWire j (rxMat θ) ∧
    pauliRot (str1 j 2) θ = onWire j (ryMat θ) ∧
    pauliRot (str1 j 3) θ = onWire j (rzMat θ)

/-- **LQRSS22 Eq. (S7)** ("it turns out"): each letter `a` has Euler angles `(α_a, β_a, γ_a)`, the
same for every `θ`, register and wire, such that with `U_rot^{(j)} = R_x(γ) R_z(β) R_x(α)` taken at
the letter of wire `j`, `R_s(θ) = (∏_j U_rot^{(j)†}) R_{z⋯z}(θ) (∏_k U_rot^{(k)})`, where `z⋯z` has `Z`
wherever `s` is not `I`. The paper's case has no `I` (`a_j ∈ {x, y, z}`); on a larger register the
wires with `I` keep `I`, since their `U_rot^† U_rot` cancels. The products over the wires are tensor
products, PAULI's `prodOp`. -/
def EulerReduction : Prop :=
  ∃ α β γ : Fin 4 → ℝ, ∀ (n : ℕ) (s : PauliIndex n) (θ : ℝ),
    pauliRot s θ =
      (prodOp fun j => eulerMat (α (s j)) (β (s j)) (γ (s j)))ᴴ *
        pauliRot (fun j => if s j = 0 then 0 else 3) θ *
          prodOp fun j => eulerMat (α (s j)) (β (s j)) (γ (s j))

/-- **LQRSS22 Eq. (S31)** with the Euler decomposition below it (SM p. 6). With
`-λ = -α = β = γ = π/2`: `R_y(λ) = R_x(γ) R_z(β) R_x(α)`, and for distinct wires `j, k` and every
`θ`, `R_xx^{(j,k)}(θ) = R_y^{(j)}(-λ) R_y^{(k)}(-λ) R_zz^{(j,k)}(θ) R_y^{(j)}(λ) R_y^{(k)}(λ)`. -/
def RxxIdentity : Prop :=
  let lam : ℝ := -(Real.pi / 2)
  let α : ℝ := -(Real.pi / 2)
  let β : ℝ := Real.pi / 2
  let γ : ℝ := Real.pi / 2
  ryMat lam = eulerMat α β γ ∧
  ∀ (n : ℕ) (j k : Fin n), j ≠ k → ∀ θ : ℝ,
    pauliRot (str2 j k 1 1) θ =
      onWire j (ryMat (-lam)) * onWire k (ryMat (-lam)) * pauliRot (str2 j k 3 3) θ *
        onWire j (ryMat lam) * onWire k (ryMat lam)

/-- **LQRSS22 Eqs. (S55)–(S56)** (SM p. 9). With `λ = -π/2`, for distinct wires `j, k, l` and every
`θ`: `R_xzx^{(j,k,l)}(θ) = R_y^{(j)}(-λ) R_y^{(l)}(-λ) R_zzz^{(j,k,l)}(θ) R_y^{(j)}(λ) R_y^{(l)}(λ)` and
`R_yzy^{(j,k,l)}(θ) = R_x^{(j)}(λ) R_x^{(l)}(λ) R_zzz^{(j,k,l)}(θ) R_x^{(j)}(-λ) R_x^{(l)}(-λ)`. -/
def HubbardBasisChange : Prop :=
  let lam : ℝ := -(Real.pi / 2)
  ∀ (n : ℕ) (j k l : Fin n), j ≠ k → j ≠ l → k ≠ l → ∀ θ : ℝ,
    pauliRot (str3 j k l 1 3 1) θ =
        onWire j (ryMat (-lam)) * onWire l (ryMat (-lam)) * pauliRot (str3 j k l 3 3 3) θ *
          onWire j (ryMat lam) * onWire l (ryMat lam) ∧
      pauliRot (str3 j k l 2 3 2) θ =
        onWire j (rxMat lam) * onWire l (rxMat lam) * pauliRot (str3 j k l 3 3 3) θ *
          onWire j (rxMat (-lam)) * onWire l (rxMat (-lam))

/-- **The one-qubit merges by Pauli propagation** (SM p. 6, after Eq. (S31); SM p. 9, after
Eq. (S56)). With `-α = β = γ = π/2` and any angle `φ` (the paper's `φ = 2g_μ φ_M` and
`φ = g_U φ_M`): `R_x(γ) R_z(β) R_x(α) R_z(-φ) = R_x(φ + γ) R_z(β) R_x(α)` and
`R_z(φ) R_x(-α) R_z(-β) R_x(-γ) = R_x(-α) R_z(-β) R_x(-φ - γ)`. -/
def EulerMerges : Prop :=
  let α : ℝ := -(Real.pi / 2)
  let β : ℝ := Real.pi / 2
  let γ : ℝ := Real.pi / 2
  ∀ φ : ℝ,
    rxMat γ * rzMat β * rxMat α * rzMat (-φ) = rxMat (φ + γ) * rzMat β * rxMat α ∧
    rzMat φ * rxMat (-α) * rzMat (-β) * rxMat (-γ) = rxMat (-α) * rzMat (-β) * rxMat (-φ - γ)

/-! ## The statement -/

/-- **Block `jordanwigner`.** -/
def JordanWigner : Prop :=
  JWOperators ∧ QubitHamiltonians ∧ TrotterFactors

/-- **Block `paulirot`.** -/
def PauliRotations : Prop :=
  PauliRotClosedForm ∧ PauliRotBasics ∧ ByproductPropagation ∧ OneQubitRotations ∧
    EulerReduction ∧ RxxIdentity ∧ HubbardBasisChange ∧ EulerMerges

/-- The statement of the combined item `JORDANWIGNER` (with `PAULIROT`). -/
def Statement : Prop :=
  JordanWigner ∧ PauliRotations

end

end QCertBench.JORDANWIGNER
