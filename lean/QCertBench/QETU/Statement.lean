import QCertBench.QETU.Defs

/-!
# QETU: quantum eigenvalue transformation of unitaries (statement)

Item `QETU` (`items/QETU/ITEM.md`), library block `qetu`, the target of family `QETU`. The
definitions are in `QCertBench.QETU.Defs`, whose header records the model. Reused, all frozen or
accepted: item QSPSYM's `IsSymmetric`, `uzProd` ((B4)), `zMat`, `xRot`; item QSPCHAR's `IsEvenPoly`;
item AA's query model (`Program`, `Program.eval`, `Program.queries`, `Program.calls`); item
CIRCUIT's registers, gates, `act`, `ket`, `tensor`, `embed`, `op1`; BLOCKENC's `block`. This file
states; it proves nothing. `QCertBench.QETU.Main` proves `statement : Statement`.

## Target

Y. Dong, L. Lin, Y. Tong, arXiv:2204.05955v2 (`DLT22`), checked on the rendered pages
(2026-11-10).

* `Theorem1`: **Theorem 1 (QET-U)**, p. 5: "Let `U = e^{−iH}` with an `n`-qubit Hermitian matrix
  `H`. For any even real polynomial `F(x)` of degree `d` satisfying `|F(x)| ≤ 1`, `∀x ∈ [−1, 1]`, we
  can find a sequence of symmetric phase factors `Φ_z := (φ₀, φ₁, ⋯, φ₁, φ₀) ∈ ℝ^{d+1}`, such that
  the circuit in Fig. 1 (c) denoted by `𝒰` satisfies `(⟨0| ⊗ I_n)𝒰(|0⟩ ⊗ I_n) = F(cos(H/2))`." With
  the proof's (B11)–(B12) (p. 27): for an eigenvector `v` of `H` with eigenvalue `λ`,
  `𝒰|0⟩|v⟩ = F(cos(λ/2))|0⟩|v⟩ + α|1⟩|v⟩` with `α = Q(cos(λ/2)) sin(λ/2) + iG(cos(λ/2))`, `G, Q` those
  of (B4). Also: `U` and the circuit are unitary.
* `Corollary17`: **Corollary 17**, p. 28, the same with the oracle `V = diag(e^{iH}, e^{−iH})` of
  (B15) and the circuit of Fig. 7, giving `F(cos H)`, with its (B17).
* `Queries`: the circuits of Figs. 1(c) and 7 make exactly `d` queries: `d/2` to controlled `U`
  (resp. `V`) and `d/2` to controlled `U†` (resp. `V†`) for even `d`; all other instructions are the
  `6(d + 1)` one-qubit gates of the `d + 1` rotations `e^{iφ_j X}` on the ancilla.
* `Fig7Caption`: the caption of Fig. 7: `V†` is `V` conjugated by `X` on the ancilla (true); and
  "`e^{iφX}X = ie^{i(φ+π/2)X}`", false as printed: the factor is `−i`.
* `ProofStepB11`: the middle expression of (B11), `𝒰|0⟩|v_j⟩ = (U_{Φ_z}(cos(λ_j/2))|0⟩)|v_j⟩`, is
  false when `sin(λ_j/2) < 0`: on `F = 1 − 2x²`, `Φ = (π/4, π/2, π/4)` (a valid choice for (B4), with
  `G = 0`, `Q = −2x`), `n = 0`, `H = −π/2`, the circuit gives `|1⟩` and `U_{Φ_z}(cos(λ/2))|0⟩` gives
  `−|1⟩`. The theorem and (B12) hold (`Theorem1`).

## Not stated

* Theorems 15–16 (symmetric QSP): item QSPSYM, whose `Theorem16` this item uses.
* The success probability `‖f(H)|ψ⟩‖²` and the approximate state of the Fig. 1 caption: the caption
  is about an approximation `f ≈ F` that Theorem 1 does not state.
-/

namespace QCertBench.QETU

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.QSPSYM QCertBench.QSPCHAR Polynomial Set

noncomputable section

/-- **DLT22 Theorem 1 (QET-U)** with (B11)–(B12). For every even real `F` of degree `d` with
`|F| ≤ 1` on `[−1, 1]` there are symmetric phases `Φ` (and the `G`, `Q` of (B4) for `Φ`) such that,
for every `n` and every Hermitian `H` on `n` qubits, with `U = e^{−iH}`: `U` and the circuit `𝒰` of
Fig. 1(c) are unitary, `(⟨0| ⊗ I)𝒰(|0⟩ ⊗ I) = F(cos(H/2))`, and for an eigenvector `v` with
eigenvalue `μ`, `𝒰|0⟩|v⟩ = F(cos(μ/2))|0⟩|v⟩ + (Q(cos(μ/2)) sin(μ/2) + iG(cos(μ/2)))|1⟩|v⟩`. -/
def Theorem1 : Prop :=
  ∀ (d : ℕ) (F : ℝ[X]), F.degree = d → IsEvenPoly F →
    (∀ x ∈ Icc (-1 : ℝ) 1, |F.eval x| ≤ 1) →
    ∃ (Φ : Fin (d + 1) → ℝ) (G Q : ℝ[X]), IsSymmetric Φ ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, uzProd Φ x = zMat F G Q x) ∧
      ∀ (n : ℕ) (H : Op n), H.IsHermitian →
        evolution H ∈ unitaryGroup (Qubits n) ℂ ∧
        Program.eval (fun _ => evolution H) (qetu n Φ) ∈ unitaryGroup (Qubits (1 + n)) ℂ ∧
        BLOCKENC.block (a := 1) (Program.eval (fun _ => evolution H) (qetu n Φ)) = fCosHalf F H ∧
        ∀ (μ : ℝ) (v : State n), act H v = (μ : ℂ) • v →
          act (Program.eval (fun _ => evolution H) (qetu n Φ)) (tensor (ket (0 : Qubits 1)) v) =
            tensor (ket (0 : Qubits 1)) (((F.eval (Real.cos (μ / 2)) : ℝ) : ℂ) • v) +
              tensor (ket (1 : Qubits 1))
                ((((Q.eval (Real.cos (μ / 2)) * Real.sin (μ / 2) : ℝ) : ℂ) +
                  Complex.I * ((G.eval (Real.cos (μ / 2)) : ℝ) : ℂ)) • v)

/-- **DLT22 Corollary 17** with (B17): the same with the oracle `V = diag(e^{iH}, e^{−iH})` and the
circuit of Fig. 7, giving `F(cos H)`. -/
def Corollary17 : Prop :=
  ∀ (d : ℕ) (F : ℝ[X]), F.degree = d → IsEvenPoly F →
    (∀ x ∈ Icc (-1 : ℝ) 1, |F.eval x| ≤ 1) →
    ∃ (Φ : Fin (d + 1) → ℝ) (G Q : ℝ[X]), IsSymmetric Φ ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, uzProd Φ x = zMat F G Q x) ∧
      ∀ (n : ℕ) (H : Op n), H.IsHermitian →
        vOracle H ∈ unitaryGroup (Qubits (1 + n)) ℂ ∧
        Program.eval (fun _ => vOracle H) (qetuV n Φ) ∈ unitaryGroup (Qubits (1 + n)) ℂ ∧
        BLOCKENC.block (a := 1) (Program.eval (fun _ => vOracle H) (qetuV n Φ)) = fCos F H ∧
        ∀ (μ : ℝ) (v : State n), act H v = (μ : ℂ) • v →
          act (Program.eval (fun _ => vOracle H) (qetuV n Φ)) (tensor (ket (0 : Qubits 1)) v) =
            tensor (ket (0 : Qubits 1)) (((F.eval (Real.cos μ) : ℝ) : ℂ) • v) +
              tensor (ket (1 : Qubits 1))
                ((((Q.eval (Real.cos μ) * Real.sin μ : ℝ) : ℂ) +
                  Complex.I * ((G.eval (Real.cos μ) : ℝ) : ℂ)) • v)

/-- **The query counts of Figs. 1(c) and 7**: `d` queries, `d/2` forward and `⌈d/2⌉` backward, and
`7d + 6` instructions in all (the `6(d + 1)` others are the gates of the rotations `e^{iφ_j X}`). -/
def Queries : Prop :=
  ∀ (n d : ℕ) (Φ : Fin (d + 1) → ℝ),
    Program.queries (qetu n Φ) = d ∧ Program.calls () Call.ctrl (qetu n Φ) = d / 2 ∧
    Program.calls () Call.ctrlInv (qetu n Φ) = (d + 1) / 2 ∧ Circuit.size (qetu n Φ) = 7 * d + 6 ∧
    Program.queries (qetuV n Φ) = d ∧ Program.calls () Call.fwd (qetuV n Φ) = d / 2 ∧
    Program.calls () Call.inv (qetuV n Φ) = (d + 1) / 2 ∧ Circuit.size (qetuV n Φ) = 7 * d + 6

/-- **The caption of Fig. 7**: `V† = (X ⊗ I) V (X ⊗ I)`; and `e^{iφX}X = −ie^{i(φ+π/2)X}`, so the
printed `e^{iφX}X = ie^{i(φ+π/2)X}` is false. -/
def Fig7Caption : Prop :=
  (∀ (n : ℕ) (H : Op n), H.IsHermitian →
    (vOracle H)ᴴ = embed (anc n) (op1 pauliXMat) * vOracle H * embed (anc n) (op1 pauliXMat)) ∧
  (∀ φ : ℝ, xRot φ * pauliXMat = -(Complex.I • xRot (φ + Real.pi / 2))) ∧
  ¬ (∀ φ : ℝ, xRot φ * pauliXMat = Complex.I • xRot (φ + Real.pi / 2))

/-! ## The printed step (B11) -/

/-- The instance's phases `(π/4, π/2, π/4)`. -/
def phiEx : Fin 3 → ℝ :=
  ![Real.pi / 4, Real.pi / 2, Real.pi / 4]

/-- `F = 1 − 2x²`. -/
def fEx : ℝ[X] :=
  1 - C 2 * X ^ 2

/-- `G = 0`. -/
def gEx : ℝ[X] :=
  0

/-- `Q = −2x`. -/
def qEx : ℝ[X] :=
  -(C 2 * X)

/-- `H = −π/2` on no qubits. -/
def hEx : Op 0 :=
  ((-(Real.pi / 2) : ℝ) : ℂ) • 1

/-- **(B11)'s middle expression is false as printed**: `Φ = (π/4, π/2, π/4)` is symmetric and gives
(B4) with `F = 1 − 2x²`, `G = 0`, `Q = −2x`; for `n = 0`, `H = −π/2` (eigenvector `|⟩`, eigenvalue
`λ = −π/2`, `sin(λ/2) < 0`), `𝒰|0⟩|⟩ ≠ (U_{Φ_z}(cos(λ/2))|0⟩)|⟩`. -/
def ProofStepB11 : Prop :=
  IsSymmetric phiEx ∧ (∀ x ∈ Icc (-1 : ℝ) 1, uzProd phiEx x = zMat fEx gEx qEx x) ∧
    hEx.IsHermitian ∧ act hEx (ket (0 : Qubits 0)) = ((-(Real.pi / 2) : ℝ) : ℂ) • ket 0 ∧
    act (Program.eval (fun _ => evolution hEx) (qetu 0 phiEx))
        (tensor (ket (0 : Qubits 1)) (ket (0 : Qubits 0))) ≠
      tensor (act (op1 (uzProd phiEx (Real.cos (-(Real.pi / 2) / 2)))) (ket (0 : Qubits 1)))
        (ket (0 : Qubits 0))

/-- The statement of item `QETU`. -/
def Statement : Prop :=
  Theorem1 ∧ Corollary17 ∧ Queries ∧ Fig7Caption ∧ ProofStepB11

end

end QCertBench.QETU
