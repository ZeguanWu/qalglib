import QAlgLib.LIUUSYN.Statement
import QAlgLib.LIUSELECT.StatementPart2
import QAlgLib.LIUQSVTSIM.Statement
import QAlgLib.LIUQDRIFT.Statement

/-!
# LIUUSYN, part 1: the accuracy steps of Theorem 4's proof that do not use the parameters (statement)

Item `LIUUSYN` (`items/LIUUSYN/ITEM.md`), library block `liuusyn`. The target, Liu et al.
Theorem 4, is frozen in `Statement.lean`. Its proof (App. E) is long; this file freezes a first
part of it: the steps of the accuracy argument (§VI, App. E1 "Residual data", App. E2) that hold
for any parameters. They are stated in the generality in which the printed argument proves them.
This file defines and states; it proves nothing. Every definition below is part of the frozen
statement.

## Source (formulas checked on rendered pages on 2026-12-10, restated here in our words)

Liu et al., arXiv:2610.18589v1 (registry key `arxiv:2610.18589`, library label `Liu26`).

* **§VI, p. 10.** The residual `R_l = U W_{l−1}^†`. "Its principal Hermitian logarithm
  `H^{(l)} = −i log R_l`, whose eigenvalues lie in `(−π, π]`, satisfies
  `‖H^{(l)}‖ ≤ (π/2)‖R_l − I‖ = (π/2)‖U − W_{l−1}‖`." The update `W_l = e^{iφ_l}P_lᵀV_lP_lW_{l−1}`.
* **App. D, p. 19** (the convention): "choosing the Hermitian logarithm `H` with eigenvalues in
  `(−π, π]`; this is our convention for the principal Hermitian logarithm. Set `φ = tr H/N` and
  `H₀ = H − φI`. Since `‖H‖ ≤ π` and `|φ| ≤ π`, `‖H₀‖ ≤ ‖H‖ + |φ| ≤ 2π`."
* **App. E1, "Residual data", p. 21.** `Residual(R) = (H, φ, H₀)` with `H = −i log R`,
  `φ = tr H/N`, `H₀ = H − φI`, the eigenvalues of `H` in `(−π, π]`. "Thus `R = e^{iφ}e^{iH₀}` and
  `H₀` is traceless."
* **App. E2, "Level contraction", pp. 22–24.** The induction hypothesis `‖R_l − I‖ ≤ ε_{l−1}`
  "bounds every principal eigenphase in absolute value by `πε_{l−1}/2`, giving
  `‖H₀^{(l)}‖ ≤ 2‖H^{(l)}‖ ≤ πε_{l−1}`". With the generator-rounding bound of Lemma 9,
  "Duhamel's formula and product telescoping therefore give
  `‖V_l − e^{iH′(l)}‖ ≤ ε_l/2 + 16πb2^{−B} ∑_u α^{(l)}_{K_{l,u}} τ_{l,u}`" (E9), from the accepted
  `‖V_l^true − e^{iH′(l)}‖ ≤ ε_l/2` ((E5); the products (E4)). Substituting
  `W_l = e^{iφ_l}P_lᵀV_lP_lW_{l−1}` and `R_l = e^{iφ_l}P_lᵀe^{iH′(l)}P_l` into `R_{l+1} = UW_l^{−1}`
  gives `R_{l+1} = P_lᵀ e^{iH′(l)} V_l^{−1} P_l` (E10), "hence
  `‖U − W_l‖ = ‖R_{l+1} − I‖ = ‖e^{iH′(l)} − V_l‖`".
* **App. E2, "Corrections and stopping", p. 24.** With (E7),
  `R^{(j+1)} = (P_j^c)ᵀ e^{iG′_j} e^{−iG̃_j} P_j^c` (E11); "Unitary invariance and Duhamel's formula
  then imply `‖U − W^{(j)}‖ = ‖R^{(j+1)} − I‖ = ‖e^{iG′_j} − e^{iG̃_j}‖ ≤ ρ_j`".
* **p. 11 and App. E2, "Error analysis", p. 24.** "Single-qubit synthesis (Eq. (3)) therefore
  prepares the catalyst to error `δ_c` using `O(B log(B/δ_c))` T gates. Each query preserves the
  exact catalyst, so we prepare it once before the first query and unprepare it after the last.
  Comparing the complete circuit with an exactly initialized catalyst bounds the combined error by
  `2δ_c`, independently of the number of queries." "If the QSVT circuits use `N_rot > 0`
  variable-angle rotations, synthesize each to operator-norm error `ε/(8N_rot)`, giving total error
  at most `ε/8` by gate telescoping." "With the exact catalyst `|Ψ⟩`, queries to the block encodings
  of `K̃_k^{(l)}` and `G̃_j` are exact and preserve `|Ψ⟩`."
* **App. E3, "Remaining resources", p. 25.** "QSVT uses `O(1)` variable-angle rotations per query
  … each costing `O(L)` by Eq. (3)"; "reflections `O(n)` per query".
* **Lemma 3**, p. 4 (item `LIUQSVTSIM`): its circuits use the queries, Clifford and Toffoli gates
  and single-qubit rotations `e^{−iφσ_z}` (the alphabet `LIUQSVTSIM.Sym`). **Lemma 9**, p. 10
  (item `LIUSELECT`): queries implemented exactly given the catalyst (`LIUSELECT.ExactOp`).

## How the statement reads it (reading choices P1–P9 in `ITEM.md`)

* `ResidualData`: the principal Hermitian logarithm of a unitary `R` is a Hermitian `H` with
  spectrum in `(−π, π]` and `e^{iH} = R` (`PrincipalRange`); such an `H` exists, and every such `H`
  satisfies the bounds and identities above. `φ = tr H/N` is the real part of the trace (the trace of
  a Hermitian matrix is real) over `N = 2^n`.
* `ExpLipschitz`: Duhamel's bound `‖e^{iX} − e^{iY}‖ ≤ ‖X − Y‖` for Hermitian `X, Y`.
* `Eq9`: (E9)'s first inequality for any sample, with item `LIUQDRIFT`'s products: the unrounded
  product `orderedProd (segment A N_q) K` (`V_l^true`), the rounded one with the same durations
  `τ = λ/(N_q‖A_k‖)` of the unrounded pieces (`V_l`), and the weighted time `∑_u α_{K_u}τ_u`; the
  rounding bound `‖K̃_k − A_k‖ ≤ rα_k` with `r` in place of `16πb2^{−B}`.
* `ResidualUpdate`: (E10) and (E11) for any unitaries, any real orthogonal `P = Q` (as Lemma 5
  gives it, `Qᵀ Q = 1`) and any real `φ`; `W^{−1} = W†` for unitary `W`.
* `CatalystComparison`: for any program operator `V` and any state `Φ` on the last `c` wires (the
  catalyst), with `w` clean wires before it.
* `CatalystPrep` (flagged): `O(B log(B/δ_c))` with one constant, for `B ≥ 2` (so that
  `log(B/δ_c) > 0`); the error is the distance of the prepared state from `|Ψ⟩`; no ancilla.
* `SegmentCompile` (flagged): for every circuit over Lemma 3's alphabet and every block encoding
  whose four queries are implemented exactly given the catalyst (Lemma 9's form) with at most `q`
  T gates each: a Clifford or Toffoli gate costs at most `c` T gates (`O(1)`), a rotation at most
  `c log₂(2/η)` (Eq. (3) at error `η`), and the errors of the rotations add up by gate telescoping.
  The queries cost `q` each and are exact given the catalyst, as App. E2 says.

Auto-approved 2026-12-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The residual and its principal logarithm -/

/-- **The principal range** (App. D, p. 19): the eigenvalues of `H` lie in `(−π, π]`. -/
def PrincipalRange {n : ℕ} (H : Op n) : Prop :=
  spectrum ℝ H ⊆ Set.Ioc (-Real.pi) Real.pi

/-- **The scalar phase** `φ = tr H / N` (App. E1, p. 21), `N = 2^n`: the real part of the trace,
which is the trace itself for Hermitian `H`. -/
def scalarPhase {n : ℕ} (H : Op n) : ℝ :=
  (Matrix.trace H).re / 2 ^ n

/-- **The traceless part** `H₀ = H − φI` (Eq. (7), p. 5; App. E1). -/
def traceless {n : ℕ} (H : Op n) : Op n :=
  H - ((scalarPhase H : ℝ) : ℂ) • (1 : Op n)

/-- `e^{iφ}`. -/
def eI (φ : ℝ) : ℂ :=
  Complex.exp ((φ : ℂ) * Complex.I)

/-- **§VI (p. 10), App. D (p. 19), App. E1 "Residual data" (p. 21) and App. E2 (pp. 22–24).** Every
`R ∈ U(2^n)` has a principal Hermitian logarithm, a Hermitian `H` with eigenvalues in `(−π, π]` and
`e^{iH} = R`; and every such `H` has `‖H‖ ≤ (π/2)‖R − I‖` and `‖H‖ ≤ π`, while `φ = tr H/N` and
`H₀ = H − φI` satisfy: `H₀` is Hermitian and traceless, `R = e^{iφ}e^{iH₀}`, `|φ| ≤ ‖H‖` and
`‖H₀‖ ≤ 2‖H‖`. -/
def ResidualData : Prop :=
  ∀ (n : ℕ) (R : Op n), R ∈ unitaryGroup (Qubits n) ℂ →
    (∃ H : Op n, H.IsHermitian ∧ PrincipalRange H ∧ QDRIFT.expI H 1 = R) ∧
    ∀ H : Op n, H.IsHermitian → PrincipalRange H → QDRIFT.expI H 1 = R →
      ‖H‖ ≤ Real.pi / 2 * ‖R - 1‖ ∧ ‖H‖ ≤ Real.pi ∧
      (traceless H).IsHermitian ∧ (traceless H).trace = 0 ∧
      R = eI (scalarPhase H) • QDRIFT.expI (traceless H) 1 ∧
      |scalarPhase H| ≤ ‖H‖ ∧ ‖traceless H‖ ≤ 2 * ‖H‖

/-! ## Duhamel's formula and product telescoping -/

/-- **Duhamel's bound** (App. E2, in (E9) and after (E11)): `‖e^{iX} − e^{iY}‖ ≤ ‖X − Y‖` for
Hermitian `X` and `Y`. -/
def ExpLipschitz : Prop :=
  ∀ (n : ℕ) (X Y : Op n), X.IsHermitian → Y.IsHermitian →
    ‖QDRIFT.expI X 1 - QDRIFT.expI Y 1‖ ≤ ‖X - Y‖

/-- **(E9), first inequality** (App. E2, pp. 23–24): for Hermitian pieces `A_k` and rounded
Hermitian pieces `K̃_k` with `‖K̃_k − A_k‖ ≤ r α_k`, and any sample `K` of `N_q` piece indices, if the
unrounded product `V^true = ∏_u e^{iτ_u A_{K_u}}` (durations `τ = λ/(N_q‖A_k‖)` of (E3)) is within
`e` of `E`, then the rounded product `V = ∏_u e^{iτ_u K̃_{K_u}}` with the same durations is within
`e + r ∑_u α_{K_u} τ_u` of `E`. -/
def Eq9 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (A Kt : ι → Op n) (α : ι → ℝ) (r : ℝ) (Nq : ℕ)
    (K : Fin Nq → ι) (E : Op n) (e : ℝ),
    (∀ k, (A k).IsHermitian) → (∀ k, (Kt k).IsHermitian) → (∀ k, ‖Kt k - A k‖ ≤ r * α k) →
    ‖LIUQDRIFT.orderedProd (LIUQDRIFT.segment A Nq) K - E‖ ≤ e →
      ‖LIUQDRIFT.orderedProd (fun k => QDRIFT.expI (Kt k) (LIUQDRIFT.time A Nq k)) K - E‖ ≤
        e + r * LIUQDRIFT.weightedTime α A Nq K

/-! ## The residual update -/

/-- A real matrix as an operator. -/
def realOp {n : ℕ} (Q : Matrix (Qubits n) (Qubits n) ℝ) : Op n :=
  Q.map fun x => (x : ℂ)

/-- **The update of the ideal product** (p. 10; (E7), p. 22): `W' = e^{iφ} Pᵀ V P W`. -/
def nextProd {n : ℕ} (φ : ℝ) (Q : Matrix (Qubits n) (Qubits n) ℝ) (V W : Op n) : Op n :=
  eI φ • ((realOp Q)ᵀ * V * realOp Q * W)

/-- **(E10) and (E11)** (App. E2, p. 24): if the residual of `W` is `U W^† = e^{iφ} Pᵀ E P` with
`P` real orthogonal and `E` unitary, then the update `W' = e^{iφ} Pᵀ V P W` by a unitary `V` is
unitary, its residual is `U W'^† = Pᵀ E V^† P`, and `‖U − W'‖ = ‖U W'^† − I‖ = ‖E − V‖`. -/
def ResidualUpdate : Prop :=
  ∀ (n : ℕ) (U W E V : Op n) (Q : Matrix (Qubits n) (Qubits n) ℝ) (φ : ℝ),
    U ∈ unitaryGroup (Qubits n) ℂ → W ∈ unitaryGroup (Qubits n) ℂ →
    E ∈ unitaryGroup (Qubits n) ℂ → V ∈ unitaryGroup (Qubits n) ℂ → Qᵀ * Q = 1 →
    U * Wᴴ = eI φ • ((realOp Q)ᵀ * E * realOp Q) →
      nextProd φ Q V W ∈ unitaryGroup (Qubits n) ℂ ∧
      U * (nextProd φ Q V W)ᴴ = (realOp Q)ᵀ * E * Vᴴ * realOp Q ∧
      ‖U - nextProd φ Q V W‖ = ‖U * (nextProd φ Q V W)ᴴ - 1‖ ∧
      ‖U * (nextProd φ Q V W)ᴴ - 1‖ = ‖E - V‖

/-! ## The catalyst -/

/-- The operator `P` on the last `c` wires of `k + c` wires, the identity on the first `k`. -/
def onLast (k : ℕ) {c : ℕ} (P : Op c) : Op (k + c) :=
  embed (Fin.natAddEmb k) P

/-- **The catalyst comparison** (p. 11; App. E2 "Error analysis", p. 24): let `V` act on `k` wires,
`w` clean wires and `c` catalyst wires, and let `V` implement `G` (`‖G‖ ≤ 1`) to error `e` when the
catalyst wires hold the state `Φ`: `‖V(x ⊗ |0^w⟩ ⊗ Φ) − Gx ⊗ |0^w⟩ ⊗ Φ‖ ≤ e‖x‖` for every `x`. If
a unitary `P` prepares `Φ` from `|0^c⟩` to error `δ`, then `P†VP` (with `P` on the catalyst wires)
implements `G` to error `e + 2δ` with all `w + c` extra wires starting and ending in `|0⟩`. -/
def CatalystComparison : Prop :=
  ∀ (k w c : ℕ) (V : Op ((k + w) + c)) (G : Op k) (P : Op c) (Φ : State c) (e δ : ℝ),
    V ∈ unitaryGroup (Qubits ((k + w) + c)) ℂ → P ∈ unitaryGroup (Qubits c) ℂ → ‖G‖ ≤ 1 →
    (∀ x : State k,
      ‖act V (tensor (tensor x (ket (0 : Qubits w))) Φ) -
          tensor (tensor (act G x) (ket (0 : Qubits w))) Φ‖ ≤ e * ‖x‖) →
    ‖act P (ket (0 : Qubits c)) - Φ‖ ≤ δ →
      ∀ x : State k,
        ‖act (onLast (k + w) Pᴴ * V * onLast (k + w) P)
              (tensor (tensor x (ket (0 : Qubits w))) (ket (0 : Qubits c))) -
            tensor (tensor (act G x) (ket (0 : Qubits w))) (ket (0 : Qubits c))‖ ≤
          (e + 2 * δ) * ‖x‖

/-- **Preparing the catalyst** (p. 11, with Eq. (3)): one constant `c` such that for every `B ≥ 2`
and `δ ∈ (0, 1)` a Clifford+T program on the `B + 1` catalyst qubits, with no ancilla and at most
`c B log(B/δ)` T gates, maps `|0^{B+1}⟩` to within `δ` of the catalyst `|Ψ⟩` (item `LIUSELECT`'s
`catalyst B`). -/
def CatalystPrep : Prop :=
  ∃ c : ℝ, ∀ B : ℕ, 2 ≤ B → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ P : Program (B + 1), (tCount P : ℝ) ≤ c * (B * Real.log (B / δ)) ∧
      ‖act (progOp P) (ket (0 : Qubits (B + 1))) - LIUSELECT.catalyst B‖ ≤ δ

/-- **Compiling a QSVT circuit whose queries are exact given the catalyst** (App. E2 "Error
analysis", p. 24; App. E3 "Remaining resources", p. 25): one constant `c` (from Eq. (3)) such that
the following holds. Let `S` be a circuit over Lemma 3's alphabet on `n + m` wires, `U` a unitary
on `a + n` qubits, and `C₁, …, C₄` Clifford+T programs, each with at most `q` T gates and at most
`w` work qubits, that implement `U`, `U†` and their singly controlled versions exactly given the
catalyst `|Ψ⟩` on `B + 1` further qubits (item `LIUSELECT`'s `ExactOp`). Then for every
`η ∈ (0, 1)` some Clifford+T program `V` on the `n + m` wires of `S`, `w` work qubits and the
`B + 1` catalyst qubits has at most `q Q + c N_CT + c log₂(2/η) N_rot` T gates (`Q` queries,
`N_CT` Clifford and Toffoli gates, `N_rot` rotations of `S`) and implements `S` (with the block
encoding `U`) to error `N_rot η` given the catalyst:
`‖V(x ⊗ |0^w⟩ ⊗ |Ψ⟩) − Sx ⊗ |0^w⟩ ⊗ |Ψ⟩‖ ≤ N_rot η ‖x‖` for every `x`. -/
def SegmentCompile : Prop :=
  ∃ c : ℝ, ∀ (a n m : ℕ) (S : Circuit (LIUQSVTSIM.Sym a n) (n + m)) (U : Op (a + n)),
    U ∈ unitaryGroup (Qubits (a + n)) ℂ →
    ∀ (B w w₁ w₂ w₃ w₄ q : ℕ) (C₁ : Program (((a + n) + w₁) + (B + 1)))
      (C₂ : Program (((a + n) + w₂) + (B + 1))) (C₃ : Program (((1 + (a + n)) + w₃) + (B + 1)))
      (C₄ : Program (((1 + (a + n)) + w₄) + (B + 1))),
      w₁ ≤ w → w₂ ≤ w → w₃ ≤ w → w₄ ≤ w →
      LIUSELECT.ExactOp C₁ U → LIUSELECT.ExactOp C₂ Uᴴ →
      LIUSELECT.ExactOp C₃ (controlled U) → LIUSELECT.ExactOp C₄ (controlled Uᴴ) →
      tCount C₁ ≤ q → tCount C₂ ≤ q → tCount C₃ ≤ q → tCount C₄ ≤ q →
      ∀ η : ℝ, 0 < η → η < 1 →
        ∃ V : Program (((n + m) + w) + (B + 1)),
          (tCount V : ℝ) ≤ q * LIUQSVTSIM.queries S + c * LIUQSVTSIM.cliffordToffoli S +
              c * Real.logb 2 (2 / η) * LIUQSVTSIM.rotations S ∧
          ∀ x : State (n + m),
            ‖act (progOp V) (tensor (tensor x (ket (0 : Qubits w))) (LIUSELECT.catalyst B)) -
                tensor (tensor (act (Circuit.eval (LIUQSVTSIM.Sym.mat U) S) x)
                  (ket (0 : Qubits w))) (LIUSELECT.catalyst B)‖ ≤
              LIUQSVTSIM.rotations S * η * ‖x‖

/-! ## The statement of part 1 -/

/-- **The statement of part 1 of item `LIUUSYN`**: the steps of Theorem 4's accuracy argument that
hold for any parameters. Only the last field uses single-qubit synthesis (Eq. (3)), the flagged
hypothesis. -/
structure StatementPart1 : Prop where
  /-- §VI (p. 10), App. D (p. 19), App. E1 (p. 21), App. E2 (pp. 22–24). -/
  residualData : ResidualData
  /-- Duhamel's bound (App. E2). -/
  expLipschitz : ExpLipschitz
  /-- (E9), first inequality (App. E2). -/
  eq9 : Eq9
  /-- (E10) and (E11) (App. E2). -/
  residualUpdate : ResidualUpdate
  /-- The catalyst comparison (p. 11; App. E2). -/
  catalystComparison : CatalystComparison
  /-- Preparing the catalyst and compiling QSVT circuits, with Eq. (3) (p. 11; App. E2, E3). -/
  synthesis : FLAGGED.SingleQubitCliffordTApprox → CatalystPrep ∧ SegmentCompile

end

end QAlgLib.LIUUSYN
