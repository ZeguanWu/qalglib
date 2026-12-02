import QCertBench.SSOHAM.Model

/-!
# SSOHAM: the two Hamiltonian families of SSO19, their kernels and gaps, and the schedule (statement)

Item `SSOHAM` (`items/SSOHAM/ITEM.md`), library block `ssoham` (wave 10), family `SSOQLSP`. The definitions are in
`QCertBench.SSOHAM.Model`, whose header quotes the source and records the model. This file states; it proves
nothing. `QCertBench.SSOHAM.Main` proves `statement : Statement`.

## Source

SSO19 = arXiv:1805.10549v2 (Subaşı, Somma, Orsucci), formulas checked against the TeX source and the PDF:
* Supp. p. 6: "`H(s)(1/A(s))|b̄⟩ = A(s)P^⊥_{b̄}|b̄⟩ = 0`. (13) `A(s)` is always invertible and its eigenvalues are
  `±√((1 − s)² + (sλ)²)`, where `λ` is an eigenvalue of `A`. We let `B(s) = A(s)P^⊥_{b̄}` and, since
  `H(s) = B(s)B†(s)`, we obtain `H(s) ≥ 0`. Also, the only eigenstate of zero eigenvalue of `P^⊥_{b̄}` is `|b̄⟩`,
  implying that `|x(s)⟩` is the unique eigenstate of zero eigenvalue (ground state) of `H(s)`. Any other eigenvalue
  is positive and bounded from above by 1, under the assumptions on `A`." Then (14) "`Δ(s) ≥ Δ*(s) :=
  (1 − s)² + (s/κ)²`, where `Δ*(s)` is a bound on the square of the smallest eigenvalue of `A(s)`", derived from
  Weyl's inequalities [Bha97].
* p. 3: "`(H′(s))² = diag(H(s), P^⊥_{b̄}(A(s))²P^⊥_{b̄})`, (11) … The subspace of `H′(s)` of eigenvalue zero is
  spanned by `{|0⟩ ⊗ |x(s)⟩, |1⟩ ⊗ |b̄⟩}`"; "`⟨0| ⊗ ⟨x(s)|H′(s′)|1⟩ ⊗ |b̄⟩ = 0`"; "The relevant spectral gap is now
  bounded by `√Δ*(s) > 0`." Supp. p. 7: "if `|γ(s)⟩` is an eigenstate of `H(s)` of eigenvalue `γ(s) > 0`,
  `B†(s)|γ(s)⟩ ≠ 0` is an eigenstate of `I(s)` with the same eigenvalue"; "`H′(s)` has a zero eigenvalue of
  degeneracy two".
* p. 2 and Supp. p. 8 for `A > 0`: "`|x(s)⟩ ∝ A(s)⁻¹|b⟩` is the unique ground state of `H(s)`"; "The same bounds for
  the spectral gap and path length that apply for general `A` also hold for this case."
* Supp. pp. 6–7 for the schedule: (18), (19) "This function increases monotonically in the region of interest",
  (22), (25) with "`κ + 1/(4κ) ≤ √(κ² + 1) ≤ κ + 1`"; "the function `1/Δ*(v)` reaches its maximum value of
  `κ² + 1` at `v = v_M`, and `v_a ≤ v_M ≤ v_b`". p. 3: "`v_a < v¹ < v² < … < v^q = v_b`", "`s⁰ = s(v_a) = 0`,
  `s^q = s(v_b) = 1`".

## What is stated (each point is a reading choice in `ITEM.md`)

`Statement := SigmaPM ∧ AFacts ∧ GeneralFamily ∧ PosFamily ∧ Schedule ∧ Grid`.
* `SigmaPM`: SSO19's `σ^± = (X ± iY)/2` are item `LTQLSP`'s `σ₊ = |0⟩⟨1|` and `σ₋ = |1⟩⟨0|` (the bridge for reuse).
* `AFacts`, the block's (1): `A(s)` Hermitian, `A(s)² = (1 − s)²1 + s²(1 ⊗ A²)`, `‖A(s)v‖ ≥ √Δ*(s)‖v‖`,
  `A(s)` invertible with `‖A(s)⁻¹‖ ≤ 1/√Δ*(s)` (the operator form of "`Δ*(s)` is a bound on the square of the
  smallest eigenvalue of `A(s)`"), its eigenvalues `±√((1 − s)² + (sλ)²)` as a set equality, and `‖A(s)‖ ≤ 1`.
* `Spectral M c g` bundles the block's (2)–(4) for `H = Ham M c`, `H′ = Ham' M c`, `x = solState M c`:
  `‖x‖ = 1`; `H ⪰ 0`, `‖H‖ ≤ 1`, `Hx = 0` (13), `ker H = span{x}`, every nonzero eigenvalue `γ ≥ g` (14);
  `H′` Hermitian, `‖H′‖ ≤ 1`, (11), `ker H′ = span{|0⟩x, |1⟩c}` of dimension `2`, every nonzero eigenvalue
  `|μ| ≥ √g`; `|0⟩x ∈ V` and `ker H′ ∩ V = span{|0⟩x}`.
* `GeneralFamily`: `Spectral (A(s)) |b̄⟩ Δ*(s)` for `s ∈ [0, 1]` (so `H(s)`, `H′(s)`, `|x(s)⟩` of Eqs. (3), (10),
  (4)), `V` invariant under every `H′(s)`, `|x(0)⟩ = |−⟩|b⟩` and `|x(1)⟩ = |+⟩|x⟩`. The gap (14) is proved by
  SSO19's own `B†B` argument (Supp. p. 7), not Weyl's inequalities (issue SSO-5).
* `PosFamily`, the block's (5) for `A > 0` (issue SSO-14): `A(s) = (1 − s)1 + sA` Hermitian with
  `A(s) ⪰ (1 − s + s/κ)1` (`LTQLSP.gapLB`), `Δ*(s) ≤ (1 − s + s/κ)²`, `‖A(s)v‖ ≥ √Δ*(s)‖v‖`, invertible with
  `‖A(s)⁻¹‖ ≤ 1/√Δ*(s)`, `‖A(s)‖ ≤ 1`, `Spectral (A(s)) |b⟩ Δ*(s)`, `V` invariant, `|x(0)⟩ = |b⟩`, `|x(1)⟩ = |x⟩`.
* `Schedule`, the block's (6) without `ε`: (18) for every `v`, `s` strictly increasing on `ℝ`, (22), `v_a < v_b`,
  `log(2κ + 2) ≤ v_b − v_a ≤ L*` (25) (the lower bound is ours, issue SSO-4), `Δ*(s) ≥ 1/(1 + κ²)` for every real
  `s`, and the unimodality of `1/Δ*(s(v))` with maximum `κ² + 1` at `v_M` (asserted by SSO19, issue SSO-8).
* `Grid`, the block's (6) with `ε`: `q ≥ 1`, `0 < δ ≤ L*/q` (issue SSO-9), `v⁰ = v_a`, `v^q = v_b`, `s⁰ = 0`,
  `s^q = 1`, `v^j` strictly increasing, `s^j ∈ [0, 1]` for `j ≤ q`.

**Not stated** (reasons in `ITEM.md`): the full list `{0, 0, ±√γ_j}` of the eigenvalues of `H′(s)` and the symmetry
`(Z ⊗ 1)H′(s)(Z ⊗ 1) = −H′(s)` (p. 3, Supp. p. 7; no later step uses them beyond the kernel and the gap); the
eigenpath's derivative, path length and time bounds (items `SSOPATH`, `SSOTIME`); the randomization method (items
`RANDDEPHASE`, `RMWEAK`, `SSOQLSP`); the invariance of `V` under `e^{−itH′(s)}` (item `SSOQLSP`).

Auto-approved (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SSOHAM

open Matrix Set QCertBench.CIRCUIT
open QCertBench.DENSITY (kron)
open QCertBench.LTQLSP (Qb sigmaPlus sigmaMinus Af gapLB IsPDQLSPMatrix)
open QCertBench.QLSP (IsQLSPMatrix solState)
open QCertBench.ADIABATIC (realSpectrum)
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-- **p. 3**: SSO19's `σ⁺ = (X + iY)/2` and `σ⁻ = (X − iY)/2` are `|0⟩⟨1|` and `|1⟩⟨0|` (item `LTQLSP`'s
`sigmaPlus`, `sigmaMinus`). -/
def SigmaPM : Prop :=
  sigmaP = sigmaPlus ∧ sigmaM = sigmaMinus

/-- **The block's (2)–(4)** for the families built from a matrix `M` (for `A(s)`) and a vector `c` (for `|b̄⟩`),
with gap bound `g` (for `Δ*(s)`); `H = Ham M c`, `H′ = Ham' M c`, `x = solState M c`, `V = Vsub c`:
* `‖x‖ = 1` (Eq. (4) is a state);
* (2), Supp. p. 6: `H ⪰ 0`, `‖H‖ ≤ 1`, `Hx = 0` (Eq. (13)), `ker H = span{x}`, and every nonzero eigenvalue `γ`
  of `H` has `γ ≥ g` (Eq. (14));
* (3), p. 3: `H′` is Hermitian, `‖H′‖ ≤ 1`, `H′² = |0⟩⟨0| ⊗ H + |1⟩⟨1| ⊗ P^⊥_c M² P^⊥_c` (Eq. (11)),
  `ker H′ = span{|0⟩x, |1⟩c}`, of dimension `2` (Supp. p. 7), and every nonzero eigenvalue `μ` of `H′` has
  `|μ| ≥ √g`;
* (4), issue SSO-3: `|0⟩x ∈ V` and `ker H′ ∩ V = span{|0⟩x}`. -/
def Spectral {N : ℕ} (M : Op N) (c : State N) (g : ℝ) : Prop :=
  ‖solState M c‖ = 1 ∧
  -- (2)
  (Ham M c).PosSemidef ∧ ‖Ham M c‖ ≤ 1 ∧
  act (Ham M c) (solState M c) = 0 ∧
  LinearMap.ker (act (Ham M c) : State N →ₗ[ℂ] State N) = Submodule.span ℂ {solState M c} ∧
  (∀ γ ∈ realSpectrum (Ham M c), γ ≠ 0 → g ≤ γ) ∧
  -- (3)
  (Ham' M c).IsHermitian ∧ ‖Ham' M c‖ ≤ 1 ∧
  Ham' M c * Ham' M c =
    kron (proj (0 : Qubits 1)) (Ham M c) + kron (proj (1 : Qubits 1)) (Qb c * (M * M) * Qb c) ∧
  LinearMap.ker (act (Ham' M c) : State (1 + N) →ₗ[ℂ] State (1 + N)) =
    Submodule.span ℂ {tensor (ket (0 : Qubits 1)) (solState M c), tensor (ket (1 : Qubits 1)) c} ∧
  Module.finrank ℂ (LinearMap.ker (act (Ham' M c) : State (1 + N) →ₗ[ℂ] State (1 + N))) = 2 ∧
  (∀ μ ∈ realSpectrum (Ham' M c), μ ≠ 0 → Real.sqrt g ≤ |μ|) ∧
  -- (4)
  tensor (ket (0 : Qubits 1)) (solState M c) ∈ Vsub c ∧
  LinearMap.ker (act (Ham' M c) : State (1 + N) →ₗ[ℂ] State (1 + N)) ⊓ Vsub c =
    Submodule.span ℂ {tensor (ket (0 : Qubits 1)) (solState M c)}

/-- **The block's (1)**, Supp. p. 6: for `A` with the QLSP promise and `s ∈ [0, 1]`, `A(s)` is Hermitian,
`A(s)² = (1 − s)²1 + s²(1 ⊗ A²)`, `‖A(s)v‖ ≥ √Δ*(s)‖v‖`, `A(s)` is invertible with `‖A(s)⁻¹‖ ≤ 1/√Δ*(s)`, its
eigenvalues are `±√((1 − s)² + (sλ)²)` for the eigenvalues `λ` of `A`, and `‖A(s)‖ ≤ 1`. -/
def AFacts : Prop :=
  ∀ (n : ℕ) (κ s : ℝ) (A : Op n), IsQLSPMatrix κ A → s ∈ Icc (0 : ℝ) 1 →
    (Amat A s).IsHermitian ∧
    Amat A s * Amat A s =
      (((1 - s) ^ 2 : ℝ) : ℂ) • (1 : Op (1 + n)) + ((s ^ 2 : ℝ) : ℂ) • kron (1 : Op 1) (A * A) ∧
    (∀ v : State (1 + n), Real.sqrt (gapStar κ s) * ‖v‖ ≤ ‖act (Amat A s) v‖) ∧
    IsUnit (Amat A s) ∧
    ‖(Amat A s)⁻¹‖ ≤ (Real.sqrt (gapStar κ s))⁻¹ ∧
    spectrum ℝ (Amat A s) =
      ⋃ l ∈ spectrum ℝ A,
        ({Real.sqrt ((1 - s) ^ 2 + (s * l) ^ 2), -Real.sqrt ((1 - s) ^ 2 + (s * l) ^ 2)} : Set ℝ) ∧
    ‖Amat A s‖ ≤ 1

/-- **The block's (2)–(4) for the general family**: for `A` with the QLSP promise and a unit `b`, the facts
`Spectral` hold for `H(s) = Ham (A(s)) |b̄⟩`, `H′(s) = Ham' (A(s)) |b̄⟩` and `|x(s)⟩` with the gap bound `Δ*(s)`
for every `s ∈ [0, 1]`; `V = {|1⟩|b̄⟩}^⊥` is invariant under every `H′(s)`; and `|x(0)⟩ = |−⟩|b⟩`,
`|x(1)⟩ = |+⟩|x⟩` (p. 2). -/
def GeneralFamily : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (A : Op n) (b : State n), IsQLSPMatrix κ A → ‖b‖ = 1 →
    (∀ s ∈ Icc (0 : ℝ) 1, Spectral (Amat A s) (bbar b) (gapStar κ s)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ ψ ∈ Vsub (bbar b), act (H' A b s) ψ ∈ Vsub (bbar b)) ∧
    xs A b 0 = tensor ONEBITTELE.minus b ∧
    xs A b 1 = tensor ONEBITTELE.plus (solState A b)

/-- **The block's (5), the `A > 0` family** (p. 2; Supp. p. 8, issue SSO-14): for `A` with eigenvalues in
`[1/κ, 1]`, a unit `b` and `s ∈ [0, 1]`, `A(s) = (1 − s)1 + sA` is Hermitian, `A(s) ⪰ (1 − s + s/κ)1`,
`Δ*(s) ≤ (1 − s + s/κ)²`, `‖A(s)v‖ ≥ √Δ*(s)‖v‖`, `A(s)` is invertible with `‖A(s)⁻¹‖ ≤ 1/√Δ*(s)`, `‖A(s)‖ ≤ 1`,
`Spectral` holds for `Hpos`, `Hpos'`, `xpos` with the gap bound `Δ*(s)`, and `V = {|1⟩|b⟩}^⊥` is invariant under
`Hpos'`; `|x(0)⟩ = |b⟩` and `|x(1)⟩ = |x⟩`. -/
def PosFamily : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (A : Op n) (b : State n), IsPDQLSPMatrix κ A → ‖b‖ = 1 →
    (∀ s ∈ Icc (0 : ℝ) 1,
      (Af A s).IsHermitian ∧
      (Af A s - ((gapLB κ s : ℝ) : ℂ) • (1 : Op n)).PosSemidef ∧
      gapStar κ s ≤ gapLB κ s ^ 2 ∧
      (∀ v : State n, Real.sqrt (gapStar κ s) * ‖v‖ ≤ ‖act (Af A s) v‖) ∧
      IsUnit (Af A s) ∧
      ‖(Af A s)⁻¹‖ ≤ (Real.sqrt (gapStar κ s))⁻¹ ∧
      ‖Af A s‖ ≤ 1 ∧
      Spectral (Af A s) b (gapStar κ s) ∧
      ∀ ψ ∈ Vsub b, act (Hpos' A b s) ψ ∈ Vsub b) ∧
    xpos A b 0 = b ∧ xpos A b 1 = solState A b

/-- **The block's (6), the schedule** (Supp. pp. 6–7): for `κ ≥ 1`, `s(v)` solves `∂_v s = √(Δ*(s)/2)` (Eq. (18))
for every real `v` and is strictly increasing; `s(v_a) = 0`, `s(v_b) = 1` (Eq. (22)); `v_a < v_b` and
`log(2κ + 2) ≤ v_b − v_a ≤ L*` (Eq. (25); the lower bound is ours, issue SSO-4); `Δ*(s) ≥ 1/(1 + κ²)` for every
real `s`; `v_a ≤ v_M ≤ v_b`, `s(v_M) = κ²/(1 + κ²)`, `1/Δ*(s(v_M)) = κ² + 1`, and `1/Δ*(s(v))` increases on
`[v_a, v_M]` and decreases on `[v_M, v_b]` (asserted by SSO19, issue SSO-8). -/
def Schedule : Prop :=
  ∀ κ : ℝ, 1 ≤ κ →
    (∀ v : ℝ, HasDerivAt (sNat κ) (Real.sqrt (gapStar κ (sNat κ v) / 2)) v) ∧
    StrictMono (sNat κ) ∧
    sNat κ (va κ) = 0 ∧ sNat κ (vb κ) = 1 ∧
    va κ < vb κ ∧
    Real.log (2 * κ + 2) ≤ vb κ - va κ ∧ vb κ - va κ ≤ Lstar κ ∧
    (∀ s : ℝ, (1 + κ ^ 2)⁻¹ ≤ gapStar κ s) ∧
    va κ ≤ vM κ ∧ vM κ ≤ vb κ ∧
    sNat κ (vM κ) = κ ^ 2 / (1 + κ ^ 2) ∧
    1 / gapStar κ (sNat κ (vM κ)) = κ ^ 2 + 1 ∧
    MonotoneOn (fun v => 1 / gapStar κ (sNat κ v)) (Icc (va κ) (vM κ)) ∧
    AntitoneOn (fun v => 1 / gapStar κ (sNat κ v)) (Icc (vM κ) (vb κ))

/-- **The block's (6), the grid** (p. 3; issues SSO-4, SSO-9): for `κ ≥ 1` and `ε > 0`, `q = ⌈4(L*)²/ε⌉ ≥ 1`,
`0 < δ ≤ L*/q` for `δ = (v_b − v_a)/q`, `v⁰ = v_a`, `v^q = v_b`, `s⁰ = 0`, `s^q = 1`, `v^j` is strictly increasing in
`j`, and `s^j ∈ [0, 1]` for `j ≤ q`. -/
def Grid : Prop :=
  ∀ κ ε : ℝ, 1 ≤ κ → 0 < ε →
    1 ≤ qSteps κ ε ∧
    0 < delta κ ε ∧ delta κ ε ≤ Lstar κ / (qSteps κ ε : ℝ) ∧
    vGrid κ ε 0 = va κ ∧ vGrid κ ε (qSteps κ ε) = vb κ ∧
    sGrid κ ε 0 = 0 ∧ sGrid κ ε (qSteps κ ε) = 1 ∧
    StrictMono (vGrid κ ε) ∧
    ∀ j ≤ qSteps κ ε, sGrid κ ε j ∈ Icc (0 : ℝ) 1

/-- The statement of item `SSOHAM` (library block `ssoham`). -/
def Statement : Prop :=
  SigmaPM ∧ AFacts ∧ GeneralFamily ∧ PosFamily ∧ Schedule ∧ Grid

end

end QCertBench.SSOHAM
