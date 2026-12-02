import QCertBench.DENSITY.Model

/-!
# DENSITY: density operators, partial traces and purifications (statement)

Item `DENSITY` (`items/DENSITY/ITEM.md`), library block `density`. The definitions are in
`QCertBench.DENSITY.Model`, whose header records the model and quotes the sources. This file
states; it proves nothing. `QCertBench.DENSITY.Main` states `statement : Statement`, which step 3
proves.

## What is stated

The block: "A mixed state is a positive semidefinite `ρ` with `tr ρ = 1`. The partial trace
`tr_B` gives the state of a subsystem, and every `ρ` has a purification `|ψ⟩_AB` with
`tr_B |ψ⟩⟨ψ| = ρ`." The claims below are what Watrous (`TQI`, 2018, author's PDF) and Lin Lin
(`LL`, arXiv:2201.08309v1, §1.2) state and prove or derive about these notions, each with its
locator. Formulas were checked against rendered PDF pages (TQI printed pp. 64, 68, 70, 71; LL
pp. 11–12) on 2026-10-28.

* `States`: pure states and mixtures are density operators, and every density operator is a
  mixture of pure states (TQI (2.8), (2.12) and p. 64; LL (1.37)–(1.38) and its "if and only
  if").
* `Evolution`: a unitary maps `|ψ⟩⟨ψ|` to `U|ψ⟩⟨ψ|U†` and density operators to density
  operators (LL (1.40); TQI Example 2.14).
* `Born`: CIRCUIT's Born-rule probabilities and expectation values are `Tr[P ρ]` and `Tr[M ρ]`
  for `ρ = |ψ⟩⟨ψ|` (LL (1.39)).
* `PartialTrace`: `trB` and `trA` are the unique linear maps with `Tr_B(A ⊗ B) = Tr(B) A` and
  `Tr_A(A ⊗ B) = Tr(A) B` (TQI (1.119)–(1.121), (2.32); LL (1.41)); they preserve the trace and
  positivity, so the reduction of a state is a state (TQI (2.30)); and LL Example 1.7.
* `Subsystem`: the reduced state gives every statistic of the subsystem: `Tr[(P ⊗ I)ρ] =
  Tr[P Tr_B ρ]` (LL (1.44)), and the probabilities of measuring either register of a pure state
  with CIRCUIT's `measProj` are the diagonal entries of its reduced state.
* `Purification`: TQI Theorem 2.10 (a purification on `n` extra qubits exists iff
  `rank P ≤ 2^n`), Corollary 2.11 (it exists when `m ≤ n`), and a purification of a state is a
  unit vector, so every state has one as the block says.

Not stated (reading R2 in `ITEM.md`): TQI's "pure if and only if extreme point" (p. 64), the
unitary equivalence of purifications (TQI Theorem 2.12, which the `uhlmann` item uses), the
converse "rank one implies `uu*`" of TQI p. 64, and LL's "`ρ² ⪯ ρ`" (asserted without proof;
issue DN-1).
-/

namespace QCertBench.DENSITY

open Matrix QCertBench.CIRCUIT
open scoped Kronecker ComplexOrder InnerProductSpace

/-- **States** (TQI §2.1.2: (2.12), (2.8) and p. 64; LL (1.37)–(1.38)). On `ℂ^ι` for any finite
`ι`:
* a pure state `|ψ⟩⟨ψ|` with `‖ψ‖ = 1` is a density operator of rank `1`;
* a mixture `∑_a p(a) ρ_a` of density operators by a probability vector `p` is a density
  operator;
* every density operator is a mixture of pure states ("It follows from the spectral theorem
  (Corollary 1.4) that every quantum state is a mixture of pure quantum states"). -/
def States : Prop :=
  ∀ (ι : Type) [Fintype ι],
    (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → IsDensity (ketbra ψ) ∧ (ketbra ψ).rank = 1) ∧
    (∀ (Γ : Type) [Fintype Γ] (p : Γ → ℝ) (ρ : Γ → Matrix ι ι ℂ),
      (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → (∀ a, IsDensity (ρ a)) →
        IsDensity (∑ a, (p a : ℂ) • ρ a)) ∧
    (∀ ρ : Matrix ι ι ℂ, IsDensity ρ →
      ∃ (p : ι → ℝ) (ψ : ι → EuclideanSpace ℂ ι), (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
        (∀ k, ‖ψ k‖ = 1) ∧ ρ = ∑ k, (p k : ℂ) • ketbra (ψ k))

/-- **Unitary evolution** (LL (1.40): `ρ = ∑_i p_i |ψ_i⟩⟨ψ_i| ↦ ∑_i p_i U|ψ_i⟩⟨ψ_i|U† = UρU†`;
TQI Example 2.14, the unitary channel `X ↦ UXU*`). On `n` qubits: `|Uψ⟩⟨Uψ| = U|ψ⟩⟨ψ|U†` for
every `U`, and a unitary maps density operators to density operators. -/
def Evolution : Prop :=
  ∀ (n : ℕ) (U : Op n),
    (∀ ψ : State n, ketbra (act U ψ) = U * ketbra ψ * Uᴴ) ∧
    (U ∈ unitaryGroup (Qubits n) ℂ → ∀ ρ : Op n, IsDensity ρ → IsDensity (U * ρ * Uᴴ))

/-- **The Born rule for density operators** (LL (1.39): "For a pure state, it can be verified that
… `p(m) = Tr[P_m ρ]`, `E_ρ[M] = Tr[M ρ]`"). For `ρ = |ψ⟩⟨ψ|` on `n` qubits: the expectation
`⟨ψ|M|ψ⟩` is `Tr[M ρ]` for every `M`, and CIRCUIT's probability `‖P_k ψ‖²` of an outcome whose
projection `P_k` is an orthogonal projection is `Tr[P_k ρ]`. -/
def Born : Prop :=
  ∀ (n : ℕ) (ψ : State n),
    (∀ M : Op n, ⟪ψ, act M ψ⟫_ℂ = trace (M * ketbra ψ)) ∧
    (∀ (K : Type) (P : K → Op n) (k : K), IsStarProjection (P k) →
      (prob (fun j => act (P j)) ψ k : ℂ) = trace (P k * ketbra ψ))

/-- **The partial trace** (TQI (1.119)–(1.121), (2.30)–(2.34); LL (1.41)–(1.43)). For the
registers `A` (first `m` wires) and `B` (last `n` wires):
* `trB` and `trA` are linear;
* `Tr_B(A ⊗ B) = Tr(B) A` and `Tr_A(A ⊗ B) = Tr(A) B` (TQI (1.120), (2.32); LL (1.41));
* they are the only linear maps with these properties (TQI: "the unique linear mapping that
  satisfies the equation" (2.32));
* they preserve the trace and positive semidefiniteness, so the reduction of a state is a state
  (TQI (2.30): "the state of the register … is called the reduction of `ρ`"; LL: "the reduced
  density operators `ρ_A, ρ_B`");
* LL Example 1.7 (1.43): for states `ρ₁, ρ₂`, `Tr_B[ρ₁ ⊗ ρ₂] = ρ₁` and `Tr_A[ρ₁ ⊗ ρ₂] = ρ₂`. -/
def PartialTrace : Prop :=
  ∀ m n : ℕ,
    IsLinearMap ℂ (trB (m := m) (n := n)) ∧ IsLinearMap ℂ (trA (m := m) (n := n)) ∧
    (∀ (A : Op m) (B : Op n), trB (kron A B) = trace B • A ∧ trA (kron A B) = trace A • B) ∧
    (∀ Φ : Op (m + n) →ₗ[ℂ] Op m, (∀ (A : Op m) (B : Op n), Φ (kron A B) = trace B • A) →
      ∀ ρ, Φ ρ = trB ρ) ∧
    (∀ Φ : Op (m + n) →ₗ[ℂ] Op n, (∀ (A : Op m) (B : Op n), Φ (kron A B) = trace A • B) →
      ∀ ρ, Φ ρ = trA ρ) ∧
    (∀ ρ : Op (m + n), trace (trB ρ) = trace ρ ∧ trace (trA ρ) = trace ρ) ∧
    (∀ ρ : Op (m + n), ρ.PosSemidef → (trB ρ).PosSemidef ∧ (trA ρ).PosSemidef) ∧
    (∀ ρ : Op (m + n), IsDensity ρ → IsDensity (trB ρ) ∧ IsDensity (trA ρ)) ∧
    (∀ (ρ₁ : Op m) (ρ₂ : Op n), IsDensity ρ₁ → IsDensity ρ₂ →
      trB (kron ρ₁ ρ₂) = ρ₁ ∧ trA (kron ρ₁ ρ₂) = ρ₂)

/-- **The reduced state describes the subsystem** (LL (1.44): "If a quantum observable is defined
only on the subsystem `A`, i.e., `M = M_A ⊗ I` …, then `p(m) = Tr[(P_m ⊗ I)ρ] = Tr[P_m Tr_B[ρ]] =
Tr[P_m ρ_A]`, `E_ρ[M] = Tr[(M_A ⊗ I)ρ] = Tr[M_A ρ_A]`", and the same for `B`). With CIRCUIT's
measurement of the first `m` wires (or the last `n` wires) of a pure state `ψ`, outcome `a` has
probability `⟨a|Tr_B|ψ⟩⟨ψ||a⟩` (or `⟨b|Tr_A|ψ⟩⟨ψ||b⟩`). -/
def Subsystem : Prop :=
  ∀ m n : ℕ,
    (∀ (P : Op m) (ρ : Op (m + n)), trace (kron P (1 : Op n) * ρ) = trace (P * trB ρ)) ∧
    (∀ (Q : Op n) (ρ : Op (m + n)), trace (kron (1 : Op m) Q * ρ) = trace (Q * trA ρ)) ∧
    (∀ (ψ : State (m + n)) (a : Qubits m),
      (prob (measProj (Fin.castAddEmb n)) ψ a : ℂ) = trB (ketbra ψ) a a) ∧
    (∀ (ψ : State (m + n)) (b : Qubits n),
      (prob (measProj (Fin.natAddEmb m)) ψ b : ℂ) = trA (ketbra ψ) b b)

/-- **Purifications** (TQI §2.1.3). For a positive semidefinite `P` on `m` qubits and a purifying
register of `n` qubits (dimension `2^n`):
* **Theorem 2.10**: "There exists a vector `u ∈ X ⊗ Y` such that `Tr_Y(uu*) = P` if and only if
  `dim(Y) ≥ rank(P)`";
* **Corollary 2.11**: if `dim(Y) ≥ dim(X)`, that is `m ≤ n`, every `P` has a purification;
* a purification of a density operator is a unit vector, so it is a pure state of `AB`
  (the block's `|ψ⟩_AB`): `‖ψ‖² = Tr(uu*) = Tr(Tr_Y(uu*)) = Tr ρ = 1`. -/
def Purification : Prop :=
  ∀ m n : ℕ,
    (∀ P : Op m, P.PosSemidef →
      ((∃ ψ : State (m + n), IsPurification P ψ) ↔ P.rank ≤ 2 ^ n)) ∧
    (m ≤ n → ∀ P : Op m, P.PosSemidef → ∃ ψ : State (m + n), IsPurification P ψ) ∧
    (∀ (ρ : Op m) (ψ : State (m + n)), IsDensity ρ → IsPurification ρ ψ → ‖ψ‖ = 1)

/-- The statement of item `DENSITY`: density operators, the partial trace and purifications. -/
def Statement : Prop :=
  States ∧ Evolution ∧ Born ∧ PartialTrace ∧ Subsystem ∧ Purification

end QCertBench.DENSITY
