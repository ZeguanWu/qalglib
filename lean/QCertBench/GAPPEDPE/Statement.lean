import QCertBench.GAPPEDPE.Model

/-!
# GAPPEDPE: gapped phase estimation (statement)

Item `GAPPEDPE` (`items/GAPPEDPE/ITEM.md`), library block `gappedpe`. This file states; it proves nothing.
`QCertBench.GAPPEDPE.Main` states `statement : Statement`.

## Source

CKS, arXiv:1511.02306v2, §5, p. 24 (rendered page checked on 2026-11-14), in our words:

* **Lemma 22** (gapped phase estimation). Let `U` be a unitary with eigenvectors `U|θ⟩ = e^{iθ}|θ⟩`, `θ ∈ [−1, 1]`,
  and let `φ ∈ (0, 1/4]`, `ε > 0`. Some unitary procedure GPE(`φ`, `ε`) makes `O((1/φ) log(1/ε))` queries to `U` and,
  on `|0⟩_C|0⟩_P|θ⟩`, prepares `(β₀|0⟩_C|γ₀⟩_P + β₁|1⟩_C|γ₁⟩_P)|θ⟩` with `|β₀|² + |β₁|² = 1`, `|β₁| ≤ ε` when
  `0 ≤ |θ| ≤ φ` and `|β₀| ≤ ε` when `2φ ≤ |θ| ≤ 1`; `C` has one qubit and `P` has `ℓ = O(log(1/φ) log(1/ε))`.
* **The proof** (one paragraph): standard phase estimation [CEMM98, App. C] estimates `θ` to precision `φ/2`, which
  separates the two cases, with probability above `1/2`, using `O(1/φ)` queries and `O(log(1/φ))` ancillas; it is
  repeated `O(log(1/ε))` times, a majority vote is encoded in `C`, and a standard Chernoff bound gives error
  probability at most `ε`.

## The claims (reading choices in `ITEM.md`)

* `Lemma22`: for every `φ ∈ (0, 1/4]`, `ε > 0`, unitary `U` and unit eigenvector `ψ` with phase `θ ∈ [−1, 1]`, the
  program `gpeProgram φ ε q` leaves `β₀ |0⟩_C|γ₀⟩_P|θ⟩ + β₁ |1⟩_C|γ₁⟩_P|θ⟩` with `β₀, β₁ ≥ 0`, `β₀² + β₁² = 1` and
  unit `γ₀`, `γ₁`, and `β₁ ≤ ε` when `|θ| ≤ φ`, `β₀ ≤ ε` when `2φ ≤ |θ|`. The program is fixed from `φ`, `ε` and `q`
  before the box, and its operator is unitary for every unitary `U`.
* `Cost`: one constant `C`, chosen first, such that for `ε ≤ 1/2` the program makes exactly `R(2^m − 1)` queries
  (calls of controlled-`U`), at most `C (1/φ) log(1/ε)`, and `P` has `R m ≤ C log(1/φ) log(1/ε)` qubits.
-/

namespace QCertBench.GAPPEDPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE Matrix

noncomputable section

/-- **CKS Lemma 22**, the state: GPE(`φ`, `ε`) on `|0⟩_C|0⟩_P|θ⟩`. -/
def Lemma22 : Prop :=
  ∀ (φ ε : ℝ), 0 < φ → φ ≤ 1 / 4 → 0 < ε →
  ∀ (q : ℕ) (U : Op q) (θ : ℝ) (ψ : State q),
    U ∈ unitaryGroup (Qubits q) ℂ → ‖ψ‖ = 1 → act U ψ = Complex.exp ((θ : ℂ) * Complex.I) • ψ →
    -1 ≤ θ → θ ≤ 1 →
    (gpeProgram φ ε q).eval (fun _ => U) ∈ unitaryGroup (Qubits (1 + (reps ε * estBits φ + q))) ℂ ∧
    ∃ (β₀ β₁ : ℝ) (γ₀ γ₁ : State (reps ε * estBits φ)),
      0 ≤ β₀ ∧ 0 ≤ β₁ ∧ ‖γ₀‖ = 1 ∧ ‖γ₁‖ = 1 ∧ β₀ ^ 2 + β₁ ^ 2 = 1 ∧
      (gpeProgram φ ε q).run (fun _ => U) (tensor (ket 0) (tensor (ket 0) ψ)) =
        (β₀ : ℂ) • tensor (ket (0 : Qubits 1)) (tensor γ₀ ψ) +
          (β₁ : ℂ) • tensor (ket (![1] : Qubits 1)) (tensor γ₁ ψ) ∧
      (|θ| ≤ φ → β₁ ≤ ε) ∧ (2 * φ ≤ |θ| → β₀ ≤ ε)

/-- **CKS Lemma 22**, the costs: `O((1/φ) log(1/ε))` queries and `ℓ = O(log(1/φ) log(1/ε))` qubits in `P`, with one
constant chosen first, for `ε ≤ 1/2`; the query count is read from the program. -/
def Cost : Prop :=
  ∃ C : ℝ, ∀ φ ε : ℝ, 0 < φ → φ ≤ 1 / 4 → 0 < ε → ε ≤ 1 / 2 → ∀ q : ℕ,
    (gpeProgram φ ε q).queries = reps ε * (2 ^ estBits φ - 1) ∧
    ((gpeProgram φ ε q).queries : ℝ) ≤ C * (1 / φ) * Real.log (1 / ε) ∧
    ((reps ε * estBits φ : ℕ) : ℝ) ≤ C * Real.log (1 / φ) * Real.log (1 / ε)

/-- The statement of item `GAPPEDPE`: CKS Lemma 22, its state and its costs. -/
def Statement : Prop :=
  Lemma22 ∧ Cost

end

end QCertBench.GAPPEDPE
