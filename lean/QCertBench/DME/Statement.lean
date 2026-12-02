import QCertBench.QDRIFT.Defs
import QCertBench.DENSITY.Model
import QCertBench.TRACEDIST.Model

/-!
# DME: density matrix exponentiation (statement)

Item `DME` (`items/DME/ITEM.md`), library block `dme`, the first target of family DME. This file
defines the protocol and states the claims; it proves nothing. `QCertBench.DME.Main` states
`statement : Statement`, which step 3 proves.

## Sources

* S. Kimmel, C. Y.-Y. Lin, G. H. Low, M. Ozols, T. J. Yoder, *Hamiltonian simulation with optimal
  sample complexity*, arXiv:1608.00281v1 (library source `KLLR17`; PDF page = printed page), checked
  on rendered pages 3, 4, 26 and 27 (2026-11-11):
  * p. 4, Theorem 1 ([LMR14]): "Let `ρ ∈ D(H_A)` and `σ ∈ D(H_A ⊗ H_B)` be two unknown quantum
    states and `t ∈ ℝ` (can be either positive or negative). Then there exists a quantum algorithm
    that transforms `σ_AB ⊗ ρ_{A_1} ⊗ ⋯ ⊗ ρ_{A_n}` into `σ̃_AB` such that
    `½‖(e^{−iρ_A t} ⊗ 𝟙_B)σ_AB(e^{iρ_A t} ⊗ 𝟙_B) − σ̃_AB‖₁ ≤ δ` (7), as long as the number of copies
    of `ρ` is `n = O(t²/δ)`. In other words, this quantum algorithm implements the unitary `e^{−iρt}`
    up to error `δ` in diamond norm, using `O(t²/δ)` copies of `ρ`."
  * p. 4, the sketch: (8) `e^{−iρt}σe^{iρt} = σ − i[ρ, σ]t − (1/2!)[ρ, [ρ, σ]]t² + ⋯`;
    (9)–(10) `Tr₂[e^{−iSΔ}(σ ⊗ ρ)e^{iSΔ}] = σ − i[ρ, σ]Δ + O(Δ²) = e^{−iρΔ}σe^{iρΔ} + O(Δ²)`;
    "If we take `Δ = δ/t` and repeat this procedure `O(t²/δ)` times, we end up implementing the
    operator `e^{−iρt}` up to error `O(Δ² · t²/δ) = O(δ)`"; "To obtain the result for diamond norm,
    we can simply replace `ρ` by `ρ_A ⊗ 𝟙_B` and `σ` by `σ_AB`."
  * p. 4, Remark 2, (11): `e^{−iSΔ} = (cos Δ)𝟙 − i(sin Δ)S`.
  * p. 3, (6): the diamond norm distance `½‖E₁ − E₂‖_⋄`, item DIAMOND's `diamondDist`.
  * p. 26, App. B: (94) `(e^{−iρ_Aε} ⊗ 𝟙_B)σ_AB(e^{iρ_Aε} ⊗ 𝟙_B) = σ_AB − i[ρ_A ⊗ 𝟙_B, σ_AB]ε
    − (1/2!)[ρ_A ⊗ 𝟙_B, [ρ_A ⊗ 𝟙_B, σ_AB]]ε² + ⋯`, after "Note that `e^{−iρ_Aε} ⊗ 𝟙_B =
    e^{−i(ρ_A⊗𝟙_B)ε}`"; "`S|i⟩_A|j⟩_{A_k} = |j⟩_A|i⟩_{A_k}` … Note that `S² = 𝟙` implies `S† = S`";
    (95) `e^{±iSε} = 𝟙 cos ε ± iS sin ε`; "The LMR algorithm simply applies the swap Hamiltonian `S`
    between systems A and `A_k` for some small amount of time `ε`, and then discards `A_k` (this is
    done consecutively for each copy `ρ_{A_k}` as `k` ranges from 1 to `n`)."
  * p. 27: (96) `Tr_{A_1}[(e^{−iS_{AA_1}ε} ⊗ 𝟙_B)(σ_AB ⊗ ρ_{A_1})(e^{iS_{AA_1}ε} ⊗ 𝟙_B)]
    = σ_AB cos² ε − i[ρ_A ⊗ 𝟙_B, σ_AB] sin ε cos ε + ρ_A ⊗ Tr_A(σ_AB) sin² ε`;
    (98) `½‖(e^{−iρ_Aε} ⊗ 𝟙_B)σ_AB(e^{iρ_Aε} ⊗ 𝟙_B) − Tr_{A_1}[⋯]‖₁ ≤ O(ε²)`; "Choosing `ε = t/n`".
* S. Lloyd, M. Mohseni, P. Rebentrost, arXiv:1307.0401v2 (library source `LMR14`), p. 2, Eq. (1):
  the same step with the copy first, `tr_P e^{−iSΔt} ρ ⊗ σ e^{iSΔt}`, and "Repeated application of
  (1) with `n` copies of `ρ` allows one to construct `e^{−iρnΔt}σe^{iρnΔt}`".

## Model (each point is a reading choice listed in `ITEM.md`)

* **Operators and maps** are those of items CPTP and DIAMOND: matrices on a finite type, maps
  `Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ`, `Φ ⊗ 1_{L(Z)}` as `tensorId Φ Z`, the partial traces
  `traceRight` (the last factor) and `traceLeft` (the first factor), channels as `IsChannel`, the
  trace distance `traceDist` and the diamond distance `diamondDist`. States are DENSITY's
  `IsDensity`.
* **Exponentials and unitary channels** are item QDRIFT's: `expI K s = e^{isK}` (Mathlib's
  `NormedSpace.exp`), so `e^{−iρt} = expI ρ (−t)` and `e^{∓iSΔ} = expI S (∓Δ)`; `conjMap U` is
  `X ↦ UXU*`; `liou K = i[K, ·]`.
* **One step** (`lmrStep ρ Δ`) acts on the register `A`: it appends a copy `ρ` in a new register
  `A₁` (the second factor), applies `e^{−iSΔ}`, and discards `A₁`. The operation after appending
  (`partialSwapStep Δ`) does not depend on `ρ` or `σ`; `ρ` enters only as the state of the copy.
  The register `B` is untouched, so on `σ_AB` the step is `lmrStep ρ Δ ⊗ 1_B`, which is `tensorId`;
  the claim `OneStep` shows that this is the source's (96) with `S_{AA₁} ⊗ 𝟙_B` on `A, B, A₁`.
* **The protocol** (`lmr ρ t n`) is `n` steps of time `Δ = t/n`, step `k` with its own fresh copy, so
  the input `σ ⊗ ρ^{⊗n}` is consumed one copy per step (App. B's "consecutively for each copy").
  It uses `n` copies.
* **`O(·)`** is an explicit constant `∃ C`, chosen before the dimensions, the time, the error and
  the states, as AGENTS.md §4 asks; the source's "`n = O(t²/δ)`" is "every `n ≥ Ct²/δ` works".
-/

namespace QCertBench.DME

open Matrix Complex QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DIAMOND QCertBench.DENSITY
  QCertBench.QDRIFT
open scoped Kronecker

noncomputable section

/-- **The swap** `S` of the register `A` and a copy `A₁` (KLLR17 p. 26:
"`S|i⟩_A|j⟩_{A_k} = |j⟩_A|i⟩_{A_k}`"), on `A × A` with `A` first and `A₁` second. -/
def swap (A : Type) [DecidableEq A] : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- **`S_{AA₁} ⊗ 𝟙_B`** on `(A × B) × A₁`, the order of `σ_AB ⊗ ρ_{A₁}` in (96): it exchanges the
labels of `A` and `A₁` and keeps the label of `B`. -/
def swapAB (A B : Type) [DecidableEq A] [DecidableEq B] :
    Matrix ((A × B) × A) ((A × B) × A) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.2 ∧ p.2 = q.1.1 ∧ p.1.2 = q.1.2 then 1 else 0

variable {A : Type} [Fintype A] [DecidableEq A]

/-- **Appending a copy** `ρ` in the register `A₁` (the second factor): `X ↦ X ⊗ ρ`. -/
def appendCopy (ρ : Matrix A A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix (A × A) (A × A) ℂ where
  toFun X := X ⊗ₖ ρ
  map_add' X Y := Matrix.add_kronecker X Y ρ
  map_smul' c X := Matrix.smul_kronecker c X ρ

/-- **The partial swap followed by discarding the copy** (KLLR17 p. 26: "applies the swap
Hamiltonian `S` between systems A and `A_k` for some small amount of time `ε`, and then discards
`A_k`"): `N ↦ Tr_{A₁}[e^{−iSΔ} N e^{iSΔ}]` on `A × A₁`. It does not depend on `ρ` or `σ`. -/
def partialSwapStep (Δ : ℝ) : Matrix (A × A) (A × A) ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun N := traceRight (expI (swap A) (-Δ) * N * expI (swap A) Δ)
  map_add' N N' := by
    ext a b
    simp [traceRight, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c N := by
    ext a b
    simp [traceRight, Finset.mul_sum]

/-- **One LMR step** on the register `A` with a fresh copy `ρ` (KLLR17 (96) and LMR14 (1)):
`X ↦ Tr_{A₁}[e^{−iSΔ}(X ⊗ ρ)e^{iSΔ}]`. -/
def lmrStep (ρ : Matrix A A ℂ) (Δ : ℝ) : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  partialSwapStep Δ ∘ₗ appendCopy ρ

/-- **The LMR protocol** with `n` copies for time `t` (KLLR17 p. 26, "this is done consecutively for
each copy `ρ_{A_k}` as `k` ranges from 1 to `n`"; p. 27, "Choosing `ε = t/n`"): `n` steps of time
`t/n`, each with its own copy; DIAMOND's `chain` applies step `0` first. For `n = 0` it is the
identity. -/
def lmr (ρ : Matrix A A ℂ) (t : ℝ) (n : ℕ) : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  chain fun _ : Fin n => lmrStep ρ (t / n)

end

/-- **The partial swap** (KLLR17 p. 26: "`S² = 𝟙` implies `S† = S`"; (95):
"`e^{±iSε} = 𝟙 cos ε ± iS sin ε`"; Remark 2, (11)): the swap is Hermitian and squares to `𝟙`, and
for every real `Δ`, `e^{iSΔ} = cos Δ 𝟙 + i sin Δ S` (the sign `−` is the case `−Δ`), a unitary. -/
def PartialSwap : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A],
    (swap A)ᴴ = swap A ∧ swap A * swap A = 1 ∧
      ∀ Δ : ℝ, expI (swap A) Δ =
          ((Real.cos Δ : ℝ) : ℂ) • (1 : Matrix (A × A) (A × A) ℂ) +
            (I * ((Real.sin Δ : ℝ) : ℂ)) • swap A ∧
        (expI (swap A) Δ)ᴴ * expI (swap A) Δ = 1

/-- **(94)** (KLLR17 App. B, p. 26: "Note that `e^{−iρ_Aε} ⊗ 𝟙_B = e^{−i(ρ_A⊗𝟙_B)ε}`, so we apply
the Hadamard Lemma … with `A = −i(ρ_A ⊗ 𝟙_B)ε` and `B = σ_AB`"; (8) is the case of a
one-dimensional `B`). For a state `ρ`, every real `ε` and every `σ`:
`e^{−iρε} ⊗ 𝟙 = e^{−i(ρ⊗𝟙)ε}`, and `(e^{−iρε} ⊗ 𝟙)σ(e^{iρε} ⊗ 𝟙)` is the sum of the series
`σ − i[ρ ⊗ 𝟙, σ]ε − (1/2!)[ρ ⊗ 𝟙, [ρ ⊗ 𝟙, σ]]ε² + ⋯`, written `∑_n (−ε)ⁿ/n! ℒⁿ(σ)` with QDRIFT's
`ℒ = liou (ρ ⊗ 𝟙) = i[ρ ⊗ 𝟙, ·]`, so that `(−ε)ⁿℒⁿ = (−iε)ⁿ[ρ ⊗ 𝟙, ·]ⁿ`. -/
def Eq94 : Prop :=
  ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (ρ : Matrix A A ℂ),
    IsDensity ρ → ∀ (ε : ℝ) (σ : Matrix (A × B) (A × B) ℂ),
      expI ρ (-ε) ⊗ₖ (1 : Matrix B B ℂ) = expI (ρ ⊗ₖ (1 : Matrix B B ℂ)) (-ε) ∧
        HasSum
          (fun n : ℕ => (((-ε) ^ n / n.factorial : ℝ) : ℂ) •
            (liou (ρ ⊗ₖ (1 : Matrix B B ℂ)) ^ n) σ)
          ((expI ρ (-ε) ⊗ₖ (1 : Matrix B B ℂ)) * σ * (expI ρ ε ⊗ₖ (1 : Matrix B B ℂ)))

/-- **(96)** (KLLR17 p. 27; LMR14 (1)): for a state `ρ`, every real `ε` and every `σ` on `A × B`,
`Tr_{A₁}[(e^{−iS_{AA₁}ε} ⊗ 𝟙_B)(σ ⊗ ρ_{A₁})(e^{iS_{AA₁}ε} ⊗ 𝟙_B)]
  = σ cos² ε − i[ρ ⊗ 𝟙_B, σ] sin ε cos ε + ρ ⊗ Tr_A(σ) sin² ε`,
and this is one LMR step on `A` with `B` untouched, `(lmrStep ρ ε ⊗ 1_B)(σ)`. -/
def OneStep : Prop :=
  ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (ρ : Matrix A A ℂ),
    IsDensity ρ → ∀ (ε : ℝ) (σ : Matrix (A × B) (A × B) ℂ),
      traceRight (expI (swapAB A B) (-ε) * (σ ⊗ₖ ρ) * expI (swapAB A B) ε) =
          ((Real.cos ε ^ 2 : ℝ) : ℂ) • σ -
            (I * ((Real.sin ε * Real.cos ε : ℝ) : ℂ)) •
              ((ρ ⊗ₖ (1 : Matrix B B ℂ)) * σ - σ * (ρ ⊗ₖ (1 : Matrix B B ℂ))) +
            ((Real.sin ε ^ 2 : ℝ) : ℂ) • (ρ ⊗ₖ traceLeft σ) ∧
        tensorId (lmrStep ρ ε) B σ =
          traceRight (expI (swapAB A B) (-ε) * (σ ⊗ₖ ρ) * expI (swapAB A B) ε)

/-- **The step and the protocol are channels** (KLLR17 p. 26: a unitary on `A ⊗ A_k`, then
discarding `A_k`), completely positive for every reference type in `Type` and trace preserving. -/
def Channels : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ), IsDensity ρ →
    (∀ Δ : ℝ, IsChannel.{0} (lmrStep ρ Δ)) ∧ ∀ (t : ℝ) (n : ℕ), IsChannel.{0} (lmr ρ t n)

/-- **The error of one step** (KLLR17 (98), and (9)–(10): "`= e^{−iρΔ}σe^{iρΔ} + O(Δ²)`"). The
`O(Δ²)` is `≤ CΔ²` with one constant `C` for every dimension, every state and every real `Δ`: in
diamond distance, and in trace distance on `σ_AB` for every `B` (98). -/
def StepError : Prop :=
  ∃ C : ℝ, ∀ (A : Type) [Fintype A] [DecidableEq A] (ρ : Matrix A A ℂ), IsDensity ρ → ∀ Δ : ℝ,
    diamondDist (lmrStep ρ Δ) (conjMap (expI ρ (-Δ))) ≤ C * Δ ^ 2 ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B] (σ : Matrix (A × B) (A × B) ℂ), IsDensity σ →
        traceDist ((expI ρ (-Δ) ⊗ₖ (1 : Matrix B B ℂ)) * σ * (expI ρ Δ ⊗ₖ (1 : Matrix B B ℂ)))
          (tensorId (lmrStep ρ Δ) B σ) ≤ C * Δ ^ 2

/-- **KLLR17 Theorem 1** (LMR14), (7). There is a constant `C` such that for every dimension, every
real `t` and every `δ > 0`, the LMR protocol with any number `n ≥ Ct²/δ` of copies implements
`e^{−iρt}` to diamond distance `δ` (KLLR17 (6), half the diamond norm), and, for every `B` and every
state `σ` on `A × B`, its output `σ̃ = (lmr ρ t n ⊗ 1_B)(σ)` satisfies
`½‖(e^{−iρt} ⊗ 𝟙_B)σ(e^{iρt} ⊗ 𝟙_B) − σ̃‖₁ ≤ δ`. The protocol is fixed by `t` and `n` before the
unknown states; `n = ⌈Ct²/δ⌉` copies suffice. -/
def Theorem1 : Prop :=
  ∃ C : ℝ, ∀ (A : Type) [Fintype A] [DecidableEq A] (t δ : ℝ), 0 < δ → ∀ n : ℕ, C * t ^ 2 / δ ≤ n →
    ∀ ρ : Matrix A A ℂ, IsDensity ρ →
      diamondDist (lmr ρ t n) (conjMap (expI ρ (-t))) ≤ δ ∧
        ∀ (B : Type) [Fintype B] [DecidableEq B] (σ : Matrix (A × B) (A × B) ℂ), IsDensity σ →
          traceDist ((expI ρ (-t) ⊗ₖ (1 : Matrix B B ℂ)) * σ * (expI ρ t ⊗ₖ (1 : Matrix B B ℂ)))
            (tensorId (lmr ρ t n) B σ) ≤ δ

/-- The statement of item `DME`: the partial swap, the expansion (94), the exact step (96), the
channels, the error of one step (98), and KLLR17 Theorem 1. -/
def Statement : Prop :=
  PartialSwap ∧ Eq94 ∧ OneStep ∧ Channels ∧ StepError ∧ Theorem1

end QCertBench.DME
