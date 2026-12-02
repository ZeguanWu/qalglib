import QCertBench.DME.Statement
import QCertBench.HELSTROM.Model

/-!
# DMELOWER: the optimality of density matrix exponentiation (statement)

Item `DMELOWER` (`items/DMELOWER/ITEM.md`), library block `dmelower`, the second target of family
DME: Kimmel, Lin, Low, Ozols, Yoder (library source `KLLR17`, arXiv:1608.00281v1), §3 "LMR
Protocol is Optimal", Lemma 4 and Theorem 5 with their proofs (PDF pp. 6–7). This file defines and
states; it proves nothing. `QCertBench.DMELOWER.Main` states `statement : Statement`.

## The source (checked on rendered pages, 2026-11-11)

* (27), p. 6: "`ρ(x) := x|0⟩⟨0| + (1 − x)|1⟩⟨1| = ½𝟙 + (x − ½)Z` for some `x ∈ [0, 1]`."
* **Lemma 4**, p. 6: "Suppose we are promised that a state `ρ` is either `ρ(x)` or `ρ(x + ε)`
  where `x ∈ (η, 1 − η)` and `ε < η < 1/2`. Then given fewer than `C_η/ε²` copies of `ρ` for some
  constant `C_η` that depends only on `η`, the probability of correctly determining whether `ρ` is
  `ρ(x)` or `ρ(x + ε)` is at most 2/3."
* Its proof, p. 7: the maximum probability is at most [Hol73, Hel76]
  (28) `(1 + ½‖ρ(x)^{⊗n} − ρ(x + ε)^{⊗n}‖₁)/2`; "Now `ρ(x)` and `ρ(x + ε)` commute, so the trace
  distance in Eq. (28) becomes the total variation distance between the eigenvalues of the two
  states. Since `ρ(x)` is a rank-2 state, this variation distance is the same as the variation
  distance between two binomial distributions with `n` trials and probabilities `x` and `x + ε`
  respectively. Then if `n < C_η/ε²`, for a sufficiently small constant `C_η` that depends on `η`,
  as long as `ε < η`, the total variation distance between these two binomial distributions is less
  than 1/3 (from many sources, e.g. [AJ06])."
* **Theorem 5**, p. 7: "Let `f(t, δ)` be the number of copies of `ρ` required to implement the
  unitary `e^{−iρt}` up to error `δ` in trace norm. Then as long as `δ ≤ 1/6` and
  `δ/t ≤ 1/(6π)`, it holds that `f(t, δ) = Θ(t²/δ)`." "The upper bound holds by the LMR protocol,
  Theorem 1, so we will only prove the lower bound."
* Its proof, p. 7: `ρ₁ := ρ(½)`, `ρ₂ := ρ(½ + ε)`, "with `0 < ε ≤ 1/2`"; `U(ρ, t) := exp(−iρt)`;
  (29) `t_ε := (π/2) · (1/ε)`; (30) `U(ρ₁, t_ε) ∝ 𝟙`, `U(ρ₂, t_ε) ∝ Z`, "Consequently, applying
  `U(ρ, t)` to `|+⟩` and measuring in the `X`-basis will distinguish `ρ₁` from `ρ₂` with
  certainty."; "Thus, we can distinguish between `ρ = ρ₁` or `ρ = ρ₂` with probability at least
  2/3 using no more than `f(t_ε, 1/3)` copies of `ρ` by implementing a map that differs from
  `U(ρ, t_ε)` by trace norm 1/3. However Lemma 4 tells us that `C_η/ε²` samples of `ρ` are
  required if `ε < η ≤ 1/2`"; (31) `f(t_ε, 1/3) ≥ C_η/ε² = Ct_ε²`, `t_ε ≥ π`, "where
  `C := 4C_η/π²`"; (32) `mf(t, δ) ≥ f(mt, mδ)` "for any `t ∈ ℝ` and any integer `m ≥ 0`", "because
  one way of simulating `exp(−iρmt)` up to error `mδ` is to run `m` times a simulation of
  `exp(−iρt)` up to error `δ`"; with `m = ⌈1/(6δ)⌉`, (33)–(35)
  `f(t, δ) ≥ f(mt, mδ)/m ≥ C(mt)²/m = Cmt² = Ω(t²/δ)`, "where Eq. (34) holds because
  `mδ ≤ 1/6 + δ ≤ 1/3` and `mt ≥ t/(6δ) ≥ π`".

## Model (each point is a reading choice in `ITEM.md`)

* **A procedure with `n` copies** on the register `A` (R2) is any channel
  `Φ : L(A ⊗ A^{⊗n}) → L(A)` (CPTP's `IsChannel`, complete positivity against every reference type
  in `Type`), applied to `σ ⊗ ρ^{⊗n}` (HELSTROM's `tensorPower`, the first copy first). It is fixed
  before the unknown `ρ` and `σ`.
* **It implements `e^{−iρt}` up to error `δ` in trace norm** (`Implements`, R3) if
  `½‖e^{−iρt}σe^{iρt} − Φ(σ ⊗ ρ^{⊗n})‖₁ ≤ δ` for all states `ρ`, `σ` on `A`: TRACEDIST's
  `traceDist`, the convention of KLLR17 (7) and of DME's `Theorem1`; no reference system ("trace
  norm (not diamond norm)", p. 6). `e^{−iρt}` is QDRIFT's `expI ρ (−t)`.
* **`f(t, δ)`** is `copies A t δ`, the least `n` for which such a procedure exists (`Achieves`).
* **Success probabilities** are HELSTROM's `successProb (1/2)`: equal priors, as in (28) (R5).
* **The binomial distributions** are `binom n k x = C(n, k)xᵏ(1 − x)ⁿ⁻ᵏ`, `k = 0, …, n`, with total
  variation distance `tvBinom`; the eigenvalues of `ρ(x)^{⊗n}` are `seqProb x w`, the probability of
  the sequence `w ∈ {0, 1}ⁿ`.
-/

namespace QCertBench.DMELOWER

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY QCertBench.QDRIFT
  QCertBench.HELSTROM
open scoped Kronecker

noncomputable section

/-- **The Pauli matrix** `Z = |0⟩⟨0| − |1⟩⟨1|`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]

/-- **(27)**: `ρ(x) := x|0⟩⟨0| + (1 − x)|1⟩⟨1|`. -/
def rhoX (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(x : ℂ), ((1 - x : ℝ) : ℂ)]

/-- **`|+⟩⟨+|`** with `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
def plus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ => 1 / 2

/-- **`|−⟩⟨−|`** with `|−⟩ = (|0⟩ − |1⟩)/√2`. -/
def minus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = j then 1 / 2 else -1 / 2

/-- **The measurement in the `X`-basis** (p. 7): outcome `0` is `|+⟩`, outcome `1` is `|−⟩`. -/
def xMeasurement : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![plus, minus]

/-- **(29)**: `t_ε := (π/2) · (1/ε)`. -/
def tEps (ε : ℝ) : ℝ := Real.pi / 2 * (1 / ε)

/-- **The binomial distribution** with `n` trials and probability `x`: `C(n, k)xᵏ(1 − x)ⁿ⁻ᵏ`. -/
def binom (n k : ℕ) (x : ℝ) : ℝ := (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)

/-- **The total variation distance** of the binomial distributions with `n` trials and
probabilities `x` and `y`: `½∑_{k=0}^n |binom n k x − binom n k y|`. -/
def tvBinom (n : ℕ) (x y : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), |binom n k x - binom n k y|) / 2

/-- **The eigenvalue of `ρ(x)^{⊗n}` at the sequence `w ∈ {0, 1}ⁿ`**: `∏_i p(w_i)` with `p(0) = x`
and `p(1) = 1 − x`, the probability of `w` in `n` independent trials. -/
def seqProb {n : ℕ} (x : ℝ) (w : Fin n → Fin 2) : ℝ := ∏ i, ![x, 1 - x] (w i)

variable {A : Type} [Fintype A] [DecidableEq A]

/-- **A procedure with `n` copies implements `e^{−iρt}` up to error `δ` in trace norm**:
`½‖e^{−iρt}σe^{iρt} − Φ(σ ⊗ ρ^{⊗n})‖₁ ≤ δ` for all states `ρ` and `σ` on `A`. -/
def Implements {n : ℕ} (Φ : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ →ₗ[ℂ] Matrix A A ℂ)
    (t δ : ℝ) : Prop :=
  ∀ ρ σ : Matrix A A ℂ, IsDensity ρ → IsDensity σ →
    traceDist (expI ρ (-t) * σ * expI ρ t) (Φ (σ ⊗ₖ tensorPower ρ n)) ≤ δ

variable (A) in
/-- **`n` copies suffice**: some channel `Φ : L(A ⊗ A^{⊗n}) → L(A)` implements `e^{−iρt}` up to
error `δ` in trace norm. -/
def Achieves (n : ℕ) (t δ : ℝ) : Prop :=
  ∃ Φ : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ →ₗ[ℂ] Matrix A A ℂ,
    IsChannel.{0} Φ ∧ Implements Φ t δ

variable (A) in
/-- **`f(t, δ)`** (Theorem 5): the number of copies of `ρ` required to implement `e^{−iρt}` up to
error `δ` in trace norm on the register `A`, the least `n` with `Achieves A n t δ`. -/
def copies (t δ : ℝ) : ℕ :=
  sInf {n : ℕ | Achieves A n t δ}

end

/-- **(27)**: `ρ(x) = ½𝟙 + (x − ½)Z` for every real `x`, and `ρ(x)` is a state for `x ∈ [0, 1]`. -/
def Eq27 : Prop :=
  (∀ x : ℝ, rhoX x = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((x - 1 / 2 : ℝ) : ℂ) • pauliZ) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → IsDensity (rhoX x)

/-- **(28)** [Hol73, Hel76], for the states `ρ(x)` and `ρ(y)`, `x, y ∈ [0, 1]`: with `n` copies and
equal priors, every measurement identifies the state with probability at most
`(1 + ½‖ρ(x)^{⊗n} − ρ(y)^{⊗n}‖₁)/2`. -/
def Eq28 : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → ∀ (n : ℕ)
    (μ : Fin 2 → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), IsMeasurement μ →
      successProb (1 / 2) μ (tensorPower (rhoX x) n) (tensorPower (rhoX y) n) ≤
        (1 + 1 / 2 * traceNorm (tensorPower (rhoX x) n - tensorPower (rhoX y) n)) / 2

/-- **The trace distance is a total variation distance** (proof of Lemma 4): `ρ(x)^{⊗n}` is diagonal
with the eigenvalues `seqProb x w`; the trace distance of `ρ(x)^{⊗n}` and `ρ(y)^{⊗n}` is the total
variation distance `½∑_w |seqProb x w − seqProb y w|` of these eigenvalues, which is that of the
binomial distributions with `n` trials and probabilities `x` and `y`. -/
def TotalVariation : Prop :=
  ∀ (x y : ℝ) (n : ℕ),
    (∀ w w' : Fin n → Fin 2,
      tensorPower (rhoX x) n w w' = if w = w' then ((seqProb x w : ℝ) : ℂ) else 0) ∧
    traceDist (tensorPower (rhoX x) n) (tensorPower (rhoX y) n) =
      (∑ w : Fin n → Fin 2, |seqProb x w - seqProb y w|) / 2 ∧
    (∑ w : Fin n → Fin 2, |seqProb x w - seqProb y w|) / 2 = tvBinom n x y

/-- **The binomial bound** quoted in the proof of Lemma 4 ("from many sources, e.g. [AJ06]"): for
`0 < η < 1/2` there is `C_η > 0` such that for `x ∈ (η, 1 − η)`, `0 < ε < η` and `n < C_η/ε²`,
the binomial distributions with `n` trials and probabilities `x` and `x + ε` are at total
variation distance less than `1/3`. -/
def BinomialTV : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ Cη : ℝ, 0 < Cη ∧
    ∀ x ε : ℝ, η < x → x < 1 - η → 0 < ε → ε < η → ∀ n : ℕ, (n : ℝ) < Cη / ε ^ 2 →
      tvBinom n x (x + ε) < 1 / 3

/-- **Lemma 4** (p. 6), with the strict bound its proof gives (R6): for `0 < η < 1/2` there is
`C_η > 0`, depending only on `η`, such that for `x ∈ (η, 1 − η)`, `0 < ε < η` and every
`n < C_η/ε²`, every measurement on `n` copies identifies `ρ(x)` or `ρ(x + ε)` (equal priors) with
probability less than `2/3`. -/
def Lemma4 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ Cη : ℝ, 0 < Cη ∧
    ∀ x ε : ℝ, η < x → x < 1 - η → 0 < ε → ε < η → ∀ n : ℕ, (n : ℝ) < Cη / ε ^ 2 →
      ∀ μ : Fin 2 → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, IsMeasurement μ →
        successProb (1 / 2) μ (tensorPower (rhoX x) n) (tensorPower (rhoX (x + ε)) n) < 2 / 3

/-- **(29)–(30)** (p. 7): for `0 < ε ≤ 1/2`, `U(ρ₁, t_ε) = e^{−iρ(½)t_ε}` is a phase times `𝟙` and
`U(ρ₂, t_ε) = e^{−iρ(½+ε)t_ε}` a phase times `Z`; the `X`-basis measurement is projective, and
applied to `U(ρ, t_ε)|+⟩` it identifies `ρ₁` or `ρ₂` (equal priors) with certainty. -/
def Eq30 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∃ c : ℂ, ‖c‖ = 1 ∧ expI (rhoX (1 / 2)) (-tEps ε) = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∃ c : ℂ, ‖c‖ = 1 ∧ expI (rhoX (1 / 2 + ε)) (-tEps ε) = c • pauliZ) ∧
    IsProjective xMeasurement ∧
    successProb (1 / 2) xMeasurement
      (expI (rhoX (1 / 2)) (-tEps ε) * plus * expI (rhoX (1 / 2)) (tEps ε))
      (expI (rhoX (1 / 2 + ε)) (-tEps ε) * plus * expI (rhoX (1 / 2 + ε)) (tEps ε)) = 1

/-- **The distinguishing procedure** (p. 7: "we can distinguish between `ρ = ρ₁` or `ρ = ρ₂` with
probability at least 2/3 using no more than `f(t_ε, 1/3)` copies of `ρ` by implementing a map that
differs from `U(ρ, t_ε)` by trace norm 1/3"): for `0 < ε ≤ 1/2`, if `N` copies suffice for
`(t_ε, 1/3)` on a qubit, then some measurement on `N` copies identifies `ρ(½)` or `ρ(½ + ε)` (equal
priors) with probability at least `2/3`. -/
def Distinguish : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ N : ℕ, Achieves (Fin 2) N (tEps ε) (1 / 3) →
    ∃ μ : Fin 2 → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ, IsMeasurement μ ∧
      2 / 3 ≤ successProb (1 / 2) μ (tensorPower (rhoX (1 / 2)) N)
        (tensorPower (rhoX (1 / 2 + ε)) N)

/-- **(31)** (p. 7): there is `C > 0` such that for every `0 < ε ≤ 1/2`, `t_ε ≥ π` and every
number `N` of copies that suffices for `(t_ε, 1/3)` on a qubit has `N ≥ Ct_ε²`; that is,
`f(t_ε, 1/3) ≥ Ct_ε²`. -/
def Eq31 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    Real.pi ≤ tEps ε ∧ ∀ N : ℕ, Achieves (Fin 2) N (tEps ε) (1 / 3) → C * tEps ε ^ 2 ≤ N

/-- **(32)** (p. 7): `mf(t, δ) ≥ f(mt, mδ)` "for any `t ∈ ℝ` and any integer `m ≥ 0`": if `n`
copies suffice for `(t, δ)` on `A`, then `n · m` copies suffice for `(mt, mδ)`. -/
def Eq32 : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (n m : ℕ) (t δ : ℝ),
    Achieves A n t δ → Achieves A (n * m) (m * t) (m * δ)

/-- **Theorem 5** (p. 7), with `t > 0` (R8) and the ceiling of the copy count (R9): there are
constants `c > 0` and `C` such that for `δ ≤ 1/6` and `δ/t ≤ 1/(6π)`:
* the lower bound, proved in §3: `f(t, δ) ≥ ct²/δ` on a qubit;
* the upper bound, "by the LMR protocol, Theorem 1": on every register `A`, `f(t, δ)` copies
  suffice, and `f(t, δ) ≤ ⌈Ct²/δ⌉`. -/
def Theorem5 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ t δ : ℝ, 0 < t → 0 < δ → δ ≤ 1 / 6 → δ / t ≤ 1 / (6 * Real.pi) →
    c * t ^ 2 / δ ≤ copies (Fin 2) t δ ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A],
        Achieves A (copies A t δ) t δ ∧ copies A t δ ≤ ⌈C * t ^ 2 / δ⌉₊

/-- The statement of item `DMELOWER`: (27), (28), the total-variation step, the binomial bound,
Lemma 4, (29)–(30), the distinguishing procedure, (31), (32) and Theorem 5. -/
def Statement : Prop :=
  Eq27 ∧ Eq28 ∧ TotalVariation ∧ BinomialTV ∧ Lemma4 ∧ Eq30 ∧ Distinguish ∧ Eq31 ∧ Eq32 ∧
    Theorem5

end QCertBench.DMELOWER
