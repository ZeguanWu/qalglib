import QCertBench.KROVIODE.Defs

/-!
# KROVIODE: Krovi's linear-ODE algorithm without diagonalizability (statement)

Item `KROVIODE` (`items/KROVIODE/ITEM.md`), library block `kroviode`. The definitions are in
`QCertBench.KROVIODE.Defs`; this file states the item's claims and proves nothing.
`QCertBench.KROVIODE.Main` proves `statement : Statement` and refutes the two printed forms of Theorem 4.

Throughout, `T = mh`, `x_T = x(T)` is item ODETAYLORLS's `odeSol A x₀ b T`, `y_m` is `ySeq A h k x₀ b m`, `e = exp 1`,
and the hypothesis of Theorem 3 (Eq. (5.45)) is `(k+1)! ≥ (me³/δ)(1 + Te²‖b‖/‖x_T‖)`.

## What is claimed (reading choices in `ITEM.md`)

* `Lemma9` (p. 14) and `Lemma10` (pp. 14–15), as printed. Lemma 10's printed proof has a false step (route change
  R8); the claim holds.
* `Theorem3` (p. 16): `‖x_T − y_m‖ ≤ δ‖x_T‖`, with `δ ≤ e` (R7).
* `LinearSystem` (Eqs. (4.8)–(4.22)): `L` is invertible and the solution of `L|y⟩ = |ψ_in⟩` is `solState`
  (readings (c) and (f)).
* `Theorem4` (pp. 17–18) in the form its proof supports: `κ_L ≤ (1 + √(k+1)e)(1 + (m+p)√(k+1)eC(A)(1+δ))`. The
  printed bounds (5.64) and (5.76) are stated as `Theorem4Printed` and `Theorem4PrintedBigO` and refuted in
  `Main` (counterexample `A = 0`, R10).
* `Theorem5` (pp. 18–19) in the form its proof supports for the state `L⁻¹|ψ_in⟩`: for `m = p` and `δ ≤ 1/2`,
  `P_meas ≥ 1/(18g² + 4h²‖b‖²/‖x_T‖²)` (R11; the printed `1/(18g²)` uses (4.22)'s norm and is not claimed).
* `Theorem7Correct` (Theorem 7's proof, Eqs. (6.7)–(6.11)): for `2δ ≤ ε`, the post-selected state `y_m/‖y_m‖` is
  `ε`-close to `x_T/‖x_T‖`.

Not claimed (`ITEM.md`, R12–R14): Theorem 6 and Theorem 7's query and gate counts, Lemma 14, Lemmas 1–3 and
Theorem 1 (cited), §3, §7 (Theorem 8).
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

/-- **Kro22 Lemma 9** (p. 14): for `‖Ah‖ ≤ 1` and `me²/(k+1)! ≤ 1`,
`‖(L₀ − L₀′)L₀⁻¹‖ ≤ (e − 1)me²/(k+1)!`, with `L₀ = exp(Ah)^m = exp(AT)` and `L₀′ = T_k(Ah)^m`. -/
def Lemma9 : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ),
    0 ≤ h → ‖(h : ℂ) • A‖ ≤ 1 → m * Real.exp 2 / (k + 1)! ≤ 1 →
      ‖(NormedSpace.exp (((m * h : ℝ) : ℂ) • A) - tayT k ((h : ℂ) • A) ^ m) *
          NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A))‖ ≤
        (Real.exp 1 - 1) * m * Real.exp 2 / (k + 1)!

/-- **Kro22 Lemma 10** (pp. 14–15): for `‖Ah‖ ≤ 1` and `me²/(k+1)! ≤ 1`, `‖(L₁ − L₁′)L₀⁻¹‖ ≤ mTe⁵/(k+1)!`, with
`L₁ = T Σ_j (AT)^j/(j+1)!` (item ODETAYLORLS's `phiInt A T`) and `L₁′ = h Σ_{j=0}^{m−1} T_k(Ah)^j S_k(Ah)`
(Eqs. (5.7)–(5.8)). -/
def Lemma10 : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ),
    0 ≤ h → ‖(h : ℂ) • A‖ ≤ 1 → m * Real.exp 2 / (k + 1)! ≤ 1 →
      ‖(phiInt A (m * h) -
            (h : ℂ) • ∑ j ∈ Finset.range m, tayT k ((h : ℂ) • A) ^ j * tayS k ((h : ℂ) • A)) *
          NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A))‖ ≤
        m * (m * h) * Real.exp 5 / (k + 1)!

/-- **Kro22 Theorem 3** (p. 16): for `‖Ah‖ ≤ 1`, `0 < δ ≤ e` (R7), `x_T ≠ 0` and
`(k+1)! ≥ (me³/δ)(1 + Te²‖b‖/‖x_T‖)`, the truncated Taylor iterate satisfies `‖x_T − y_m‖ ≤ δ‖x_T‖`. -/
def Theorem3 : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) (δ : ℝ) (x0 b : EuclideanSpace ℂ (Fin N)),
    0 ≤ h → ‖(h : ℂ) • A‖ ≤ 1 → 0 < δ → δ ≤ Real.exp 1 → odeSol A x0 b (m * h) ≠ 0 →
    m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * ‖b‖ / ‖odeSol A x0 b (m * h)‖) ≤ (k + 1)! →
      ‖odeSol A x0 b (m * h) - ySeq A h k x0 b m‖ ≤ δ * ‖odeSol A x0 b (m * h)‖

/-- **The linear system** (Kro22 §4, Eqs. (4.8)–(4.22), readings (c) and (f)): for `k, p ≥ 1`, `L = I − N` is
invertible and `L` maps `solState` to `|ψ_in⟩`, so `L⁻¹|ψ_in⟩ = Σ_{i≤m} |i,0,y_i⟩ + Σ_{m<i<m+p} |i,0,y_m⟩ +
h Σ_{i<m} |i,1,b⟩`. -/
def LinearSystem : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m p k : ℕ) (x0 b : EuclideanSpace ℂ (Fin N)),
    1 ≤ k → 1 ≤ p →
      IsUnit (lMat m p k ((h : ℂ) • A)) ∧
        lMat m p k ((h : ℂ) • A) *ᵥ solState A h m p k x0 b = psiIn m p k h x0 b

/-- **Kro22 Theorem 4, in the form its proof supports** (pp. 17–18, R10): under the hypotheses of Theorem 3,
with `k, p ≥ 1`, `κ_L ≤ (1 + √(k+1)e)(1 + (m+p)√(k+1)eC(A)(1+δ))`, where `C(A) = sup_{t∈[0,T]} ‖exp(At)‖`. -/
def Theorem4 : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m p k : ℕ) (δ : ℝ) (x0 b : EuclideanSpace ℂ (Fin N)),
    0 ≤ h → ‖(h : ℂ) • A‖ ≤ 1 → 0 < δ → δ ≤ Real.exp 1 → 1 ≤ k → 1 ≤ p →
    odeSol A x0 b (m * h) ≠ 0 →
    m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * ‖b‖ / ‖odeSol A x0 b (m * h)‖) ≤ (k + 1)! →
      condNum (lMat m p k ((h : ℂ) • A)) ≤
        (1 + Real.sqrt (k + 1) * Real.exp 1) *
          (1 + (m + p) * Real.sqrt (k + 1) * Real.exp 1 * expSup A (m * h) * (1 + δ))

/-- **Kro22 Theorem 4 as printed** (Eq. (5.64)): `κ_L ≤ (m+p)C(A)(1+δ)e(1+e)`. Not claimed; `Main` refutes it. -/
def Theorem4Printed : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m p k : ℕ) (δ : ℝ) (x0 b : EuclideanSpace ℂ (Fin N)),
    0 ≤ h → ‖(h : ℂ) • A‖ ≤ 1 → 0 < δ → δ ≤ Real.exp 1 → 1 ≤ k → 1 ≤ p →
    odeSol A x0 b (m * h) ≠ 0 →
    m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * ‖b‖ / ‖odeSol A x0 b (m * h)‖) ≤ (k + 1)! →
      condNum (lMat m p k ((h : ℂ) • A)) ≤
        (m + p) * expSup A (m * h) * (1 + δ) * Real.exp 1 * (1 + Real.exp 1)

/-- **The bound at the end of Theorem 4's proof** (Eq. (5.76)): `κ_L = O((m+p)C(A)√k(1+δ))`, with one constant
`c` for all parameters. Not claimed; `Main` refutes it. -/
def Theorem4PrintedBigO : Prop :=
  ∃ c : ℝ, ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m p k : ℕ) (δ : ℝ)
    (x0 b : EuclideanSpace ℂ (Fin N)),
    0 ≤ h → ‖(h : ℂ) • A‖ ≤ 1 → 0 < δ → δ ≤ Real.exp 1 → 1 ≤ k → 1 ≤ p →
    odeSol A x0 b (m * h) ≠ 0 →
    m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * ‖b‖ / ‖odeSol A x0 b (m * h)‖) ≤ (k + 1)! →
      condNum (lMat m p k ((h : ℂ) • A)) ≤ c * ((m + p) * expSup A (m * h) * Real.sqrt k * (1 + δ))

/-- **Kro22 Theorem 5, in the form its proof supports** (pp. 18–19, R11): under the hypotheses of Theorem 3, with
`m = p ≥ 1`, `k ≥ 1` and `δ ≤ 1/2`, measuring the time register of `L⁻¹|ψ_in⟩` gives an outcome in
`{m, …, 2m−1}` with probability at least `1/(18g² + 4h²‖b‖²/‖x_T‖²)`, where `g = max_{t∈[0,T]} ‖x(t)‖/‖x_T‖`. -/
def Theorem5 : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) (δ : ℝ) (x0 b : EuclideanSpace ℂ (Fin N)),
    0 ≤ h → ‖(h : ℂ) • A‖ ≤ 1 → 0 < δ → δ ≤ 1 / 2 → 1 ≤ k → 1 ≤ m → odeSol A x0 b (m * h) ≠ 0 →
    m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * ‖b‖ / ‖odeSol A x0 b (m * h)‖) ≤ (k + 1)! →
      1 / (18 * gRatio A x0 b (m * h) ^ 2 + 4 * h ^ 2 * ‖b‖ ^ 2 / ‖odeSol A x0 b (m * h)‖ ^ 2) ≤
        succProb m m ((lMat m m k ((h : ℂ) • A))⁻¹ *ᵥ psiIn m m k h x0 b)

/-- **The correctness part of Kro22 Theorem 7** (its proof, Eqs. (6.7)–(6.11)): under the hypotheses of Theorem 3
with `2δ ≤ ε`, the post-selected state `y_m/‖y_m‖` is within `ε` of the normalized solution `x_T/‖x_T‖`. -/
def Theorem7Correct : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) (δ ε : ℝ) (x0 b : EuclideanSpace ℂ (Fin N)),
    0 ≤ h → ‖(h : ℂ) • A‖ ≤ 1 → 0 < δ → δ ≤ Real.exp 1 → 2 * δ ≤ ε → odeSol A x0 b (m * h) ≠ 0 →
    m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * ‖b‖ / ‖odeSol A x0 b (m * h)‖) ≤ (k + 1)! →
      ‖((‖ySeq A h k x0 b m‖⁻¹ : ℝ) : ℂ) • ySeq A h k x0 b m -
          ((‖odeSol A x0 b (m * h)‖⁻¹ : ℝ) : ℂ) • odeSol A x0 b (m * h)‖ ≤ ε

/-- **The statement of item `KROVIODE`**: Kro22 Lemmas 9–10, Theorem 3, the linear system, Theorems 4–5 in the form
their proofs support, and the correctness part of Theorem 7. -/
def Statement : Prop :=
  Lemma9 ∧ Lemma10 ∧ Theorem3 ∧ LinearSystem ∧ Theorem4 ∧ Theorem5 ∧ Theorem7Correct

end QCertBench.KROVIODE
