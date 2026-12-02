import Mathlib

/-!
# DISCADIAB: the discrete adiabatic theorem with explicit gap dependence (statement)

Item `DISCADIAB` (`items/DISCADIAB/ITEM.md`), library block `discadiab`, which uses `opnorm`
(Mathlib) and, optionally, `adiabatic` (accepted; not used). This file states; it proves nothing.
`QCertBench.DISCADIAB.Main` proves `statement : Statement ι`.

## Source

**CAS22** (P. C. S. Costa, D. An, Y. R. Sanders, Y. Su, R. Babbush, D. W. Berry, arXiv:2111.08152v1),
checked on renders of PDF pp. 4–18 and 31–40:
* Definition 1 (p. 5): `D⁽ᵏ⁾W_T(s) := D⁽ᵏ⁻¹⁾W_T(s + 1/T) − D⁽ᵏ⁻¹⁾W_T(s)`,
  `D⁽¹⁾W_T(s) := W_T(s + 1/T) − W_T(s)`, and `c_k(s)` with `‖D⁽ᵏ⁾W_T(s)‖ ≤ c_k(s)/T^k` (9);
  `ĉ_k(s) = max_{s' ∈ {s−1/T, s, s+1/T} ∩ [0, 1−k/T]} c_k(s')` (10).
* Definition 2 (p. 5): "`Δ_k(s)` is defined to be the minimum angular distance between arcs `σ_P^(k)`
  and `σ_Q^(k)`, which satisfy `σ_P^(k) ⊇ ⋃_{l=0}^k σ_P(s + l/T)`, `σ_Q^(k) ⊇ ⋃_{l=0}^k σ_Q(s + l/T)`"
  (12); `Δ(s) = Δ₂(s)` for `0 ≤ s ≤ 1 − 2/T`, `Δ₁(s)` at `s = 1 − 1/T`, `Δ₀(s)` at `s = 1` (13);
  `Δ̌(s) = min_{s' ∈ {s−1/T, s, s+1/T} ∩ [0,1]} Δ(s')` (14).
* §III.A (p. 7): `S_T(s, s') := P_T(s)P_T(s') + Q_T(s)Q_T(s')` (21),
  `v_T(s, s') := √(S_T S_T†)` (22), `V_T(s, s') := v_T(s, s')⁻¹ S_T(s, s')` (23), with
  `V_T(s) = V_T(s + 1/T, s)`; `W_T^A(s) := V_T(s)W_T(s)` (24), `U_T^A(s + 1/T) := W_T^A(s)U_T^A(s)`
  (25), `U_T^A(0) := I` (26).
* Proposition 4 (p. 8): "`W_T^A(s)` and `U_T^A(s)` are unitary, and `U_T^A(s)P_T(0) =
  P_T(s)U_T^A(s)`" (30) (the other identities (31)–(35) are not stated here).
* **Theorem 15** (p. 14): "Let `U_T(s) = ∏_{l=0}^{sT−1} W_T(l/T)` for `s ∈ ℤ/T` be a product of
  unitary operators `W_T(l/T)` as per Eq. (2), and let `U_T^A(s)` be the corresponding ideal
  adiabatic evolution … Suppose further that the operators `W_T(s)` satisfy
  `‖D⁽ᵏ⁾W_T(s)‖ ≤ c_k(s)/T^k` for `k = 1, 2`, as per Definition 1, we consider the gaps `Δ_k(s)` as
  defined in Definition 2, and `T ≥ max_{s∈[0,1]}(2c₁(s)/Δ₁(s))`. Then for any time `s`, we have"
  the bound (80), with `𝒟₁, 𝒟₂, 𝒟₃` (81) and `𝒢_{T,1}, …, 𝒢_{T,4}` (82)–(85).
* **Theorem 3** (p. 6): "Suppose that the operators `W_T(s)` satisfy `‖D⁽ᵏ⁾W_T(s)‖ ≤ c_k(s)/T^k`
  for `k = 1, 2`, as per Eq. (9), and `T ≥ max_{s∈[0,1]}(4ĉ₁(s)/Δ̌(s))`. Then for any time `s`,
  s.t., `sT ∈ ℕ`," the bound (15).

## What is stated (each point is a reading choice in `ITEM.md`)

* `Theorem15`: the bound (80) for `s = m/T`, `1 ≤ m ≤ T`, as printed.
* `Theorem3`: the bound (15) for `s = m/T`, `0 ≤ m ≤ T`, as printed.
* `Proposition4`: `U_T^A(m/T)` is unitary and `U_T^A(m/T) P_T(0) = P_T(m/T) U_T^A(m/T)` (30),
  under the hypotheses of `Theorem15`.

## Modeling choices

* The walk operators are unitary matrices on `ℂ^ι`, `ι` finite (R1); `‖·‖` is the `L²` operator
  (spectral) norm, CAS22's norm in (5). Not the general operator statement.
* Discrete time `s = n/T` is the step index `n : ℕ`, `T : ℕ` positive; `W n` is `W_T(n/T)` for
  `n ≤ T`, and `c_k`, `Δ_k` are functions of the step index (R2). Hypotheses are imposed exactly
  where the source's objects are defined (`n + k ≤ T`).
* `U_T(m/T) = W(m−1) ⋯ W(0)`, later steps on the left: `evolution`, Theorem 15's product read with
  (25) and (86) (R3).
* `σ_P(n)` is a given set `σP n ⊆ ℂ`; `P_T(n/T)` is the spectral projection of `W n` onto its
  eigenvalues in it, `cfc 1_{σP n} (W n)` (R4); `Q = 1 − P`.
* Definition 2's arcs are read as closed arcs of angles `[θ₁ + δ, θ₂ − δ]` (for `σ_P`) and
  `[θ₂ + δ, θ₁ + 2π − δ]` (for `σ_Q`), `δ = Δ/2`, between two rays at angles `θ₁ < θ₂`, both arcs
  nonempty (`Separates`, R5). Their minimum angular distance is `Δ`.
* `U_T^A` is (21)–(26) literally (`adiabaticEvolution`, R6); `√` is the continuous functional
  calculus and `⁻¹` the matrix inverse.
* `T ≥ max 2c₁/Δ₁` is read strictly, `2c₁(n) < TΔ₁(n)` (R8): at equality `𝒟₁` and `𝒟₂` are
  infinite in (80).
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The walk and the two evolutions -/

/-- `U_T(m/T) = ∏_{l=0}^{m−1} W_T(l/T)`, later steps on the left: `U(0) = 1`,
`U((m+1)/T) = W(m/T) U(m/T)` (CAS22 Thm 15 with (25), (86); `ITEM.md` R3). -/
def evolution (W : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | m + 1 => W m * evolution W m

/-- The spectral projection of `W` onto its eigenvalues in `S`: `cfc 1_S W`. For a unitary (so
normal) matrix this is the sum of the orthogonal eigenprojections of the eigenvalues in `S`
(CAS22 §II.B: `P_T(s)` projects onto `σ_P(s)`; `ITEM.md` R4). -/
noncomputable def specProj (S : Set ℂ) (W : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (S.indicator fun _ => (1 : ℂ)) W

/-- CAS22 (21): `S_T(s', s) = P_T(s')P_T(s) + Q_T(s')Q_T(s)`, with `Q = 1 − P`. Here `P = P_T(s)`
and `P' = P_T(s')`. -/
def overlap (P P' : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  P' * P + (1 - P') * (1 - P)

/-- CAS22 (22)–(23): `V_T(s', s) = v⁻¹ S` with `v = √(S S†)`, `S = S_T(s', s)`. -/
noncomputable def katoRot (P P' : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (cfc Real.sqrt (overlap P P' * star (overlap P P')))⁻¹ * overlap P P'

/-- `P_T(n/T)` for the walk `W` and the spectral split `σP`. -/
noncomputable def proj (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  specProj (σP n) (W n)

/-- CAS22 (24)–(26): `W_T^A(s) = V_T(s)W_T(s)` with `V_T(s) = V_T(s + 1/T, s)`, and
`U_T^A(s + 1/T) = W_T^A(s)U_T^A(s)`, `U_T^A(0) = I`. -/
noncomputable def adiabaticEvolution (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) :
    ℕ → Matrix ι ι ℂ
  | 0 => 1
  | m + 1 => (katoRot (proj W σP m) (proj W σP (m + 1)) * W m) * adiabaticEvolution W σP m

/-! ### Gaps -/

/-- Definition 2's arcs (`ITEM.md` R5): two rays at angles `θ₁ < θ₂` (through the two gaps) and
`δ = Δ/2`. Every eigenvalue of `W` in `σP` is `e^{iφ}` with `φ ∈ [θ₁ + δ, θ₂ − δ]` (the arc
`σ_P`), every other eigenvalue is `e^{iφ}` with `φ ∈ [θ₂ + δ, θ₁ + 2π − δ]` (the arc `σ_Q`), and
both arcs are nonempty. The minimum angular distance between the two arcs is then `2δ`. -/
def Separates (θ₁ θ₂ δ : ℝ) (σP : Set ℂ) (W : Matrix ι ι ℂ) : Prop :=
  θ₁ + δ ≤ θ₂ - δ ∧ θ₂ + δ ≤ θ₁ + 2 * Real.pi - δ ∧
    ∀ z ∈ spectrum ℂ W,
      (z ∈ σP → ∃ φ ∈ Set.Icc (θ₁ + δ) (θ₂ - δ), z = Complex.exp (φ * Complex.I)) ∧
      (z ∉ σP → ∃ φ ∈ Set.Icc (θ₂ + δ) (θ₁ + 2 * Real.pi - δ), z = Complex.exp (φ * Complex.I))

/-- `Δ` is a multistep gap of order `k` at step `n` (Definition 2): one pair of arcs, at angular
distance `Δ`, separates the spectra of `W(n), …, W(n + k)`. -/
def IsGap (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (k n : ℕ) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∃ θ₁ θ₂ : ℝ, ∀ l ≤ k, Separates θ₁ θ₂ (Δ / 2) (σP (n + l)) (W (n + l))

/-! ### Theorem 15 -/

/-- CAS22 (81): `𝒟₁(z) = 1/√(1 − z²)`. -/
noncomputable def D₁ (z : ℝ) : ℝ := 1 / √(1 - z ^ 2)

/-- CAS22 (81): `𝒟₂(z) = √((1 + z)/(1 − z)) − 1`. -/
noncomputable def D₂ (z : ℝ) : ℝ := √((1 + z) / (1 - z)) - 1

/-- CAS22 (81): `𝒟₃(z) = z/(1 − z²)^{3/2}`. -/
noncomputable def D₃ (z : ℝ) : ℝ := z / (1 - z ^ 2) ^ ((3 : ℝ) / 2)

section Bound15

variable (T : ℕ) (c₁ c₂ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ)

/-- `2c₁(n/T)/(TΔ₁(n/T))`, the argument of every `𝒟_k` in (80)–(85). `Δ k n` is `Δ_k(n/T)`. -/
noncomputable def zArg (n : ℕ) : ℝ := 2 * c₁ n / (T * Δ 1 n)

/-- CAS22 (82): `𝒢_{T,1}(s) = (c₁(s)² + c₁(s)c₁(s+1/T))/(π(1 − cos(Δ₂(s)/2))) + 2c₂(s)/Δ₂(s)`. -/
noncomputable def G₁ (n : ℕ) : ℝ :=
  (c₁ n ^ 2 + c₁ n * c₁ (n + 1)) / (Real.pi * (1 - Real.cos (Δ 2 n / 2))) + 2 * c₂ n / Δ 2 n

/-- CAS22 (83): `𝒢_{T,2}(s) = 𝒢_{T,1}(s) 𝒟₃(max(2c₁(s+1/T)/(TΔ₁(s+1/T)), 2c₁(s)/(TΔ₁(s))))`. -/
noncomputable def G₂ (n : ℕ) : ℝ :=
  G₁ c₁ c₂ Δ n * D₃ (max (zArg T c₁ Δ (n + 1)) (zArg T c₁ Δ n))

/-- CAS22 (84): `𝒢_{T,3}(s) = 𝒢_{T,2}(s)(1 + 2c₁(s)/(TΔ₁(s)))
+ 𝒟₁(2c₁(s)/(TΔ₁(s)))(𝒢_{T,1}(s) + 8c₁(s)²/Δ₁(s)²)`. -/
noncomputable def G₃ (n : ℕ) : ℝ :=
  G₂ T c₁ c₂ Δ n * (1 + zArg T c₁ Δ n) +
    D₁ (zArg T c₁ Δ n) * (G₁ c₁ c₂ Δ n + 8 * c₁ n ^ 2 / Δ 1 n ^ 2)

/-- CAS22 (85): `𝒢_{T,4}(s) = 𝒢_{T,3}(s)/T + c₁(s)`. -/
noncomputable def G₄ (n : ℕ) : ℝ := G₃ T c₁ c₂ Δ n / T + c₁ n

/-- The right-hand side of CAS22 (80) at `s = m/T`, term by term in the printed order; `n₋ = n − 1`,
`n₊ = n + 1`, and `∑_{n=1}^{sT−1}` is `∑ n ∈ Ico 1 m`. -/
noncomputable def bound15 (m : ℕ) : ℝ :=
  4 / Δ 0 1 * D₂ (zArg T c₁ Δ 0) + 4 / Δ 0 m * D₂ (zArg T c₁ Δ (m - 1)) +
    2 * D₂ (zArg T c₁ Δ (m - 1)) +
  ∑ n ∈ Ico 1 m, 4 * (1 / Δ 0 (n + 1) + 2 / Δ 0 n) * D₂ (zArg T c₁ Δ n) *
    D₂ (zArg T c₁ Δ (n - 1)) +
  ∑ n ∈ Ico 1 m, 4 * G₃ T c₁ c₂ Δ (n - 1) / ((T : ℝ) ^ 2 * Δ 1 n) +
  ∑ n ∈ Ico 1 m, 4 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ 1 n / 2))) *
    D₂ (zArg T c₁ Δ (n - 1)) +
  ∑ n ∈ Ico 1 m, 4 * G₄ T c₁ c₂ Δ (n - 1) / (T * Δ 0 n) * D₂ (zArg T c₁ Δ (n - 1)) +
  ∑ n ∈ range m, 24 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ 1 n ^ 2) +
  ∑ n ∈ range m, 4 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ 1 n ^ 2) * (1 - zArg T c₁ Δ n)⁻¹

end Bound15

/-- The hypotheses of CAS22 Theorem 15 at a fixed `T` (`ITEM.md` R2, R5, R7, R8). `Δ k n` is
`Δ_k(n/T)` for `k = 0, 1, 2`. -/
structure Hyp15 (T : ℕ) (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (c₁ c₂ : ℕ → ℝ)
    (Δ : ℕ → ℕ → ℝ) : Prop where
  T_pos : 0 < T
  /-- the walk operators are unitary -/
  unitary : ∀ n ≤ T, W n ∈ unitary (Matrix ι ι ℂ)
  /-- (9) with `k = 1` -/
  diff₁ : ∀ n, n + 1 ≤ T → ‖W (n + 1) - W n‖ ≤ c₁ n / T
  /-- (9) with `k = 2`: `D⁽²⁾W(s) = DW(s + 1/T) − DW(s)` -/
  diff₂ : ∀ n, n + 2 ≤ T → ‖(W (n + 2) - W (n + 1)) - (W (n + 1) - W n)‖ ≤ c₂ n / (T : ℝ) ^ 2
  /-- Definition 2 for `k = 0, 1, 2` -/
  gap : ∀ k ≤ 2, ∀ n, n + k ≤ T → IsGap W σP k n (Δ k n)
  /-- `T ≥ max_s 2c₁(s)/Δ₁(s)`, read strictly (R8) -/
  large : ∀ n, n + 1 ≤ T → 2 * c₁ n < T * Δ 1 n

/-- **CAS22 Theorem 15** (the first discrete adiabatic theorem), at every step `1 ≤ m ≤ T`. -/
def Theorem15 (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (T : ℕ) (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (c₁ c₂ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ),
    Hyp15 T W σP c₁ c₂ Δ → ∀ m, 1 ≤ m → m ≤ T →
      ‖evolution W m - adiabaticEvolution W σP m‖ ≤ bound15 T c₁ c₂ Δ m

/-- **CAS22 Proposition 4**, the part used to read `U_T^A` as the ideal adiabatic evolution:
`U_T^A(m/T)` is unitary and `U_T^A(m/T)P_T(0) = P_T(m/T)U_T^A(m/T)` (30), under the hypotheses of
Theorem 15. -/
def Proposition4 (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (T : ℕ) (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (c₁ c₂ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ),
    Hyp15 T W σP c₁ c₂ Δ → ∀ m ≤ T,
      adiabaticEvolution W σP m ∈ unitary (Matrix ι ι ℂ) ∧
        adiabaticEvolution W σP m * proj W σP 0 = proj W σP m * adiabaticEvolution W σP m

/-! ### Theorem 3 -/

/-- CAS22 (10): `ĉ_k(n/T) = max c_k(n'/T)` over `n' ∈ {n − 1, n, n + 1}` with `0 ≤ n' ≤ T − k`. -/
noncomputable def hatc (T k : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup (c '' {j | n ≤ j + 1 ∧ j ≤ n + 1 ∧ j + k ≤ T})

/-- CAS22 (14): `Δ̌(n/T) = min Δ(n'/T)` over `n' ∈ {n − 1, n, n + 1}` with `0 ≤ n' ≤ T`. -/
noncomputable def checkΔ (T : ℕ) (Δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (Δ '' {j | n ≤ j + 1 ∧ j ≤ n + 1 ∧ j ≤ T})

/-- The right-hand side of CAS22 (15) at `s = m/T`, in the printed order. -/
noncomputable def bound3 (T : ℕ) (c₁ c₂ Δ : ℕ → ℝ) (m : ℕ) : ℝ :=
  12 * hatc T 1 c₁ 0 / (T * checkΔ T Δ 0 ^ 2) + 12 * hatc T 1 c₁ m / (T * checkΔ T Δ m ^ 2) +
    6 * hatc T 1 c₁ m / (T * checkΔ T Δ m) +
  305 * ∑ n ∈ Ico 1 m, hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 3) +
  44 * ∑ n ∈ range m, hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2) +
  32 * ∑ n ∈ Ico 1 m, hatc T 2 c₂ n / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2)

/-- The hypotheses of CAS22 Theorem 3 at a fixed `T`. `Δ n` is `Δ(n/T)` of (13): the gap of order
`min(2, T − n)` at step `n` (`ITEM.md` R10). -/
structure Hyp3 (T : ℕ) (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (c₁ c₂ : ℕ → ℝ) (Δ : ℕ → ℝ) :
    Prop where
  T_pos : 0 < T
  unitary : ∀ n ≤ T, W n ∈ unitary (Matrix ι ι ℂ)
  diff₁ : ∀ n, n + 1 ≤ T → ‖W (n + 1) - W n‖ ≤ c₁ n / T
  diff₂ : ∀ n, n + 2 ≤ T → ‖(W (n + 2) - W (n + 1)) - (W (n + 1) - W n)‖ ≤ c₂ n / (T : ℝ) ^ 2
  /-- (13): `Δ(n/T)` is `Δ₂`, `Δ₁` or `Δ₀` at step `n`, as `n ≤ T − 2`, `n = T − 1` or `n = T` -/
  gap : ∀ n ≤ T, IsGap W σP (min 2 (T - n)) n (Δ n)
  /-- `T ≥ max_{s ∈ [0,1]} 4ĉ₁(s)/Δ̌(s)` -/
  large : ∀ n ≤ T, 4 * hatc T 1 c₁ n ≤ T * checkΔ T Δ n

/-- **CAS22 Theorem 3** (the second discrete adiabatic theorem), at every step `0 ≤ m ≤ T`. -/
def Theorem3 (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (T : ℕ) (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (c₁ c₂ Δ : ℕ → ℝ),
    Hyp3 T W σP c₁ c₂ Δ → ∀ m ≤ T,
      ‖evolution W m - adiabaticEvolution W σP m‖ ≤ bound3 T c₁ c₂ Δ m

/-- Everything item `DISCADIAB` proves. -/
def Statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  Theorem15 ι ∧ Theorem3 ι ∧ Proposition4 ι

end QCertBench.DISCADIAB
