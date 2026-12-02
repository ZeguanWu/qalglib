import QCertBench.FOURIER1X.Defs

/-!
# FOURIER1X: statement

`CKS` (arXiv:1511.02306v2) §3: the integral representation (19)–(20), Lemma 12, Lemma 13, Lemma 11, and for the same
`h` the evolution times and the coefficient sum (29) of Theorem 3's proof. This file states; it proves nothing.
`QCertBench.FOURIER1X.Main` states `statement : Statement`.

Reading choices (`ITEM.md`, R1–R11; auto-approved 2026-11-14, owner check pending; scope option A settled with the
coordinating session before freezing):
* `κ ≥ 1` and `0 < ε < 1/2` (Corollary 10's range; then `log(κ/ε) > log 2 > 0`) (R3);
* the orders `Θ(·)` of Lemmas 11–12 (issue CKS-2) as one constant `C > 0` chosen before `κ` and `ε`, two-sided:
  `f/C ≤ q ≤ C f`; the parameters exist for each `κ, ε` ("for some fixed J = Θ(…)") (R4);
* "`ε`-close on `D_κ`" as on p. 9: `|f(x) − g(x)| ≤ ε` for every `x ∈ D_κ` (R2);
* (20) as an iterated integral, `z` over `ℝ` inside and `y` over `(0, ∞)` outside (R6);
* Lemma 13 with both series summable (R7);
* the times `t = y_jz_k` and the coefficient sum `α` as upper bounds; `α`'s lower bound in (29) is not claimed
  (rule 5: the "≈" of (30) has no proof) (R8).
-/

namespace QCertBench.FOURIER1X

open QCertBench.APPROXINV

noncomputable section

/-- **`CKS` (19)–(20)** (p. 10–11): `f(y) = ye^{−y²/2} = (i/√(2π)) ∫ dz z e^{−z²/2} e^{−iyz}` for every real `y`, and
`1/x = (i/√(2π)) ∫_0^∞ dy ∫_{−∞}^{∞} dz z e^{−z²/2} e^{−ixyz}` for every real `x ≠ 0` (R6). -/
def IntegralRep : Prop :=
  (∀ y : ℝ, ((y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) =
      Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ z : ℝ, (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((y * z : ℝ) : ℂ))) ∧
  ∀ x : ℝ, x ≠ 0 →
    ((x⁻¹ : ℝ) : ℂ) =
      Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ y in Set.Ioi (0 : ℝ), ∫ z : ℝ,
          (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((x * y * z : ℝ) : ℂ))

/-- **`CKS` Lemma 12** (p. 11) (R3, R4): there is a constant `C` such that for `κ ≥ 1` and `0 < ε < 1/2` some
`y_J = Θ(κ√log(κ/ε))` and `z_K = Θ(√log(κ/ε))` make `g` (21) `ε`-close to `1/x` on `D_κ`. -/
def Lemma12 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ κ ε : ℝ, 1 ≤ κ → 0 < ε → ε < 1 / 2 →
    ∃ yJ zK : ℝ, 0 < yJ ∧ 0 < zK ∧
      yJ ≤ C * (κ * Real.sqrt (Real.log (κ / ε))) ∧ κ * Real.sqrt (Real.log (κ / ε)) ≤ C * yJ ∧
      zK ≤ C * Real.sqrt (Real.log (κ / ε)) ∧ Real.sqrt (Real.log (κ / ε)) ≤ C * zK ∧
      ∀ x ∈ domainD κ, ‖gFun yJ zK x - ((x⁻¹ : ℝ) : ℂ)‖ ≤ ε

/-- **`CKS` Lemma 13** (32) (p. 12) (R7): for `ω ∈ ℝ` and `Δ_z > 0`, with `z_k = kΔ_z`, both series converge and
`Σ_k e^{−(ω+2πk/Δ_z)²/2} = (1/√(2π)) Σ_k Δ_z e^{−z_k²/2} e^{−iωz_k}`. -/
def Lemma13 : Prop :=
  ∀ ω Δz : ℝ, 0 < Δz →
    Summable (fun k : ℤ => Real.exp (-(ω + 2 * Real.pi * k / Δz) ^ 2 / 2)) ∧
    Summable (fun k : ℤ => (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) *
        Complex.exp (-Complex.I * ((ω * gridZ Δz k : ℝ) : ℂ))) ∧
    ((∑' k : ℤ, Real.exp (-(ω + 2 * Real.pi * k / Δz) ^ 2 / 2) : ℝ) : ℂ) =
      1 / (Real.sqrt (2 * Real.pi) : ℂ) *
        ∑' k : ℤ, (Δz : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) *
          Complex.exp (-Complex.I * ((ω * gridZ Δz k : ℝ) : ℂ))

/-- The orders of Lemma 11 (R4): `J = Θ((κ/ε) log(κ/ε))`, `K = Θ(κ log(κ/ε))`, `Δ_y = Θ(ε/√log(κ/ε))` and
`Δ_z = Θ((κ√log(κ/ε))⁻¹)`, each two-sided with the constant `C`. -/
def Orders11 (C κ ε : ℝ) (J K : ℕ) (Δy Δz : ℝ) : Prop :=
  (J : ℝ) ≤ C * (κ / ε * Real.log (κ / ε)) ∧ κ / ε * Real.log (κ / ε) ≤ C * J ∧
  (K : ℝ) ≤ C * (κ * Real.log (κ / ε)) ∧ κ * Real.log (κ / ε) ≤ C * K ∧
  Δy ≤ C * (ε / Real.sqrt (Real.log (κ / ε))) ∧ ε / Real.sqrt (Real.log (κ / ε)) ≤ C * Δy ∧
  Δz ≤ C * (κ * Real.sqrt (Real.log (κ / ε)))⁻¹ ∧ (κ * Real.sqrt (Real.log (κ / ε)))⁻¹ ≤ C * Δz

/-- **`CKS` Lemma 11** (p. 10) (R3–R5): there is a constant `C` such that for `κ ≥ 1` and `0 < ε < 1/2` some
`J, K ≥ 1` and `Δ_y, Δ_z > 0` with the orders of `Orders11` make `h` (18) `ε`-close to `1/x` on `D_κ`. -/
def Lemma11 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ κ ε : ℝ, 1 ≤ κ → 0 < ε → ε < 1 / 2 →
    ∃ (J K : ℕ) (Δy Δz : ℝ), 0 < J ∧ 0 < K ∧ 0 < Δy ∧ 0 < Δz ∧ Orders11 C κ ε J K Δy Δz ∧
      ∀ x ∈ domainD κ, ‖hFun J K Δy Δz x - ((x⁻¹ : ℝ) : ℂ)‖ ≤ ε

/-- **Lemma 11 with the terms of `h`** (the block statement; Theorem 3's proof, (29)–(31), p. 12) (R8): with the same
`J, K, Δ_y, Δ_z`, every term of `h` is a multiple of `e^{−ixt}` with `t = y_jz_k`, `|t| ≤ Cκ log(κ/ε)`, and the
coefficient sum is `α ≤ Cκ√log(κ/ε)`. -/
def Lemma11Terms : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ κ ε : ℝ, 1 ≤ κ → 0 < ε → ε < 1 / 2 →
    ∃ (J K : ℕ) (Δy Δz : ℝ), 0 < J ∧ 0 < K ∧ 0 < Δy ∧ 0 < Δz ∧ Orders11 C κ ε J K Δy Δz ∧
      (∀ x ∈ domainD κ, ‖hFun J K Δy Δz x - ((x⁻¹ : ℝ) : ℂ)‖ ≤ ε) ∧
      (∀ j ∈ Finset.range J, ∀ k ∈ Finset.Icc (-(K : ℤ)) K,
        |gridY Δy j * gridZ Δz k| ≤ C * (κ * Real.log (κ / ε))) ∧
      coeffSum J K Δy Δz ≤ C * (κ * Real.sqrt (Real.log (κ / ε)))

/-- **The statement of item FOURIER1X.** -/
def Statement : Prop :=
  IntegralRep ∧ Lemma12 ∧ Lemma13 ∧ Lemma11 ∧ Lemma11Terms

end

end QCertBench.FOURIER1X
