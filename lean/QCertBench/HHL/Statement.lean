import QCertBench.HHL.Model

/-!
# HHL: the statement (the exact-circuit core)

Frozen statement of item `HHL` (`items/HHL/ITEM.md`), library block `hhl`. The definitions are in
`QCertBench.HHL.Model`, also frozen.

**Source.** HHL (arXiv:0811.3171v3), App. A1–A2 (pp. 5–9) and the main text (p. 3).

**Claims.**
* `Filters`: facts about the defined (A3): continuity; `f = 1/(2κλ)`, `g = 0` for `λ ≥ 1/κ`; `f = 0`,
  `g = 1/2` for `λ ≤ 1/κ'`; `0 ≤ f, g`, `f² + g² ≤ 1`; `f² + g² = 1/4` for `λ < 1/κ` (Lemma 3's
  proof says `1/2`, refuted in `Sanity.lean`; HI4); `|h(λ)⟩` is a unit vector.
* `Lemma2`: **Lemma 2** with `c = π/2`, and its consequence `Re⟨h(λ₁)|h(λ₂)⟩ ≥ 1 − c²κ²(λ₁ − λ₂)²/2`
  used in the proof of (A4).
* `ExactStep`: **the exact step of the proof of (A4)**, for every Hermitian `A`, `T ≥ 2`, `t₀ > 0`
  and unit `|b⟩`: `|φ̃⟩ = Ũ|b⟩` and `|φ⟩ = U|b⟩` are unit vectors, `Pr(j, k) = |β_j|²|α_{k|j}|²` is a
  probability distribution, `⟨φ̃|φ⟩ = E_j E_k ⟨h(λ̃_k)|h(λ_j)⟩`, and so
  `‖|φ̃⟩ − |φ⟩‖² ≤ (π²κ²/4t₀²) E_{j,k}[δ²]`.
* `Postselect`: **(A7)–(A9)** and the QLSP link: the `{well, ill}` part of `U|b⟩` is
  `|0⟩(f(A)|b⟩|well⟩ + g(A)|b⟩|ill⟩)` with `p = ∑_j |β_j|²(f(λ_j)² + g(λ_j)²)`; for `|b⟩` in the
  well-conditioned subspace and `A` invertible, `f(A)|b⟩ = (1/2κ)A⁻¹|b⟩` and `g(A)|b⟩ = 0`; if also
  `λ_j ≤ 1` and `‖b‖ = 1`, then `p ≥ 1/(4κ²)` (the main text's `Ω(1/κ²)`) and the postselected
  state is QLSP's `solState A b`.

**Not claimed** (see `ITEM.md`): Theorem 1 (A4)–(A6) as `O(κ/t₀)` (false for Hermitian `A`: HI1,
HHL-2; its tail sum uses the tail off its proved range, HI9); Lemma 3 as printed (false, HHL-1;
refuted in `Sanity.lean`) and with it (A20)–(A22); `p̃`; the amplification (HI8); the run time
`Õ(κT_B + κ²s² log N/ε)` (cited [3], [14], [15]: HI7, HI6, HI8); the primitive errors after
postselection (HI10).
-/

namespace QCertBench.HHL

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- **The filters (A3)** (`κ' = 2κ`), as defined. -/
def Filters : Prop :=
  ∀ κ : ℝ, 0 < κ →
    Continuous (filterF κ) ∧ Continuous (filterG κ) ∧
    (∀ x, 1 / κ ≤ x → filterF κ x = 1 / (2 * κ * x) ∧ filterG κ x = 0) ∧
    (∀ x, x ≤ 1 / (2 * κ) → filterF κ x = 0 ∧ filterG κ x = 1 / 2) ∧
    (∀ x, 0 ≤ filterF κ x ∧ 0 ≤ filterG κ x ∧ filterF κ x ^ 2 + filterG κ x ^ 2 ≤ 1) ∧
    (∀ x, x < 1 / κ → filterF κ x ^ 2 + filterG κ x ^ 2 = 1 / 4) ∧
    (∀ x, ‖flagState κ x‖ = 1)

/-- **Lemma 2**: `‖|h(λ₁)⟩ − |h(λ₂)⟩‖ = √(2(1 − Re⟨h(λ₁)|h(λ₂)⟩)) ≤ cκ|λ₁ − λ₂|` with `c = π/2`,
and so `Re⟨h(λ₁)|h(λ₂)⟩ ≥ 1 − c²κ²(λ₁ − λ₂)²/2`. -/
def Lemma2 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ x y : ℝ,
    ‖flagState κ x - flagState κ y‖ =
        Real.sqrt (2 * (1 - (inner ℂ (flagState κ x) (flagState κ y)).re)) ∧
      ‖flagState κ x - flagState κ y‖ ≤ Real.pi / 2 * κ * |x - y| ∧
      1 - (Real.pi / 2) ^ 2 * κ ^ 2 * (x - y) ^ 2 / 2 ≤
        (inner ℂ (flagState κ x) (flagState κ y)).re

/-- **The exact step of the proof of (A4)** (p. 8), for `Ũ` with exact steps 1, 2, 4 and every
Hermitian `A`. -/
def ExactStep : Prop :=
  ∀ (n : ℕ) (A : Op n) (hA : A.IsHermitian) (κ : ℝ), 0 < κ → ∀ T : ℕ, 2 ≤ T →
    ∀ t₀ : ℝ, 0 < t₀ → ∀ (V : Matrix (Fin T) (Fin T) ℂ) (R : Fin T → Matrix Flag Flag ℂ),
      IsClockPrep T V → IsFlagRot κ t₀ T R → ∀ b : State n, ‖b‖ = 1 →
        ‖actual hA T t₀ V R b‖ = 1 ∧ ‖ideal hA κ T b‖ = 1 ∧
        (∀ j k, 0 ≤ prob hA T t₀ b j k) ∧ ∑ j, ∑ k, prob hA T t₀ b j k = 1 ∧
        inner ℂ (actual hA T t₀ V R b) (ideal hA κ T b) =
          ∑ j, ∑ k, (prob hA T t₀ b j k : ℂ) *
            inner ℂ (flagState κ (lamTilde t₀ k)) (flagState κ (hA.eigenvalues j)) ∧
        ‖actual hA T t₀ V R b - ideal hA κ T b‖ ^ 2 ≤
          Real.pi ^ 2 * κ ^ 2 / (4 * t₀ ^ 2) *
            ∑ j, ∑ k, prob hA T t₀ b j k * dev hA t₀ j k ^ 2

/-- **(A7)–(A9)** and the QLSP link. -/
def Postselect : Prop :=
  ∀ (n : ℕ) (A : Op n) (hA : A.IsHermitian) (κ : ℝ), 0 < κ → ∀ T : ℕ, 0 < T →
    ∀ b : State n,
      (∀ p : Lab T n, p.2 ≠ nothing →
        ideal hA κ T b p =
          if (p.1.1 : ℕ) = 0 then
            (if p.2 = well then act (hA.cfc (filterF κ)) b p.1.2
              else act (hA.cfc (filterG κ)) b p.1.2)
          else 0) ∧
      ‖act (hA.cfc (filterF κ)) b‖ ^ 2 + ‖act (hA.cfc (filterG κ)) b‖ ^ 2 =
        ∑ j, ‖beta hA b j‖ ^ 2 *
          (filterF κ (hA.eigenvalues j) ^ 2 + filterG κ (hA.eigenvalues j) ^ 2) ∧
      (IsWellCond hA κ b → IsUnit A.det →
        act (hA.cfc (filterF κ)) b = ((1 / (2 * κ) : ℝ) : ℂ) • act A⁻¹ b ∧
        act (hA.cfc (filterG κ)) b = 0 ∧
        (‖b‖ = 1 → (∀ j, hA.eigenvalues j ≤ 1) →
          1 / (4 * κ ^ 2) ≤ ‖act (hA.cfc (filterF κ)) b‖ ^ 2 ∧
          ((‖act (hA.cfc (filterF κ)) b‖ : ℂ))⁻¹ • act (hA.cfc (filterF κ)) b = QLSP.solState A b))

/-- The statement of item `HHL`. -/
def Statement : Prop :=
  Filters ∧ Lemma2 ∧ ExactStep ∧ Postselect

end

end QCertBench.HHL
