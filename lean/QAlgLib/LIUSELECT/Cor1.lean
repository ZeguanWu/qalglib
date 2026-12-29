import QAlgLib.LIUSELECT.Cost3

/-!
# LIUSELECT, part 3: Corollary 1 (proof)

Liu26 Corollary 1 (p. 8) with its proof (p. 17): on an outcome where Lemma 6's conclusions hold,
every block column of every piece has at most `m₀` nonzero blocks, so Lemma 7 applies to every
nonzero piece with `m = 2^σ` the least power of two with `m ≥ m₀`.

* The sum of the subnormalization factors: `m ≤ 2m₀` (as `m` is least and `m₀ ≥ ℓ > 1`), and
  `s m₀ = D + √(2Dsℓ) + sℓ ≤ (2 + √2) D` when `sℓ ≤ D`; so `s m ≤ 7D` and the at most `s` nonzero
  pieces have `∑ α_k ≤ s m g ≤ 7Dg`.
* The cost: `Dm ≤ 7D²/s`, so `b√(DmΛ) ≤ √7 N√(Λ/s)` with `N = bD`; and `log(2Dm) ≤ b²Λ` makes the
  last term of Eq. (14) at most the first. Eq. (14) is then at most `6(N√(Λ/s) + b²Λ)`.

The proof's steps that the paper leaves implicit, all elementary: `ℓ = log(8Ns/δ) > 1` (as
`8Ns/δ > 16 > e`), hence `m₀ ≥ 1` and `m ≤ 2m₀`; `√2 ≤ 3/2` and `√7 ≤ 3`.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The arithmetic -/

/-- `ℓ = log(8Ns/δ) > 1`, as `8Ns/δ > 16 > e`. -/
lemma one_lt_ell6 (β τ s : ℕ) {δ : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    1 < ell6 β τ s δ := by
  have hN : (1 : ℝ) ≤ 2 ^ (β + τ) := one_le_pow₀ (by norm_num)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hNs : (1 : ℝ) ≤ 2 ^ (β + τ) * s := one_le_mul_of_one_le_of_one_le hN hs'
  have h16 : (16 : ℝ) < 8 * 2 ^ (β + τ) * s / δ := by
    rw [lt_div_iff₀ hδ]
    linarith
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  unfold ell6
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith

lemma one_le_m06 (β s : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : 1 ≤ m06 β s ℓ := by
  unfold m06
  have h1 : (0 : ℝ) ≤ 2 ^ β / s := by positivity
  have h2 := Real.sqrt_nonneg (2 * 2 ^ β * ℓ / s)
  linarith

/-- The least power of two `2^σ ≥ m₀` is at most `2m₀`, when `m₀ ≥ 1`. -/
lemma pow_le_two_mul {σ : ℕ} {m₀ : ℝ} (h1 : 1 ≤ m₀) (hmin : ∀ σ' < σ, (2 : ℝ) ^ σ' < m₀) :
    (2 : ℝ) ^ σ ≤ 2 * m₀ := by
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · rw [pow_zero]
    linarith
  · have h := hmin (σ - 1) (by omega)
    have e : (2 : ℝ) ^ σ = 2 * 2 ^ (σ - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    linarith

/-- `s m₀ = D + √(2Dsℓ) + sℓ ≤ (2 + √2) D` when `sℓ ≤ D`. -/
lemma s_mul_m06_le (β s : ℕ) {ℓ : ℝ} (hs : 1 ≤ s) (hℓ : 0 ≤ ℓ) (hsl : (s : ℝ) * ℓ ≤ 2 ^ β) :
    (s : ℝ) * m06 β s ℓ ≤ (2 + Real.sqrt 2) * 2 ^ β := by
  have hs0 : (0 : ℝ) < s := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hsne : (s : ℝ) ≠ 0 := hs0.ne'
  have hD : (0 : ℝ) ≤ 2 ^ β := by positivity
  have hX : 0 ≤ 2 * 2 ^ β * ℓ / s := div_nonneg (mul_nonneg (by positivity) hℓ) hs0.le
  have key : (s : ℝ) * Real.sqrt (2 * 2 ^ β * ℓ / s) ≤ Real.sqrt 2 * 2 ^ β := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg 2) hD)
    rw [mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have e : (s : ℝ) ^ 2 * (2 * 2 ^ β * ℓ / s) = 2 * 2 ^ β * (s * ℓ) := by
      rw [mul_div_assoc', div_eq_iff hsne]
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hsl (by positivity : (0 : ℝ) ≤ 2 * 2 ^ β)
    nlinarith
  have e2 : (s : ℝ) * m06 β s ℓ = 2 ^ β + s * Real.sqrt (2 * 2 ^ β * ℓ / s) + s * ℓ := by
    unfold m06
    rw [mul_add, mul_add, mul_div_cancel₀ _ hsne]
  rw [e2]
  linarith

/-- **`s m ≤ 7D`**: `m ≤ 2m₀` and `s m₀ ≤ (2 + √2) D ≤ 3.5 D`. -/
lemma s_pow_le (σ β s : ℕ) {ℓ : ℝ} (hs : 1 ≤ s) (hℓ1 : 1 ≤ ℓ) (hsl : (s : ℝ) * ℓ ≤ 2 ^ β)
    (hmin : ∀ σ' < σ, (2 : ℝ) ^ σ' < m06 β s ℓ) : (s : ℝ) * 2 ^ σ ≤ 7 * 2 ^ β := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hD : (0 : ℝ) ≤ 2 ^ β := by positivity
  have h2 := mul_le_mul_of_nonneg_left (pow_le_two_mul (one_le_m06 β s hℓ1) hmin) hs0
  have h3 := s_mul_m06_le β s hs (by linarith) hsl
  have h4 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h5 := mul_le_mul_of_nonneg_right h4 hD
  linarith

/-- **Eq. (14) under Corollary 1's hypotheses** is at most `6(N√(Λ/s) + b²Λ)`. -/
lemma bound14L_le_cor1 (σ β τ s : ℕ) {Λ : ℝ} (hs : 1 ≤ s) (hΛ : 0 ≤ Λ)
    (hsm : (s : ℝ) * 2 ^ σ ≤ 7 * 2 ^ β)
    (hlog : Real.log (2 * 2 ^ β * 2 ^ σ) ≤ ((2 : ℝ) ^ τ) ^ 2 * Λ) :
    bound14L σ β τ Λ ≤ 6 * ((2 : ℝ) ^ (β + τ) * Real.sqrt (Λ / s) + ((2 : ℝ) ^ τ) ^ 2 * Λ) := by
  have hs0 : (0 : ℝ) < s := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hsne : (s : ℝ) ≠ 0 := hs0.ne'
  have hb : (0 : ℝ) ≤ 2 ^ τ := by positivity
  have hD : (0 : ℝ) ≤ 2 ^ β := by positivity
  have hX : (0 : ℝ) ≤ 2 ^ β * 2 ^ σ := by positivity
  have hA1 : (2 : ℝ) ^ β * 2 ^ σ * Λ ≤ 7 * ((2 : ℝ) ^ β) ^ 2 * (Λ / s) := by
    have e1 : (2 : ℝ) ^ β * 2 ^ σ * Λ = (2 ^ β * Λ / s) * (s * 2 ^ σ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hsne]
      ring
    have e2 : 7 * ((2 : ℝ) ^ β) ^ 2 * (Λ / s) = (2 ^ β * Λ / s) * (7 * 2 ^ β) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hsm (div_nonneg (mul_nonneg hD hΛ) hs0.le)
  have hA2 : Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Λ) ≤ 3 * 2 ^ β * Real.sqrt (Λ / s) := by
    have h7 : Real.sqrt 7 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    calc Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Λ)
        ≤ Real.sqrt (7 * ((2 : ℝ) ^ β) ^ 2 * (Λ / s)) := Real.sqrt_le_sqrt hA1
      _ = Real.sqrt 7 * 2 ^ β * Real.sqrt (Λ / s) := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 7 * ((2 : ℝ) ^ β) ^ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_sq hD]
      _ ≤ 3 * 2 ^ β * Real.sqrt (Λ / s) := by
          gcongr
  have hC : Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ)) ≤
      2 ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Λ) := by
    calc Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))
        ≤ Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * (((2 : ℝ) ^ τ) ^ 2 * Λ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hX)
      _ = 2 ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Λ) := by
          rw [show (2 : ℝ) ^ β * 2 ^ σ * (((2 : ℝ) ^ τ) ^ 2 * Λ) =
              ((2 : ℝ) ^ τ) ^ 2 * (2 ^ β * 2 ^ σ * Λ) by ring,
            Real.sqrt_mul (pow_nonneg hb 2), Real.sqrt_sq hb]
  have hA3 := mul_le_mul_of_nonneg_left hA2 hb
  have hB : 0 ≤ ((2 : ℝ) ^ τ) ^ 2 * Λ := mul_nonneg (pow_nonneg hb 2) hΛ
  have hN : (2 : ℝ) ^ (β + τ) = 2 ^ β * 2 ^ τ := pow_add 2 β τ
  unfold bound14L
  rw [hN]
  linarith

/-- `∑_{k ∈ F} mg ≤ 7Dg` for any set `F` of at most `s` pieces, when `sm ≤ 7D`. -/
lemma sum_alpha_le {s σ β : ℕ} {g : ℝ} (hg : 0 ≤ g) (hsm : (s : ℝ) * 2 ^ σ ≤ 7 * 2 ^ β)
    (F : Finset (Fin s)) : (∑ _k ∈ F, (2 : ℝ) ^ σ * g) ≤ 7 * 2 ^ β * g := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (F.card : ℝ) ≤ s := by
    have := Finset.card_le_univ F
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) ≤ 2 ^ σ * g := mul_nonneg (by positivity) hg
  calc (F.card : ℝ) * (2 ^ σ * g) ≤ s * (2 ^ σ * g) := mul_le_mul_of_nonneg_right hcard hpos
    _ = (s * 2 ^ σ) * g := by ring
    _ ≤ (7 * 2 ^ β) * g := mul_le_mul_of_nonneg_right hsm hg
    _ = 7 * 2 ^ β * g := by ring

lemma costApprox_mono {c c' bnd bnd' η : ℝ} {n : ℕ} {U : Op n} (h : c * bnd ≤ c' * bnd')
    (hU : CostApprox c bnd η U) : CostApprox c' bnd' η U := by
  obtain ⟨ℓ, m, hE, hℓ, hm⟩ := hU
  exact ⟨ℓ, m, hE, hℓ.trans h, hm.trans h⟩

/-! ## Corollary 1 -/

/-- **Liu26 Corollary 1** (p. 8, proof p. 17), from Lemma 7 (construction and cost). -/
theorem corollary1 (hCT : FLAGGED.SingleQubitCliffordTApprox) : Corollary1 := by
  obtain ⟨c₇, hc₇⟩ := lemma7Cost hCT
  refine ⟨6 * max c₇ 0, fun σ β τ s H' assign H g δ hH' hblk hs hδ hδ2 hsym hH hHh hsum hnorm
    hcol hrow hcond hg hsl hm0 hmin => ?_⟩
  have hℓ1 := one_lt_ell6 β τ s hs hδ hδ2
  have hsm := s_pow_le σ β s hs hℓ1.le hsl hmin
  have hblkk : ∀ k I J, ‖blk (H k) I J‖ ≤ g := by
    intro k I J
    rw [hH k I J]
    split_ifs
    · exact hblk I J
    · rw [norm_zero]
      exact hg.le
  have hcolk : ∀ k J, colCount (H k) J ≤ 2 ^ σ := by
    intro k J
    have h := (hcol k J).trans hm0
    exact_mod_cast h
  refine ⟨sum_alpha_le hg.le hsm _, fun k hk => ?_, fun η hη0 hη1 hlog k hk row hrow => ?_⟩
  · obtain ⟨hex, hall⟩ := lemma7C σ β τ (H k) g hk (hHh k) hg (hblkk k) (hcolk k)
    exact ⟨hex, fun row hrow => (hall row hrow).2.2⟩
  · have hΛ := two_lt_lam7 τ hη0 hη1
    have hb14 := bound14L_le_cor1 σ β τ s hs (Λ := lam7 τ η) (by linarith) hsm hlog
    have hb0 : 0 ≤ bound14L σ β τ (lam7 τ η) := by
      unfold bound14L
      have h1 : 0 ≤ ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η := mul_nonneg (by positivity) (by linarith)
      have h2 := Real.sqrt_nonneg ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))
      have h3 : 0 ≤ (2 : ℝ) ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * lam7 τ η) := by positivity
      linarith
    have hmono : c₇ * bound14L σ β τ (lam7 τ η) ≤ 6 * max c₇ 0 *
        ((2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) + ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η) := by
      calc c₇ * bound14L σ β τ (lam7 τ η) ≤ max c₇ 0 * bound14L σ β τ (lam7 τ η) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hb0
        _ ≤ max c₇ 0 * (6 * ((2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) +
              ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η)) :=
            mul_le_mul_of_nonneg_left hb14 (le_max_right _ _)
        _ = 6 * max c₇ 0 *
              ((2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) + ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η) := by
            ring
    obtain ⟨a1, a2, a3, a4⟩ :=
      hc₇ σ β τ (H k) g hk (hHh k) hg (hblkk k) (hcolk k) row hrow η hη0 hη1
    exact ⟨costApprox_mono hmono a1, costApprox_mono hmono a2, costApprox_mono hmono a3,
      costApprox_mono hmono a4⟩

end

end QAlgLib.LIUSELECT
