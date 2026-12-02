import QCertBench.BSSDP.Dual

/-!
# BSSDP: Theorem 4's running time, as the count supports it

`theorem4Time : Theorem4Time` (BS16 pp. 18–19, Eq. (15)). With `d = 1/δ`, `1/ε = 28R²d`, `ℓ = ln(8R²nm/ε)`
and `X = ℓ^{1+ξ}`, every count of Algorithm 3 is at most twice its argument (each argument is at least `1`),
and every logarithm is at most `ℓ`:
`T ≤ 1000R³d²ℓ`, `γ ≤ 12544R⁶d²ℓ`, `⌈α/ε⌉ ≤ 56R³d`, `M, L ≤ 125440R⁴d²X`, `Q ≤ 2·10⁶R⁶d⁴ℓX`,
`ln(m)/ε² ≤ 784R⁴d²X` and `α/ε ≤ 28R³d`. Multiplying out, each of the eight terms of `runCost` is a monomial
in `R, d, ℓ, X, G_h̄, G_M` with exponents at most those of `R²¹d¹¹ℓ²X²G_h̄G_M` (the `T_Meas` term at most
`R¹⁶d⁷ℓ²X T_Meas`), and `ℓ²X² = ℓ^{4+2ξ}`. The constant is `C = 10²⁰`.
-/

namespace QCertBench.BSSDP

noncomputable section

lemma ceil_le_two {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

lemma ceil_add_one_le {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) + 1 ≤ 3 * x := by
  have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

/-- A monomial in variables at least `1` grows with its exponents. -/
lemma mono_le {R d l X G H : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hl : 1 ≤ l) (hX : 1 ≤ X) (hG : 1 ≤ G)
    (hH : 1 ≤ H) {a b i j p q a' b' i' j' p' q' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hi : i ≤ i')
    (hj : j ≤ j') (hp : p ≤ p') (hq : q ≤ q') :
    R ^ a * d ^ b * l ^ i * X ^ j * G ^ p * H ^ q ≤
      R ^ a' * d ^ b' * l ^ i' * X ^ j' * G ^ p' * H ^ q' := by
  have h1 := pow_le_pow_right₀ hR ha
  have h2 := pow_le_pow_right₀ hd hb
  have h3 := pow_le_pow_right₀ hl hi
  have h4 := pow_le_pow_right₀ hX hj
  have h5 := pow_le_pow_right₀ hG hp
  have h6 := pow_le_pow_right₀ hH hq
  have : 0 < R := by linarith
  have : 0 < d := by linarith
  have : 0 < l := by linarith
  have : 0 < X := by linarith
  have : 0 < G := by linarith
  have : 0 < H := by linarith
  gcongr

/-- `1 ≤ ln x` for `x ≥ 4`. -/
lemma one_le_log {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.log (Real.exp 1) ≤ Real.log x :=
    Real.log_le_log (Real.exp_pos 1) (by linarith)
  rwa [Real.log_exp] at h2

/-! ## The counts, one by one (`d = 1/δ`) -/

lemma eps_inv (R d : ℝ) : eps R d⁻¹ = (28 * R ^ 2 * d)⁻¹ := by
  rw [eps]
  ring

lemma one_le_Rd {R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (a b : ℕ) : 1 ≤ R ^ a * d ^ b :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (one_le_pow₀ hd)

lemma count_rounds {n : ℕ} {R d ℓ : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hln : 1 / 2 ≤ Real.log n)
    (hℓn : Real.log n ≤ ℓ) : (rounds n R d⁻¹ : ℝ) ≤ 1000 * R ^ 3 * d ^ 2 * ℓ := by
  have e : 500 * R ^ 3 * Real.log n / d⁻¹ ^ 2 = 500 * R ^ 3 * Real.log n * d ^ 2 := by
    rw [inv_pow, div_inv_eq_mul]
  have h1 := mul_le_mul (one_le_Rd hR hd 3 2) hln (by norm_num) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hℓn (show 0 ≤ R ^ 3 * d ^ 2 by positivity)
  unfold rounds
  rw [e]
  exact (ceil_le_two (by linarith)).trans (by linarith)

lemma count_gam {m : ℕ} {R d ℓ : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hlm : 1 / 2 ≤ Real.log m)
    (hℓm : Real.log m ≤ ℓ) : (gam m R d⁻¹ : ℝ) ≤ 12544 * R ^ 6 * d ^ 2 * ℓ := by
  have e : 8 * Real.log m * R ^ 2 / eps R d⁻¹ ^ 2 = 6272 * R ^ 6 * d ^ 2 * Real.log m := by
    rw [eps_inv, inv_pow, div_inv_eq_mul]
    ring
  have h1 := mul_le_mul (one_le_Rd hR hd 6 2) hlm (by norm_num) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hℓm (show 0 ≤ R ^ 6 * d ^ 2 by positivity)
  unfold gam
  rw [e]
  exact (ceil_le_two (by linarith)).trans (by linarith)

lemma alpha_eps_le {R α d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hαR : α ≤ R) :
    α / eps R d⁻¹ ≤ 28 * R ^ 3 * d := by
  have : 0 < R := by linarith
  rw [eps_inv, div_inv_eq_mul]
  have := mul_le_mul_of_nonneg_right hαR (show 0 ≤ 28 * R ^ 2 * d by positivity)
  linarith

lemma count_nMax {R α d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hα1 : 1 ≤ α) (hαR : α ≤ R) :
    (nMax R α d⁻¹ : ℝ) ≤ 56 * R ^ 3 * d := by
  have e : α / eps R d⁻¹ = 28 * α * (R ^ 2 * d) := by
    rw [eps_inv, div_inv_eq_mul]
    ring
  have h1 := mul_le_mul hα1 (one_le_Rd hR hd 2 1) (by norm_num) (by linarith)
  have h2 := alpha_eps_le hR hd hαR
  unfold nMax
  refine (ceil_le_two ?_).trans (by linarith)
  rw [e]
  linarith

lemma logm_eps_le {m : ℕ} {R d X : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hX : Real.log m ≤ X) :
    Real.log m / eps R d⁻¹ ^ 2 ≤ 784 * R ^ 4 * d ^ 2 * X := by
  have : 0 < R := by linarith
  have : 0 < d := by linarith
  have e : Real.log m / eps R d⁻¹ ^ 2 = 784 * (R ^ 4 * d ^ 2) * Real.log m := by
    rw [eps_inv, inv_pow, div_inv_eq_mul]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hX (show 0 ≤ R ^ 4 * d ^ 2 by positivity)
  linarith

lemma count_mSamp {n m : ℕ} {R d ξ ℓ X : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hℓ : Real.log (8 * R ^ 2 * n * m / eps R d⁻¹) = ℓ) (hX : ℓ ^ (1 + ξ) = X) (hX1 : 1 ≤ X) :
    (mSamp n m R d⁻¹ ξ : ℝ) ≤ 125440 * R ^ 4 * d ^ 2 * X ∧
      (mSamp n m R d⁻¹ ξ : ℝ) + 1 ≤ 188160 * R ^ 4 * d ^ 2 * X := by
  have e : 80 * Real.log (8 * R ^ 2 * n * m / eps R d⁻¹) ^ (1 + ξ) / eps R d⁻¹ ^ 2 =
      62720 * (R ^ 4 * d ^ 2) * X := by
    rw [hℓ, hX, eps_inv, inv_pow, div_inv_eq_mul]
    ring
  have h1 := mul_le_mul (one_le_Rd hR hd 4 2) hX1 (by norm_num) (by positivity)
  unfold mSamp
  rw [e]
  exact ⟨(ceil_le_two (by linarith)).trans (by linarith),
    (ceil_add_one_le (by linarith)).trans (by linarith)⟩

lemma count_lCopies {n m : ℕ} {R d ξ X : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hL1 : 1 ≤ Real.log (n * m) ^ (1 + ξ)) (hLX : Real.log (n * m) ^ (1 + ξ) ≤ X) :
    (lCopies n m R d⁻¹ ξ : ℝ) ≤ 125440 * R ^ 4 * d ^ 2 * X := by
  have e : 80 * Real.log (n * m) ^ (1 + ξ) / eps R d⁻¹ ^ 2 =
      62720 * (R ^ 4 * d ^ 2) * Real.log (n * m) ^ (1 + ξ) := by
    rw [eps_inv, inv_pow, div_inv_eq_mul]
    ring
  have h1 := mul_le_mul (one_le_Rd hR hd 4 2) hL1 (by norm_num) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hLX (show 0 ≤ R ^ 4 * d ^ 2 by positivity)
  unfold lCopies
  rw [e]
  exact (ceil_le_two (by linarith)).trans (by linarith)

lemma count_qSamp {n m : ℕ} {R d ξ ℓ X : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hL1 : 1 ≤ Real.log (n * m) ^ (2 + ξ)) (hLX : Real.log (n * m) ^ (2 + ξ) ≤ ℓ * X) :
    (qSamp n m R d⁻¹ ξ : ℝ) ≤ 2000000 * R ^ 6 * d ^ 4 * (ℓ * X) ∧
      (qSamp n m R d⁻¹ ξ : ℝ) + 1 ≤ 3000000 * R ^ 6 * d ^ 4 * (ℓ * X) := by
  have e : 10 ^ 6 * R ^ 6 * Real.log (n * m) ^ (2 + ξ) / d⁻¹ ^ 4 =
      1000000 * (R ^ 6 * d ^ 4) * Real.log (n * m) ^ (2 + ξ) := by
    rw [inv_pow, div_inv_eq_mul]
    ring
  have h1 := mul_le_mul (one_le_Rd hR hd 6 4) hL1 (by norm_num) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hLX (show 0 ≤ R ^ 6 * d ^ 4 by positivity)
  unfold qSamp
  rw [e]
  exact ⟨(ceil_le_two (by linarith)).trans (by linarith),
    (ceil_add_one_le (by linarith)).trans (by linarith)⟩

/-! ## The arithmetic of the total -/

section Arith

variable {R d ℓ X Gh GM TM t g N Ms Lc Qs lm a : ℝ}

/-- The bracket of `runCost` (one round) in terms of the bounds of its counts. -/
lemma inner_le (hR : 1 ≤ R) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X) (hGh : 1 ≤ Gh) (hGM : 1 ≤ GM)
    (hTM : 0 ≤ TM) (hg0 : 0 ≤ g) (hN0 : 0 ≤ N) (hMs0 : 0 ≤ Ms) (hLc0 : 0 ≤ Lc) (hQs0 : 0 ≤ Qs)
    (ha0 : 0 ≤ a)
    (hg : g ≤ 12544 * R ^ 6 * d ^ 2 * ℓ) (hN : N ≤ 56 * R ^ 3 * d)
    (hMs : Ms ≤ 125440 * R ^ 4 * d ^ 2 * X) (hMs1 : Ms + 1 ≤ 188160 * R ^ 4 * d ^ 2 * X)
    (hLc : Lc ≤ 125440 * R ^ 4 * d ^ 2 * X)
    (hQs : Qs ≤ 2000000 * R ^ 6 * d ^ 4 * (ℓ * X)) (hQs1 : Qs + 1 ≤ 3000000 * R ^ 6 * d ^ 4 * (ℓ * X))
    (hlm : lm ≤ 784 * R ^ 4 * d ^ 2 * X) (ha : a ≤ 28 * R ^ 3 * d) :
    g * N * (Ms * Gh + Ms + (Ms + 1) * TM) + (Qs + 1) * Gh + Qs +
        (10 * lm * (g * a * Ms + Qs) * Gh + 2 * g * a * Ms * Lc) * GM ≤
      (12544 * R ^ 6 * d ^ 2 * ℓ) * (56 * R ^ 3 * d) *
          ((125440 * R ^ 4 * d ^ 2 * X) * Gh + 125440 * R ^ 4 * d ^ 2 * X +
            (188160 * R ^ 4 * d ^ 2 * X) * TM) +
        (3000000 * R ^ 6 * d ^ 4 * (ℓ * X)) * Gh + 2000000 * R ^ 6 * d ^ 4 * (ℓ * X) +
        (10 * (784 * R ^ 4 * d ^ 2 * X) *
            ((12544 * R ^ 6 * d ^ 2 * ℓ) * (28 * R ^ 3 * d) * (125440 * R ^ 4 * d ^ 2 * X) +
              2000000 * R ^ 6 * d ^ 4 * (ℓ * X)) * Gh +
          2 * (12544 * R ^ 6 * d ^ 2 * ℓ) * (28 * R ^ 3 * d) * (125440 * R ^ 4 * d ^ 2 * X) *
            (125440 * R ^ 4 * d ^ 2 * X)) * GM := by
  have : 0 ≤ Gh := by linarith
  have : 0 ≤ GM := by linarith
  gcongr

/-- The total in monomials: each term of `T` times the bracket is at most a monomial of
`R²¹d¹¹ℓ²X²G_h̄G_M` or `R¹⁶d⁷ℓ²X²T_Meas`. -/
lemma total_le (hR : 1 ≤ R) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X) (hGh : 1 ≤ Gh) (hGM : 1 ≤ GM)
    (hTM : 0 ≤ TM) :
    (1000 * R ^ 3 * d ^ 2 * ℓ) *
        ((12544 * R ^ 6 * d ^ 2 * ℓ) * (56 * R ^ 3 * d) *
            ((125440 * R ^ 4 * d ^ 2 * X) * Gh + 125440 * R ^ 4 * d ^ 2 * X +
              (188160 * R ^ 4 * d ^ 2 * X) * TM) +
          (3000000 * R ^ 6 * d ^ 4 * (ℓ * X)) * Gh + 2000000 * R ^ 6 * d ^ 4 * (ℓ * X) +
          (10 * (784 * R ^ 4 * d ^ 2 * X) *
              ((12544 * R ^ 6 * d ^ 2 * ℓ) * (28 * R ^ 3 * d) * (125440 * R ^ 4 * d ^ 2 * X) +
                2000000 * R ^ 6 * d ^ 4 * (ℓ * X)) * Gh +
            2 * (12544 * R ^ 6 * d ^ 2 * ℓ) * (28 * R ^ 3 * d) * (125440 * R ^ 4 * d ^ 2 * X) *
              (125440 * R ^ 4 * d ^ 2 * X)) * GM) ≤
      10 ^ 20 * (ℓ ^ 2 * X ^ 2) * (R ^ 21 * d ^ 11 * Gh * GM + R ^ 16 * d ^ 7 * TM) := by
  have m1 : R ^ 16 * d ^ 7 * ℓ ^ 2 * X ^ 1 * Gh ^ 1 * GM ^ 0 ≤
      R ^ 21 * d ^ 11 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 :=
    mono_le hR hd hℓ hX hGh hGM (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
  have m2 : R ^ 16 * d ^ 7 * ℓ ^ 2 * X ^ 1 * Gh ^ 0 * GM ^ 0 ≤
      R ^ 21 * d ^ 11 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 :=
    mono_le hR hd hℓ hX hGh hGM (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num)
  have m3 : R ^ 16 * d ^ 7 * ℓ ^ 2 * X ^ 1 * Gh ^ 0 * GM ^ 0 * TM ≤
      R ^ 16 * d ^ 7 * ℓ ^ 2 * X ^ 2 * Gh ^ 0 * GM ^ 0 * TM :=
    mul_le_mul_of_nonneg_right (mono_le hR hd hℓ hX hGh hGM le_rfl le_rfl le_rfl (by norm_num) le_rfl
      le_rfl) hTM
  have m4 : R ^ 9 * d ^ 6 * ℓ ^ 2 * X ^ 1 * Gh ^ 1 * GM ^ 0 ≤
      R ^ 21 * d ^ 11 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 :=
    mono_le hR hd hℓ hX hGh hGM (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
  have m5 : R ^ 9 * d ^ 6 * ℓ ^ 2 * X ^ 1 * Gh ^ 0 * GM ^ 0 ≤
      R ^ 21 * d ^ 11 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 :=
    mono_le hR hd hℓ hX hGh hGM (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num)
  have m6 : R ^ 20 * d ^ 9 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 ≤
      R ^ 21 * d ^ 11 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 :=
    mono_le hR hd hℓ hX hGh hGM (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl
  have m7 : R ^ 13 * d ^ 8 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 ≤
      R ^ 21 * d ^ 11 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 :=
    mono_le hR hd hℓ hX hGh hGM (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl
  have m8 : R ^ 20 * d ^ 9 * ℓ ^ 2 * X ^ 2 * Gh ^ 0 * GM ^ 1 ≤
      R ^ 21 * d ^ 11 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 :=
    mono_le hR hd hℓ hX hGh hGM (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
  have : 0 < R := by linarith
  have : 0 < d := by linarith
  have : 0 < ℓ := by linarith
  have : 0 < X := by linarith
  have : 0 < Gh := by linarith
  have : 0 < GM := by linarith
  have hP0 : 0 ≤ R ^ 21 * d ^ 11 * ℓ ^ 2 * X ^ 2 * Gh ^ 1 * GM ^ 1 := by positivity
  have hQ0 : 0 ≤ R ^ 16 * d ^ 7 * ℓ ^ 2 * X ^ 2 * Gh ^ 0 * GM ^ 0 * TM := by positivity
  linarith

/-- **The total cost** in terms of the counts' bounds. -/
lemma cost_le (hR : 1 ≤ R) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X) (hGh : 1 ≤ Gh) (hGM : 1 ≤ GM)
    (hTM : 0 ≤ TM) (hg0 : 0 ≤ g) (hN0 : 0 ≤ N) (hMs0 : 0 ≤ Ms) (hLc0 : 0 ≤ Lc)
    (hQs0 : 0 ≤ Qs) (hlm0 : 0 ≤ lm) (ha0 : 0 ≤ a)
    (ht : t ≤ 1000 * R ^ 3 * d ^ 2 * ℓ) (hg : g ≤ 12544 * R ^ 6 * d ^ 2 * ℓ) (hN : N ≤ 56 * R ^ 3 * d)
    (hMs : Ms ≤ 125440 * R ^ 4 * d ^ 2 * X) (hMs1 : Ms + 1 ≤ 188160 * R ^ 4 * d ^ 2 * X)
    (hLc : Lc ≤ 125440 * R ^ 4 * d ^ 2 * X)
    (hQs : Qs ≤ 2000000 * R ^ 6 * d ^ 4 * (ℓ * X)) (hQs1 : Qs + 1 ≤ 3000000 * R ^ 6 * d ^ 4 * (ℓ * X))
    (hlm : lm ≤ 784 * R ^ 4 * d ^ 2 * X) (ha : a ≤ 28 * R ^ 3 * d) :
    t * (g * N * (Ms * Gh + Ms + (Ms + 1) * TM) + (Qs + 1) * Gh + Qs +
        (10 * lm * (g * a * Ms + Qs) * Gh + 2 * g * a * Ms * Lc) * GM) ≤
      10 ^ 20 * (ℓ ^ 2 * X ^ 2) * (R ^ 21 * d ^ 11 * Gh * GM + R ^ 16 * d ^ 7 * TM) := by
  have : 0 ≤ Gh := by linarith
  have : 0 ≤ GM := by linarith
  have : 0 < R := by linarith
  have : 0 < d := by linarith
  have : 0 < ℓ := by linarith
  refine (mul_le_mul ht (inner_le hR hd hℓ hX hGh hGM hTM hg0 hN0 hMs0 hLc0 hQs0 ha0 hg hN hMs hMs1
    hLc hQs hQs1 hlm ha) (by positivity) (by positivity)).trans ?_
  exact total_le hR hd hℓ hX hGh hGM hTM

end Arith

/-! ## Theorem 4's running time -/

/-- **BS16 Theorem 4's running time, as the count supports it.** -/
theorem theorem4Time : Theorem4Time := by
  refine ⟨10 ^ 20, by norm_num, ?_⟩
  intro n m R α δ ξ Gh GM TM hn hm hα1 hαR hδ0 hδ1 hξ hGh hGM hTM
  obtain ⟨d, rfl⟩ : ∃ d, δ = d⁻¹ := ⟨δ⁻¹, (inv_inv δ).symm⟩
  have hd0 : 0 < d := inv_pos.1 hδ0
  have hd1 : 1 ≤ d := by
    have h := mul_le_mul_of_nonneg_left hδ1 hd0.le
    rwa [mul_inv_cancel₀ hd0.ne', mul_one] at h
  have hR : 1 ≤ R := hα1.trans hαR
  have hR0 : 0 < R := by linarith
  have hα0 : 0 < α := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hε0 : 0 < eps R d⁻¹ := by
    rw [eps_inv]
    positivity
  -- The logarithms.
  have hln : 1 / 2 ≤ Real.log n := log_ge_half hn
  have hlm : 1 / 2 ≤ Real.log m := log_ge_half hm
  have hnm : (4 : ℝ) ≤ n * m := by nlinarith
  have hlnm : 1 ≤ Real.log (n * m) := one_le_log hnm
  have hbig : (n : ℝ) * m ≤ 8 * R ^ 2 * n * m / eps R d⁻¹ := by
    rw [eps_inv, div_inv_eq_mul]
    have h1 : 1 ≤ R ^ 4 * d ^ 1 := one_le_Rd hR hd1 4 1
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ n * m by positivity)
    nlinarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Real.log (8 * R ^ 2 * n * m / eps R d⁻¹) = ℓ := ⟨_, rfl⟩
  have hℓnm : Real.log (n * m) ≤ ℓ := hℓ ▸ Real.log_le_log (by positivity) hbig
  have hℓn : Real.log n ≤ ℓ :=
    (Real.log_le_log (by positivity) (by nlinarith : (n : ℝ) ≤ n * m)).trans hℓnm
  have hℓm : Real.log m ≤ ℓ :=
    (Real.log_le_log (by positivity) (by nlinarith : (m : ℝ) ≤ n * m)).trans hℓnm
  have hℓ1 : 1 ≤ ℓ := hlnm.trans hℓnm
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨X, hX⟩ : ∃ X, ℓ ^ (1 + ξ) = X := ⟨_, rfl⟩
  have hXℓ : ℓ ≤ X := by
    rw [← hX]
    calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one ℓ).symm
      _ ≤ ℓ ^ (1 + ξ) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hX1 : 1 ≤ X := hℓ1.trans hXℓ
  have hL1 : Real.log (n * m) ^ (1 + ξ) ≤ X :=
    hX ▸ Real.rpow_le_rpow (by linarith) hℓnm (by linarith)
  have hL11 : 1 ≤ Real.log (n * m) ^ (1 + ξ) := Real.one_le_rpow hlnm (by linarith)
  have hL2 : Real.log (n * m) ^ (2 + ξ) ≤ ℓ * X := by
    calc Real.log (n * m) ^ (2 + ξ) ≤ ℓ ^ (2 + ξ) := Real.rpow_le_rpow (by linarith) hℓnm (by linarith)
      _ = ℓ * X := by
        rw [show (2 : ℝ) + ξ = 1 + (1 + ξ) by ring, Real.rpow_add hℓ0, Real.rpow_one, hX]
  have hL21 : 1 ≤ Real.log (n * m) ^ (2 + ξ) := Real.one_le_rpow hlnm (by linarith)
  have hY : ℓ ^ (4 + 2 * ξ) = ℓ ^ 2 * X ^ 2 := by
    rw [show (4 : ℝ) + 2 * ξ = 2 + ((1 + ξ) + (1 + ξ)) by ring, Real.rpow_add hℓ0, Real.rpow_add hℓ0,
      Real.rpow_two, hX]
    ring
  -- The counts.
  have hMs := count_mSamp (ξ := ξ) hR hd1 hℓ hX hX1
  have hQs := count_qSamp hR hd1 hL21 hL2
  have hcop : copies n m R α d⁻¹ ξ Gh =
      10 * (Real.log m / eps R d⁻¹ ^ 2) *
          (gam m R d⁻¹ * (α / eps R d⁻¹) * mSamp n m R d⁻¹ ξ + qSamp n m R d⁻¹ ξ) * Gh +
        2 * gam m R d⁻¹ * (α / eps R d⁻¹) * mSamp n m R d⁻¹ ξ * lCopies n m R d⁻¹ ξ := by
    unfold copies
    ring
  have hlm0 : 0 ≤ Real.log m / eps R d⁻¹ ^ 2 := by
    have : 0 ≤ Real.log m := by linarith
    positivity
  rw [hℓ, hY]
  simp only [inv_pow, div_inv_eq_mul]
  unfold runCost
  rw [hcop]
  exact cost_le hR hd1 hℓ1 hX1 hGh hGM hTM (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlm0 (by positivity)
    (count_rounds hR hd1 hln hℓn) (count_gam hR hd1 hlm hℓm) (count_nMax hR hd1 hα1 hαR) hMs.1 hMs.2
    (count_lCopies hR hd1 hL11 hL1) hQs.1 hQs.2 (logm_eps_le hR hd1 (hℓm.trans hXℓ))
    (alpha_eps_le hR hd1 hαR)

end

end QCertBench.BSSDP
