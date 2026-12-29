import QAlgLib.LIUUSYN.StatementPart2
import QAlgLib.LIUQDRIFT.Statement

/-!
# LIUUSYN, part 2: the arithmetic of one level and one correction

The inequalities between the parameters that App. E1 and E2 use (pp. 21–24): `ℓ ≤ ζ` and `ℓ ≥ 4`
for Lemma 6's `ℓ = log(64Ns)`; `sm₀ ≤ (2 + √2)D` and `2^σ s ≤ 9D` ("`sm ≤ s(2m₀ + 2) ≤ 9D` when
`sℓ ≤ D`"); Lemma 9's cost `bound14` against `N√(B/s) + b²B` and `N√B + b²B` (the per-query costs
of App. E1); the block bound of Lemma 5 against Lemma 6's condition `g ≤ ‖H′‖/√(sℓ)`; `N_q = O(sn²)`;
and the last step of (E9).
-/

namespace QAlgLib.LIUUSYN

noncomputable section

/-! ## Logarithms -/

lemma log_two_lt_seven_tenths : Real.log 2 < 0.7 :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

lemma log_two_pos' : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- `log(8·2^n) = (n + 3) log 2`. -/
lemma log_eight_eq (n : ℕ) : Real.log (8 * 2 ^ n) = ((n : ℝ) + 3) * Real.log 2 := by
  rw [show (8 : ℝ) * 2 ^ n = 2 ^ (n + 3) by ring, Real.log_pow]
  push_cast
  ring

lemma log_eight_pos (n : ℕ) : 0 < Real.log (8 * 2 ^ n) := by
  rw [log_eight_eq]
  have := log_two_pos'
  positivity

/-- `log(8·2^n) ≤ n + 3`. -/
lemma log_eight_le (n : ℕ) : Real.log (8 * 2 ^ n) ≤ (n : ℝ) + 3 := by
  rw [log_eight_eq]
  have h := log_two_lt_seven_tenths
  have h0 := log_two_pos'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `ζ = (2n + 6) log 2`. -/
lemma zeta_eq (n : ℕ) : zeta n = (2 * (n : ℝ) + 6) * Real.log 2 := by
  unfold zeta
  rw [show (64 : ℝ) * ((2 : ℝ) ^ n) ^ 2 = 2 ^ (2 * n + 6) by ring, Real.log_pow]
  push_cast
  ring

lemma zeta_pos (n : ℕ) : 0 < zeta n := by
  rw [zeta_eq]
  have := log_two_pos'
  positivity

/-- `ζ ≤ 2(n + 3)`. -/
lemma zeta_le' (n : ℕ) : zeta n ≤ 2 * ((n : ℝ) + 3) := by
  rw [zeta_eq]
  have h := log_two_lt_seven_tenths
  have h0 := log_two_pos'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- `2^n/(1/k) = k·2^n`. -/
lemma pow_div_inv (n : ℕ) (k : ℝ) (hk : k ≠ 0) : (2 : ℝ) ^ n / (1 / k) = k * 2 ^ n := by
  field_simp

/-! ## Lemma 6's `ℓ` at failure parameter `1/8` -/

/-- `ℓ = log(8Ns/(1/8)) = log(64Ns)`. -/
lemma ell_eighth (r m s : ℕ) : LIUQDRIFT.ell r m s (1 / 8) = Real.log (64 * 2 ^ (r + m) * s) := by
  unfold LIUQDRIFT.ell
  congr 1
  field_simp
  ring

/-- `ℓ ≤ ζ` when `s ≤ N` (p. 23: "`s_l ≤ N`, so `ζ = log(64N²)` bounds the logarithmic factor in
Lemma 6"). -/
lemma ell_le_zeta {r m s : ℕ} (hs1 : 1 ≤ s) (hs : (s : ℝ) ≤ 2 ^ (r + m)) :
    LIUQDRIFT.ell r m s (1 / 8) ≤ zeta (r + m) := by
  rw [ell_eighth]
  unfold zeta
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hN : (0 : ℝ) < 2 ^ (r + m) := by positivity
  apply Real.log_le_log (by positivity)
  nlinarith

/-- `ℓ ≥ 4`: `log 64 = 6 log 2 > 4`. -/
lemma four_le_ell {r m s : ℕ} (hs1 : 1 ≤ s) : 4 ≤ LIUQDRIFT.ell r m s (1 / 8) := by
  rw [ell_eighth]
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hN : (1 : ℝ) ≤ 2 ^ (r + m) := one_le_pow₀ (by norm_num)
  have h64 : (64 : ℝ) ≤ 64 * 2 ^ (r + m) * s := by nlinarith
  have hl : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_gt_d9
  calc (4 : ℝ) ≤ Real.log 64 := by rw [hl]; linarith
    _ ≤ Real.log (64 * 2 ^ (r + m) * s) := Real.log_le_log (by norm_num) h64

lemma ell_pos {r m s : ℕ} (hs1 : 1 ≤ s) : 0 < LIUQDRIFT.ell r m s (1 / 8) := by
  have := four_le_ell (r := r) (m := m) hs1
  linarith

/-! ## `sm ≤ 9D` -/

/-- `s m₀ ≤ (2 + √2)D` when `sℓ ≤ D` (App. E1, p. 21). -/
lemma s_mul_m0_le {D ℓ s : ℝ} (hD : 0 ≤ D) (hs : 1 ≤ s) (hsl : s * ℓ ≤ D) :
    s * (D / s + Real.sqrt (2 * D * ℓ / s) + ℓ) ≤ (2 + Real.sqrt 2) * D := by
  have hs0 : 0 < s := by linarith
  have h1 : s * (D / s) = D := by field_simp
  have h2 : s * Real.sqrt (2 * D * ℓ / s) ≤ Real.sqrt 2 * D := by
    have he : s * Real.sqrt (2 * D * ℓ / s) = Real.sqrt (2 * D * (s * ℓ)) := by
      have hx : 2 * D * (s * ℓ) = s ^ 2 * (2 * D * ℓ / s) := by
        field_simp
      rw [hx, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]
    rw [he]
    calc Real.sqrt (2 * D * (s * ℓ)) ≤ Real.sqrt (2 * D * D) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt 2 * D := by
          rw [show 2 * D * D = 2 * D ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hD]
  rw [mul_add, mul_add]
  linarith

/-- `2^σ ≤ 2(m₀ + 1)` for the least `σ` with `m₀ + 1 ≤ 2^σ`. -/
lemma pow_le_two_mul {m₀ : ℝ} {σ : ℕ} (h0 : 0 ≤ m₀) (hmin : ∀ σ' < σ, (2 : ℝ) ^ σ' < m₀ + 1) :
    (2 : ℝ) ^ σ ≤ 2 * (m₀ + 1) := by
  rcases σ with _ | σ
  · simp only [pow_zero]
    linarith
  · have := hmin σ (Nat.lt_succ_self σ)
    rw [pow_succ]
    linarith

lemma sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- **`ms ≤ 9D`** (App. E1, p. 21: "`sm ≤ s(2m₀ + 2) ≤ 9D` when `sℓ ≤ D`"), with `ℓ ≥ 4`. -/
lemma pow_mul_s_le {D ℓ s : ℝ} {σ : ℕ} (hD : 0 ≤ D) (hℓ : 4 ≤ ℓ) (hs : 1 ≤ s) (hsl : s * ℓ ≤ D)
    (hmin : ∀ σ' < σ, (2 : ℝ) ^ σ' < (D / s + Real.sqrt (2 * D * ℓ / s) + ℓ) + 1) :
    (2 : ℝ) ^ σ * s ≤ 9 * D := by
  have hs0 : 0 < s := by linarith
  have hm0 : 0 ≤ D / s + Real.sqrt (2 * D * ℓ / s) + ℓ := by positivity
  have h1 := pow_le_two_mul hm0 hmin
  have h2 := s_mul_m0_le hD hs hsl
  have hs4 : 4 * s ≤ D := by nlinarith
  have hq := sqrt_two_le
  calc (2 : ℝ) ^ σ * s ≤ 2 * ((D / s + Real.sqrt (2 * D * ℓ / s) + ℓ) + 1) * s :=
        mul_le_mul_of_nonneg_right h1 hs0.le
    _ = 2 * (s * (D / s + Real.sqrt (2 * D * ℓ / s) + ℓ)) + 2 * s := by ring
    _ ≤ 2 * ((2 + Real.sqrt 2) * D) + 2 * s := by linarith
    _ ≤ 9 * D := by nlinarith

/-- `σ ≤ β + 3` when `2^σ ≤ 9·2^β`. -/
lemma sigma_le_of {σ β : ℕ} (h : (2 : ℝ) ^ σ ≤ 9 * 2 ^ β) : σ ≤ β + 3 := by
  by_contra hc
  have h1 : (2 : ℝ) ^ (β + 4) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (β + 4) = 16 * 2 ^ β := by ring
  have hp : (0 : ℝ) < 2 ^ β := by positivity
  linarith

/-! ## Lemma 9's cost against the per-query costs of App. E1 -/

/-- `log(2^k) ≤ 0.7k`. -/
lemma log_two_pow_le (k : ℕ) : Real.log ((2 : ℝ) ^ k) ≤ 0.7 * k := by
  rw [Real.log_pow]
  have h := log_two_lt_seven_tenths
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **A rounded piece's query** (App. E1, p. 21: "costs `O(N√(B/s) + b²B)`, as in Corollary 1,
whenever `b²B ≥ log(2Dm)`"): Eq. (15)'s `b√(DmB) + b²B + √(Dm log(2Dm))` is at most
`6(N√(B/s) + b²B)` when `ms ≤ 9D`, `s ≥ 1` and `B ≥ 3n + 3`. -/
lemma bound14_level {σ β τ B s : ℕ} (hs : 1 ≤ s) (hσ : (2 : ℝ) ^ σ * s ≤ 9 * 2 ^ β)
    (hB : 3 * (β + τ) + 3 ≤ B) :
    LIUSELECT.bound14 σ β τ B ≤
      6 * (2 ^ (β + τ) * Real.sqrt (B / s) + ((2 : ℝ) ^ τ) ^ 2 * B) := by
  unfold LIUSELECT.bound14
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hD : (0 : ℝ) < 2 ^ β := by positivity
  have hb : (1 : ℝ) ≤ 2 ^ τ := one_le_pow₀ (by norm_num)
  have hM : (0 : ℝ) < 2 ^ σ := by positivity
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hσ9 : (2 : ℝ) ^ σ ≤ 9 * 2 ^ β := le_trans (le_mul_of_one_le_right hM.le hs1) hσ
  have hσle : σ ≤ β + 3 := sigma_le_of hσ9
  have hNbD : (2 : ℝ) ^ (β + τ) = 2 ^ β * 2 ^ τ := pow_add 2 β τ
  -- `√(DmB) ≤ 3D√(B/s)`
  have hDmB : Real.sqrt (2 ^ β * 2 ^ σ * B) ≤ 3 * 2 ^ β * Real.sqrt (B / s) := by
    have hle : (2 : ℝ) ^ β * 2 ^ σ * B ≤ (3 * 2 ^ β) ^ 2 * (B / s) := by
      have h9 : (2 : ℝ) ^ σ ≤ 9 * 2 ^ β / s := by rw [le_div_iff₀ hs0]; exact hσ
      calc (2 : ℝ) ^ β * 2 ^ σ * B ≤ 2 ^ β * (9 * 2 ^ β / s) * B := by gcongr
        _ = (3 * 2 ^ β) ^ 2 * (B / s) := by ring
    calc Real.sqrt (2 ^ β * 2 ^ σ * B) ≤ Real.sqrt ((3 * 2 ^ β) ^ 2 * (B / s)) :=
          Real.sqrt_le_sqrt hle
      _ = 3 * 2 ^ β * Real.sqrt (B / s) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  -- `log(2Dm) ≤ B`
  have hlog : Real.log (2 * 2 ^ β * 2 ^ σ) ≤ B := by
    have hle : (2 : ℝ) * 2 ^ β * 2 ^ σ ≤ 2 ^ (2 * β + 4) := by
      have : (2 : ℝ) ^ σ ≤ 2 ^ (β + 3) := pow_le_pow_right₀ (by norm_num) hσle
      calc (2 : ℝ) * 2 ^ β * 2 ^ σ ≤ 2 * 2 ^ β * 2 ^ (β + 3) := by gcongr
        _ = 2 ^ (2 * β + 4) := by ring
    have h1 := Real.log_le_log (by positivity) hle
    have h2 := log_two_pow_le (2 * β + 4)
    have hB' : ((3 * (β + τ) + 3 : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
    push_cast at h2 hB'
    have hτ : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
    nlinarith
  have h3 : Real.sqrt (2 ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ)) ≤
      3 * 2 ^ (β + τ) * Real.sqrt (B / s) := by
    calc Real.sqrt (2 ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))
        ≤ Real.sqrt (2 ^ β * 2 ^ σ * B) := Real.sqrt_le_sqrt (by gcongr)
      _ ≤ 3 * 2 ^ β * Real.sqrt (B / s) := hDmB
      _ ≤ 3 * 2 ^ (β + τ) * Real.sqrt (B / s) := by
          rw [hNbD]
          have : (0 : ℝ) ≤ Real.sqrt (B / s) := Real.sqrt_nonneg _
          have : (2 : ℝ) ^ β ≤ 2 ^ β * 2 ^ τ := le_mul_of_one_le_right hD.le hb
          gcongr
  have h1 : (2 : ℝ) ^ τ * Real.sqrt (2 ^ β * 2 ^ σ * B) ≤ 3 * 2 ^ (β + τ) * Real.sqrt (B / s) := by
    calc (2 : ℝ) ^ τ * Real.sqrt (2 ^ β * 2 ^ σ * B) ≤ 2 ^ τ * (3 * 2 ^ β * Real.sqrt (B / s)) := by
          gcongr
      _ = 3 * 2 ^ (β + τ) * Real.sqrt (B / s) := by rw [hNbD]; ring
  have hbB : (0 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ 2 * B := by positivity
  linarith

/-- **A correction's query** (pp. 21, 25: "`O(N√B + b²B)` per query"): Eq. (15) with `m = 2D` is at
most `3(N√B + b²B)` when `B ≥ 3n + 3`. -/
lemma bound14_corr {β τ B : ℕ} (hB : 3 * (β + τ) + 3 ≤ B) :
    LIUSELECT.bound14 (β + 1) β τ B ≤ 3 * (2 ^ (β + τ) * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) := by
  unfold LIUSELECT.bound14
  have hD : (0 : ℝ) < 2 ^ β := by positivity
  have hb : (1 : ℝ) ≤ 2 ^ τ := one_le_pow₀ (by norm_num)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hNbD : (2 : ℝ) ^ (β + τ) = 2 ^ β * 2 ^ τ := pow_add 2 β τ
  have hq := sqrt_two_le
  have hsq : Real.sqrt (2 ^ β * 2 ^ (β + 1) * B) = Real.sqrt 2 * 2 ^ β * Real.sqrt B := by
    rw [show (2 : ℝ) ^ β * 2 ^ (β + 1) * B = 2 * (2 ^ β) ^ 2 * B by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hD.le]
  have hlog : Real.log (2 * 2 ^ β * 2 ^ (β + 1)) ≤ B := by
    rw [show (2 : ℝ) * 2 ^ β * 2 ^ (β + 1) = 2 ^ (2 * β + 2) by ring]
    have h2 := log_two_pow_le (2 * β + 2)
    have hB' : ((3 * (β + τ) + 3 : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
    push_cast at h2 hB'
    have hτ : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
    nlinarith
  have h3 : Real.sqrt (2 ^ β * 2 ^ (β + 1) * Real.log (2 * 2 ^ β * 2 ^ (β + 1))) ≤
      Real.sqrt 2 * 2 ^ (β + τ) * Real.sqrt B := by
    calc Real.sqrt (2 ^ β * 2 ^ (β + 1) * Real.log (2 * 2 ^ β * 2 ^ (β + 1)))
        ≤ Real.sqrt (2 ^ β * 2 ^ (β + 1) * B) := Real.sqrt_le_sqrt (by gcongr)
      _ = Real.sqrt 2 * 2 ^ β * Real.sqrt B := hsq
      _ ≤ Real.sqrt 2 * 2 ^ (β + τ) * Real.sqrt B := by
          rw [hNbD]
          have : (2 : ℝ) ^ β ≤ 2 ^ β * 2 ^ τ := le_mul_of_one_le_right hD.le hb
          have : (0 : ℝ) ≤ Real.sqrt B := Real.sqrt_nonneg _
          gcongr
  have h1 : (2 : ℝ) ^ τ * Real.sqrt (2 ^ β * 2 ^ (β + 1) * B) =
      Real.sqrt 2 * 2 ^ (β + τ) * Real.sqrt B := by
    rw [hsq, hNbD]
    ring
  have hN : (0 : ℝ) ≤ 2 ^ (β + τ) * Real.sqrt B := by positivity
  have hbB : (0 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ 2 * B := by positivity
  nlinarith

/-! ## Lemma 6's condition `g ≤ ‖H′‖/√(sℓ)` and the bound on `λ` -/

/-- The block bound of Lemma 5 meets the condition of Lemma 6's last clause (p. 23: "the bounds
… give `s_lζ log²(8N) ≤ D/C_A²`"). -/
lemma blockBound_le {CA h L8 D s ℓ ζ : ℝ} (hCA : 0 < CA) (hh : 0 ≤ h) (hL8 : 0 < L8) (hD : 0 < D)
    (hs : 1 ≤ s) (hℓ : 0 < ℓ) (hℓζ : ℓ ≤ ζ) (hk : s * ζ * L8 ^ 2 ≤ D / CA ^ 2) :
    CA * h / Real.sqrt D * L8 ≤ h / Real.sqrt (s * ℓ) := by
  have hs0 : 0 < s := by linarith
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hsl : 0 < Real.sqrt (s * ℓ) := Real.sqrt_pos.2 (by positivity)
  have key : CA * L8 * Real.sqrt (s * ℓ) ≤ Real.sqrt D := by
    have he : CA * L8 * Real.sqrt (s * ℓ) = Real.sqrt ((CA * L8) ^ 2 * (s * ℓ)) := by
      rw [Real.sqrt_mul (sq_nonneg (CA * L8)) (s * ℓ),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ CA * L8)]
    rw [he]
    apply Real.sqrt_le_sqrt
    have h1 : s * ℓ * L8 ^ 2 ≤ s * ζ * L8 ^ 2 := by gcongr
    have h2 : CA ^ 2 * (s * ζ * L8 ^ 2) ≤ D := by
      rw [le_div_iff₀ (by positivity)] at hk
      linarith
    nlinarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hsD hsl]
  nlinarith

/-- `s · 4h√(ℓ/s) = 4h√(sℓ)`. -/
lemma s_mul_sqrt_div {h ℓ s : ℝ} (hs : 0 < s) :
    s * (4 * h * Real.sqrt (ℓ / s)) = 4 * h * Real.sqrt (s * ℓ) := by
  have : s * Real.sqrt (ℓ / s) = Real.sqrt (s * ℓ) := by
    have hx : s * ℓ = s ^ 2 * (ℓ / s) := by
      field_simp
    rw [hx, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  calc s * (4 * h * Real.sqrt (ℓ / s)) = 4 * h * (s * Real.sqrt (ℓ / s)) := by ring
    _ = 4 * h * Real.sqrt (s * ℓ) := by rw [this]

/-! ## `N_q = O(sn²)` and the last step of (E9) -/

/-- **`N_q = O(sn²)`** (p. 23): from Lemma 4's bound `N_q ≤ C(λ²/ε² log(2N/δ) + λ²/ε)` at
`ε = e/2`, `δ = 1/4`, with `λ ≤ 4a√(sζ)` and `a ≤ 8πe`. -/
lemma nq_bound {C Nq lam a e s : ℝ} (n : ℕ) (hlam : 0 ≤ lam) (hlam' : lam ≤ 4 * a * Real.sqrt (s * zeta n))
    (ha : 0 ≤ a) (hae : a ≤ 8 * Real.pi * e) (he : 0 < e) (he' : e ≤ 1 / 4) (hs : 1 ≤ s)
    (hNq : Nq ≤ C * (lam ^ 2 / (e / 2) ^ 2 * Real.log (8 * 2 ^ n) + lam ^ 2 / (e / 2))) :
    Nq ≤ 1000000 * |C| * s * ((n : ℝ) + 1) ^ 2 := by
  have hz := zeta_le' n
  have hz0 := (zeta_pos n).le
  have hl := log_eight_le n
  have hl0 := (log_eight_pos n).le
  have hpi : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he2 : 0 < e / 2 := by linarith
  -- `λ² ≤ 16a²sζ ≤ 1024π²e²sζ`
  have hlam2 : lam ^ 2 ≤ 1024 * Real.pi ^ 2 * e ^ 2 * (s * zeta n) := by
    have h1 : lam ^ 2 ≤ 16 * a ^ 2 * (s * zeta n) := by
      have hsz : 0 ≤ s * zeta n := by positivity
      calc lam ^ 2 ≤ (4 * a * Real.sqrt (s * zeta n)) ^ 2 := pow_le_pow_left₀ hlam hlam' 2
        _ = 16 * a ^ 2 * (s * zeta n) := by
            rw [mul_pow, Real.sq_sqrt hsz]
            ring
    have h2 : a ^ 2 ≤ 64 * Real.pi ^ 2 * e ^ 2 := by
      calc a ^ 2 ≤ (8 * Real.pi * e) ^ 2 := pow_le_pow_left₀ ha hae 2
        _ = 64 * Real.pi ^ 2 * e ^ 2 := by ring
    have hsz : 0 ≤ s * zeta n := by positivity
    nlinarith
  set X := lam ^ 2 / (e / 2) ^ 2 with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ 4096 * Real.pi ^ 2 * (s * zeta n) := by
    rw [hXdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hY : lam ^ 2 / (e / 2) ≤ X / 8 := by
    have : lam ^ 2 / (e / 2) = X * (e / 2) := by
      rw [hXdef]
      field_simp
    rw [this]
    have : e / 2 ≤ 1 / 8 := by linarith
    nlinarith
  have hsum : X * Real.log (8 * 2 ^ n) + lam ^ 2 / (e / 2) ≤
      4096 * Real.pi ^ 2 * (s * zeta n) * ((n : ℝ) + 4) := by
    have : X * Real.log (8 * 2 ^ n) + X / 8 ≤ X * ((n : ℝ) + 4) := by nlinarith
    have h4 : (0 : ℝ) ≤ (n : ℝ) + 4 := by positivity
    calc X * Real.log (8 * 2 ^ n) + lam ^ 2 / (e / 2) ≤ X * ((n : ℝ) + 4) := by linarith
      _ ≤ 4096 * Real.pi ^ 2 * (s * zeta n) * ((n : ℝ) + 4) := by gcongr
  have hsz : s * zeta n * ((n : ℝ) + 4) ≤ 24 * s * ((n : ℝ) + 1) ^ 2 := by
    have : zeta n * ((n : ℝ) + 4) ≤ 24 * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 ≤ X * Real.log (8 * 2 ^ n) + lam ^ 2 / (e / 2) := by positivity
  calc Nq ≤ C * (X * Real.log (8 * 2 ^ n) + lam ^ 2 / (e / 2)) := hNq
    _ ≤ |C| * (X * Real.log (8 * 2 ^ n) + lam ^ 2 / (e / 2)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    _ ≤ |C| * (4096 * Real.pi ^ 2 * (s * zeta n) * ((n : ℝ) + 4)) := by gcongr
    _ ≤ |C| * (4096 * 10 * (24 * s * ((n : ℝ) + 1) ^ 2)) := by
        have h1 : 4096 * Real.pi ^ 2 * (s * zeta n) * ((n : ℝ) + 4) ≤
            4096 * 10 * (24 * s * ((n : ℝ) + 1) ^ 2) := by
          have hsz' : 0 ≤ s * zeta n * ((n : ℝ) + 4) := by positivity
          calc 4096 * Real.pi ^ 2 * (s * zeta n) * ((n : ℝ) + 4)
              = 4096 * Real.pi ^ 2 * (s * zeta n * ((n : ℝ) + 4)) := by ring
            _ ≤ 4096 * 10 * (s * zeta n * ((n : ℝ) + 4)) := by gcongr
            _ ≤ 4096 * 10 * (24 * s * ((n : ℝ) + 1) ^ 2) := by gcongr
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ ≤ 1000000 * |C| * s * ((n : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ |C| * s * ((n : ℝ) + 1) ^ 2 := by positivity
        nlinarith

/-- **The last step of (E9)** (p. 24: "by bounding the weighted-time sum by `4∑_kα_k^{(l)}` and
applying Eqs. (E1) and (E8) with `a_l ≤ 8πε_l`"): `16πb2^{−B} · 36C_Aa√D log(8N) ≤ e/2`. -/
lemma e9_last {CA a e : ℝ} {β τ B : ℕ} (hCA : 0 ≤ CA) (ha : 0 ≤ a) (hae : a ≤ 8 * Real.pi * e)
    (hE1 : 9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) /
      2 ^ B ≤ 1 / ((2 : ℝ) ^ (β + τ)) ^ 2) :
    16 * Real.pi * 2 ^ τ / 2 ^ B *
        (36 * CA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ))) ≤ e / 2 := by
  set X := CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) / 2 ^ B with hXdef
  have hL := (log_eight_pos (β + τ)).le
  have hX0 : 0 ≤ X := by positivity
  have hN : 1 / ((2 : ℝ) ^ (β + τ)) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h1 : 9216 * Real.pi ^ 2 * X ≤ 1 := by
    have : 9216 * Real.pi ^ 2 * X = 9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) *
        Real.log (8 * 2 ^ (β + τ)) / 2 ^ B := by rw [hXdef]; ring
    linarith
  have heq : 16 * Real.pi * 2 ^ τ / 2 ^ B *
      (36 * CA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ))) = 576 * Real.pi * a * X := by
    rw [hXdef]
    ring
  rw [heq]
  have hpi := Real.pi_pos
  have h2 : 576 * Real.pi * a * X ≤ 576 * Real.pi * (8 * Real.pi * e) * X := by gcongr
  have h3 : 576 * Real.pi * (8 * Real.pi * e) * X = e / 2 * (9216 * Real.pi ^ 2 * X) := by ring
  have he : 0 ≤ e := by
    have : 0 ≤ 8 * Real.pi * e := le_trans ha hae
    nlinarith
  nlinarith

end

end QAlgLib.LIUUSYN
