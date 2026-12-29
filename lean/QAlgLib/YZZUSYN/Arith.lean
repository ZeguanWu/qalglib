import QAlgLib.YZZUSYN.Basic
import QAlgLib.YZZUSYN.Errors
import QAlgLib.EXACTAMP.Statement

/-!
# YZZUSYN: the choice of `b` (109) and the counting of (106)–(110)

* `exists_k`: (109) says "choose `b = Θ(b⋆)`, `b⋆ = d^{1/2} L^{−1/4}`; such a choice exists when `L ≤ d`". The proof
  takes `b = 2^k`, the smallest power of two with `b ≥ b⋆`, that is the least `k` with `d² ≤ b⁴L`. For `n ≥ 2` and
  `1 ≤ L ≤ d` it has `1 ≤ k ≤ n − 1`, and with `D = 2^r`, `r = n − k`: `D² ≤ b²L < 16D²`. This choice is listed for
  the owner's check in `items/YZZUSYN/ITEM.md`.
* `rho_le_two_pow`, `rho_le_sqrt`, `Q_bounds`, `Q_le_three_rho`: `ρ = Dg ≤ D`, `ρ ≤ C_flat (n + 1) √D ≤ 24 n √D`,
  and (A3) at `c = 1/ρ`: `ρ ≤ Q ≤ πρ/2 + 2 ≤ 3ρ` (67)–(69).
* `logb_inv_delta_le`, `logb_Q_le`, `dilCost_le`: the logarithms of (106) and (108) are `O(L)`.
* `bigX_pow_eight`, `key_bounds`, `b2L_le`: with `X = d^{5/4} L^{5/8}`, `√D (d√L + b²L) ≤ 4X` and
  `b²L ≤ 4d√L` — the two cases of (110), `√D d√L = O(X)` and `√D b²L = O(X)`.
-/

namespace QAlgLib.YZZUSYN

noncomputable section

/-! ## The choice of `k` -/

/-- **The choice of `b = 2^k` in (109)**: the least `k` with `d² ≤ b⁴L`. For `n ≥ 2` and `1 ≤ L ≤ 2^n` it has
`1 ≤ k ≤ n − 1`, and with `r = n − k`, `D = 2^r`: `D² ≤ b²L < 16D²`. -/
theorem exists_k {n : ℕ} {L : ℝ} (hn : 2 ≤ n) (hL1 : 1 ≤ L) (hLd : L ≤ 2 ^ n) :
    ∃ r k : ℕ, 1 ≤ r ∧ 1 ≤ k ∧ r + k = n ∧
      ((2 : ℝ) ^ r) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 * L ∧ ((2 : ℝ) ^ k) ^ 2 * L < 16 * ((2 : ℝ) ^ r) ^ 2 := by
  classical
  have hex : ∃ k : ℕ, ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 4 * L := by
    refine ⟨n, ?_⟩
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    calc ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      _ = ((2 : ℝ) ^ n) ^ 4 * 1 := (mul_one _).symm
      _ ≤ ((2 : ℝ) ^ n) ^ 4 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
  have hspec : ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ Nat.find hex) ^ 4 * L := Nat.find_spec hex
  have h4 : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  -- `k ≥ 1`: `k = 0` would need `d² ≤ L ≤ d`
  have hk1 : 1 ≤ Nat.find hex := by
    by_contra h
    have h0 : Nat.find hex = 0 := by omega
    rw [h0, pow_zero, one_pow, one_mul] at hspec
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  -- `k ≤ n − 1`: `k = n − 1` already satisfies `d² ≤ b⁴L`
  have hkn : Nat.find hex ≤ n - 1 := by
    refine Nat.find_min' hex ?_
    show ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ (n - 1)) ^ 4 * L
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, show (2 : ℝ) ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j]
    have h2 : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ one_le_two (by omega)
    have h3 : (4 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith
    calc ((2 : ℝ) ^ j * 2) ^ 2 = 4 * ((2 : ℝ) ^ j) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ j) ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ((2 : ℝ) ^ j) ^ 4 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ j) ^ 4 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
  -- minimality: `k − 1` fails, so `b⁴L < 16d²`
  have hmin : ((2 : ℝ) ^ Nat.find hex) ^ 4 * L < 16 * ((2 : ℝ) ^ n) ^ 2 := by
    have h := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push_neg at h
    obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hi, Nat.add_sub_cancel] at h
    rw [hi, show (2 : ℝ) ^ (i + 1) = 2 ^ i * 2 from pow_succ 2 i]
    calc ((2 : ℝ) ^ i * 2) ^ 4 * L = 16 * (((2 : ℝ) ^ i) ^ 4 * L) := by ring
      _ < 16 * ((2 : ℝ) ^ n) ^ 2 := by linarith
  generalize Nat.find hex = k at hspec hk1 hkn hmin
  have hd : (2 : ℝ) ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hb : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
  refine ⟨n - k, k, by omega, hk1, by omega, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hb
    calc ((2 : ℝ) ^ (n - k)) ^ 2 * ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ n) ^ 2 := by rw [hd]; ring
      _ ≤ ((2 : ℝ) ^ k) ^ 4 * L := hspec
      _ = ((2 : ℝ) ^ k) ^ 2 * L * ((2 : ℝ) ^ k) ^ 2 := by ring
  · refine lt_of_mul_lt_mul_right ?_ hb.le
    calc ((2 : ℝ) ^ k) ^ 2 * L * ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ k) ^ 4 * L := by ring
      _ < 16 * ((2 : ℝ) ^ n) ^ 2 := hmin
      _ = 16 * ((2 : ℝ) ^ (n - k)) ^ 2 * ((2 : ℝ) ^ k) ^ 2 := by rw [hd]; ring

/-! ## `ρ` and `Q` -/

/-- **`ρ = Dg ≤ D`**, since `g ≤ 1` (p. 6). -/
lemma rho_le_two_pow (r k : ℕ) : BLOCKDIL.rho r k ≤ 2 ^ r := by
  rw [BLOCKDIL.rho]
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

/-- **`ρ ≤ C_flat (n + 1) √D ≤ 24 n √D`** for `n = r + k ≥ 1`, from `g ≤ C_flat √(b/d) log₂(2d)` (15). -/
lemma rho_le_sqrt (r k : ℕ) (hn : 1 ≤ r + k) :
    BLOCKDIL.rho r k ≤ 24 * ((r + k : ℕ) : ℝ) * √((2 : ℝ) ^ r) := by
  have hl := Real.log_two_lt_d9
  have hs : (2 : ℝ) ^ r * (√((2 : ℝ) ^ r))⁻¹ = √((2 : ℝ) ^ r) := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  have hs0 : 0 ≤ √((2 : ℝ) ^ r) := Real.sqrt_nonneg _
  have hn' : (1 : ℝ) ≤ ((r + k : ℕ) : ℝ) := by exact_mod_cast hn
  rw [BLOCKDIL.rho, BLOCKFLAT.flatBound, BLOCKDIL.sqrt_div_eq, BLOCKDIL.logb_two_mul_two_pow]
  calc (2 : ℝ) ^ r * min 1 (BLOCKFLAT.Cflat * (√((2 : ℝ) ^ r))⁻¹ * (((r + k : ℕ) : ℝ) + 1))
      ≤ (2 : ℝ) ^ r * (BLOCKFLAT.Cflat * (√((2 : ℝ) ^ r))⁻¹ * (((r + k : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = BLOCKFLAT.Cflat * (((r + k : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ r * (√((2 : ℝ) ^ r))⁻¹) := by ring
    _ = BLOCKFLAT.Cflat * (((r + k : ℕ) : ℝ) + 1) * √((2 : ℝ) ^ r) := by rw [hs]
    _ ≤ 24 * ((r + k : ℕ) : ℝ) * √((2 : ℝ) ^ r) := by
        refine mul_le_mul_of_nonneg_right ?_ hs0
        have h1 : Real.log 2 * (((r + k : ℕ) : ℝ) + 1) ≤ 0.6931471808 * (((r + k : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hl.le (by linarith)
        rw [BLOCKFLAT.Cflat]
        linarith

/-- **(A3) at `c = 1/ρ`** (p. 6, (69)): `ρ ≤ Q ≤ πρ/2 + 2`. -/
lemma Q_bounds {r k Q : ℕ} {P : Polynomial ℂ} (h : EXACTAMP.IsResponse (BLOCKDIL.rho r k)⁻¹ Q P) :
    BLOCKDIL.rho r k ≤ Q ∧ (Q : ℝ) ≤ Real.pi * BLOCKDIL.rho r k / 2 + 2 := by
  have h1 := h.2.1
  have h2 := h.2.2.1
  rw [one_div, inv_inv] at h1
  have e : Real.pi / (2 * (BLOCKDIL.rho r k)⁻¹) = Real.pi * BLOCKDIL.rho r k / 2 := by
    rw [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [e] at h2
  exact ⟨h1, h2⟩

/-- `Q ≤ πρ/2 + 2 ≤ 3ρ` when `ρ ≥ 2` (`r ≥ 1`). -/
lemma Q_le_three_rho {r k Q : ℕ} {P : Polynomial ℂ} (hr : 1 ≤ r)
    (h : EXACTAMP.IsResponse (BLOCKDIL.rho r k)⁻¹ Q P) : (Q : ℝ) ≤ 3 * BLOCKDIL.rho r k := by
  have hρ := BLOCKDIL.two_le_rho (k := k) hr
  have h2 := (Q_bounds h).2
  have hpi : Real.pi * BLOCKDIL.rho r k ≤ 3.15 * BLOCKDIL.rho r k :=
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by linarith)
  linarith

/-! ## The logarithms -/

lemma logb_two_pow_mul (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (2 ^ m * x) = m + Real.logb 2 x := by
  rw [Real.logb_mul (pow_ne_zero m two_ne_zero) hx.ne', Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]

/-- **`log₂(1/δ) ≤ 2L + 8`** for `δ = ε²/(36Q²)` (100) and `Q ≤ 2d`. -/
lemma logb_inv_delta_le {n : ℕ} {ε Q : ℝ} (hε : 0 < ε) (hQ0 : 0 < Q) (hQ : Q ≤ 2 * 2 ^ n) :
    Real.logb 2 (1 / (ε ^ 2 / (36 * Q ^ 2))) ≤ 2 * bigL n ε + 8 := by
  have hQ2 : Q ^ 2 ≤ (2 * 2 ^ n) ^ 2 := pow_le_pow_left₀ hQ0.le hQ 2
  have e : (2 : ℝ) ^ (2 * n + 8) = 256 * ((2 : ℝ) ^ n) ^ 2 := by ring
  have hle : 1 / (ε ^ 2 / (36 * Q ^ 2)) ≤ 2 ^ (2 * n + 8) * (1 / ε) ^ 2 := by
    rw [one_div_div, div_pow, one_pow, mul_one_div, e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg ((2 : ℝ) ^ n)]
  calc Real.logb 2 (1 / (ε ^ 2 / (36 * Q ^ 2))) ≤ Real.logb 2 (2 ^ (2 * n + 8) * (1 / ε) ^ 2) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hle
    _ = 2 * bigL n ε + 8 := by
        rw [logb_two_pow_mul (2 * n + 8) (x := (1 / ε) ^ 2) (by positivity), Real.logb_pow, bigL]
        push_cast
        ring

/-- **`log₂(Q/η) ≤ L + 2`** for `η = ε/2` and `Q ≤ 2d` (the logarithm of (96) in (106)). -/
lemma logb_Q_le {n : ℕ} {ε Q : ℝ} (hε : 0 < ε) (hQ0 : 0 < Q) (hQ : Q ≤ 2 * 2 ^ n) :
    Real.logb 2 (Q / (ε / 2)) ≤ bigL n ε + 2 := by
  have hle : Q / (ε / 2) ≤ 2 ^ (n + 2) * (1 / ε) := by
    rw [div_div_eq_mul_div, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hε.le
    rw [pow_add]
    linarith
  calc Real.logb 2 (Q / (ε / 2)) ≤ Real.logb 2 (2 ^ (n + 2) * (1 / ε)) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hle
    _ = bigL n ε + 2 := by
        rw [logb_two_pow_mul (n + 2) (x := 1 / ε) (by positivity), bigL]
        push_cast
        ring

/-- **The cost (64) is `O(d√L + b²L)`**: `dilCost ≤ 6(d√L + b²L)` when `0 ≤ k + log₂(1/δ) ≤ 6L`. -/
lemma dilCost_le {n k : ℕ} {δ L : ℝ} (hL : 0 ≤ L) (h0 : 0 ≤ (k : ℝ) + Real.logb 2 (1 / δ))
    (h6 : (k : ℝ) + Real.logb 2 (1 / δ) ≤ 6 * L) :
    BLOCKDIL.dilCost n k δ ≤ 6 * ((2 : ℝ) ^ n * √L + ((2 : ℝ) ^ k) ^ 2 * L) := by
  have hs : √((k : ℝ) + Real.logb 2 (1 / δ)) ≤ 6 * √L := by
    calc √((k : ℝ) + Real.logb 2 (1 / δ)) ≤ √(6 ^ 2 * L) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 6 * √L := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [BLOCKDIL.dilCost]
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 ^ n)
  have h2 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2)
  linarith

/-! ## The two cases of (110) -/

/-- `X⁸ = d^{10} L⁵` for `X = d^{5/4} L^{5/8}`. -/
lemma bigX_pow_eight (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ((2 : ℝ) ^ (5 * (n : ℝ) / 4) * L ^ ((5 : ℝ) / 8)) ^ 8 = ((2 : ℝ) ^ n) ^ 10 * L ^ 5 := by
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul_natCast hL]
  have e1 : 5 * (n : ℝ) / 4 * ((8 : ℕ) : ℝ) = ((10 * n : ℕ) : ℝ) := by push_cast; ring
  have e2 : (5 : ℝ) / 8 * ((8 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- **The two cases of (110)**, through eighth powers: with `t = b²L` and `X⁸ = D^{10} t⁵`, `D² ≤ t` gives
`√D · d√L ≤ X` and `t ≤ 16D²` gives `√D · b²L ≤ 3X` (`16³ ≤ 3⁸`). -/
lemma key_bounds {D b L s X : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hL : 0 ≤ L) (hs : s ^ 2 = D) (hs0 : 0 ≤ s)
    (hX0 : 0 ≤ X) (hX : X ^ 8 = D ^ 10 * (b ^ 2 * L) ^ 5)
    (h1 : D ^ 2 ≤ b ^ 2 * L) (h2 : b ^ 2 * L ≤ 16 * D ^ 2) :
    s * (D * b) * √L ≤ X ∧ s * (b ^ 2 * L) ≤ 3 * X := by
  have hL2 : (√L) ^ 2 = L := Real.sq_sqrt hL
  have ht0 : 0 ≤ b ^ 2 * L := by positivity
  constructor
  · refine le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) hX0 ?_
    calc (s * (D * b) * √L) ^ 8 = (s ^ 2) ^ 4 * (D * b) ^ 8 * ((√L) ^ 2) ^ 4 := by ring
      _ = D ^ 10 * (b ^ 2 * L) ^ 4 * D ^ 2 := by rw [hs, hL2]; ring
      _ ≤ D ^ 10 * (b ^ 2 * L) ^ 4 * (b ^ 2 * L) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = X ^ 8 := by rw [hX]; ring
  · refine le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) (by positivity) ?_
    have h3 : (b ^ 2 * L) ^ 3 ≤ (16 * D ^ 2) ^ 3 := pow_le_pow_left₀ ht0 h2 3
    have hP : 0 ≤ D ^ 10 * (b ^ 2 * L) ^ 5 := by positivity
    calc (s * (b ^ 2 * L)) ^ 8 = (s ^ 2) ^ 4 * (b ^ 2 * L) ^ 5 * (b ^ 2 * L) ^ 3 := by ring
      _ = D ^ 4 * (b ^ 2 * L) ^ 5 * (b ^ 2 * L) ^ 3 := by rw [hs]
      _ ≤ D ^ 4 * (b ^ 2 * L) ^ 5 * (16 * D ^ 2) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4096 * (D ^ 10 * (b ^ 2 * L) ^ 5) := by ring
      _ ≤ 3 ^ 8 * (D ^ 10 * (b ^ 2 * L) ^ 5) := mul_le_mul_of_nonneg_right (by norm_num) hP
      _ = (3 * X) ^ 8 := by rw [mul_pow 3 X 8, hX]

/-- **`b²L ≤ 4d√L`** when `b²L < 16D²` and `d = Db`: so `d√L + b²L ≤ 5d√L`, the ancilla count of (110). -/
lemma b2L_le {D b L : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hL : 0 ≤ L) (h : b ^ 2 * L < 16 * D ^ 2) :
    b ^ 2 * L ≤ 4 * (D * b) * √L := by
  have hL2 : (√L) ^ 2 = L := Real.sq_sqrt hL
  have h1 : b * √L < 4 * D := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    calc (b * √L) ^ 2 = b ^ 2 * L := by rw [mul_pow, hL2]
      _ < 16 * D ^ 2 := h
      _ = (4 * D) ^ 2 := by ring
  calc b ^ 2 * L = b ^ 2 * (√L) ^ 2 := by rw [hL2]
    _ = (b * √L) * (b * √L) := by ring
    _ ≤ (4 * D) * (b * √L) := mul_le_mul_of_nonneg_right h1.le (by positivity)
    _ = 4 * (D * b) * √L := by ring

end

end QAlgLib.YZZUSYN
