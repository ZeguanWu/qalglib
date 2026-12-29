import QAlgLib.LIUSELECT.Query3

/-!
# LIUSELECT, part 3: Lemma 7's cost, Eq. (14) (proof)

Liu26 Lemma 7 (p. 8) with its compilation (p. 17): the address permutation `Π` costs two lookups
(Lemma 1) with `r = 1 + log₂(Dm)` output bits, `O(√(Dm log(2Dm)))` T gates and ancillas; `SELECT`
costs, by Lemma 2 with `n = log₂(Dm) + 1 + log₂ b` and `k = 1 + log₂ b` (and one more control
qubit for the controlled query), `O(2^{(n+k)/2} √(k + log₂(1/η)) + 4^k (k + log₂(1/η)))` T gates and
ancillas, which is `O(b√(DmΛ) + b²Λ)` with `Λ = k + log₂(1/η) = log₂(2b) + log₂(1/η)`.

* `lam7_eq`, `two_lt_lam7`: `Λ = (1 + log₂ b) + log₂(1/η) > 2` for `η < 1/2`.
* `ucuBound_le`: Lemma 2's bound at `c = 1 + log₂(Dm)` control qubits and `k = 1 + log₂ b` target
  qubits is at most `4 · bound14L`.
* `lemma7Cost`: Lemma 7's cost.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The bounds -/

/-- `Λ = log₂(2b) + log₂(1/η) = (1 + log₂ b) + log₂(1/η)`. -/
lemma lam7_eq (τ : ℕ) (η : ℝ) : lam7 τ η = ((1 + τ : ℕ) : ℝ) + Real.logb 2 (1 / η) := by
  have h : Real.logb 2 (2 * 2 ^ τ) = ((1 + τ : ℕ) : ℝ) := by
    rw [← pow_succ', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  rw [lam7, h]

lemma two_lt_lam7 (τ : ℕ) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) : 2 < lam7 τ η := by
  have h2 : 1 < Real.logb 2 (1 / η) := by
    have h3 : Real.logb 2 2 < Real.logb 2 (1 / η) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by rw [lt_div_iff₀ hη]; linarith)
    rwa [Real.logb_self_eq_one (by norm_num)] at h3
  rw [lam7_eq]
  push_cast
  have : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  linarith

lemma sqrt_two_rpow3 (a : ℝ) : Real.sqrt ((2 : ℝ) ^ a) = 2 ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- **Lemma 2's bound for `SELECT`**: with `c = 1 + log₂(Dm)` control qubits (the control and the
address) and `k = 1 + log₂ b` target qubits, `2^{(c+2k)/2}√Λ + 4^k Λ = 2√2·b√(DmΛ) + 4b²Λ`, at most
four times Eq. (14). -/
lemma ucuBound_le (σ β τ : ℕ) {η : ℝ} (hΛ : 0 ≤ lam7 τ η) :
    0 ≤ TANUCU.ucuBound ((1 + (σ + β)) + (1 + τ)) (1 + τ) η ∧
      TANUCU.ucuBound ((1 + (σ + β)) + (1 + τ)) (1 + τ) η ≤ 4 * bound14L σ β τ (lam7 τ η) := by
  have hb : (0 : ℝ) ≤ 2 ^ τ := by positivity
  have hX : (0 : ℝ) ≤ 2 ^ β * 2 ^ σ := by positivity
  have hexp : ((((1 + (σ + β)) + (1 + τ) : ℕ) : ℝ) + ((1 + τ : ℕ) : ℝ)) =
      ((3 + σ + β + 2 * τ : ℕ) : ℝ) := by
    push_cast
    ring
  have hpow : (2 : ℝ) ^ (((3 + σ + β + 2 * τ : ℕ) : ℝ)) =
      8 * (((2 : ℝ) ^ τ) ^ 2 * (2 ^ β * 2 ^ σ)) := by
    rw [Real.rpow_natCast]
    ring
  have h4 : (4 : ℝ) ^ (1 + τ) = 4 * ((2 : ℝ) ^ τ) ^ 2 := by
    rw [← pow_mul, pow_add, pow_one, mul_comm τ 2, pow_mul]
    norm_num
  have key : Real.sqrt (8 * (((2 : ℝ) ^ τ) ^ 2 * (2 ^ β * 2 ^ σ))) * Real.sqrt (lam7 τ η) =
      Real.sqrt 8 * (2 ^ τ * Real.sqrt (2 ^ β * 2 ^ σ * lam7 τ η)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_mul (pow_nonneg hb 2),
      Real.sqrt_sq hb, Real.sqrt_mul hX]
    ring
  have h83 : Real.sqrt 8 ≤ 3 := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h9]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hT : 0 ≤ (2 : ℝ) ^ τ * Real.sqrt (2 ^ β * 2 ^ σ * lam7 τ η) :=
    mul_nonneg hb (Real.sqrt_nonneg _)
  have hS := Real.sqrt_nonneg ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))
  have hB2 : 0 ≤ ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η := mul_nonneg (pow_nonneg hb 2) hΛ
  have h8 := Real.sqrt_nonneg 8
  have hm := mul_le_mul_of_nonneg_right h83 hT
  have h8T := mul_nonneg h8 hT
  unfold TANUCU.ucuBound bound14L
  rw [← lam7_eq τ η, ← sqrt_two_rpow3, hexp, hpow, key, h4]
  constructor
  · linarith
  · linarith

/-! ## Lemma 7's cost -/

/-- **Liu26 Lemma 7's cost, Eq. (14)** (p. 8, with the compilation on p. 17): `U_K`, `U_K†` and
their singly controlled versions to error `η` with `O(b√(DmΛ) + b²Λ + √(Dm log(2Dm)))` T gates and
ancillas. Lemma 2 is Tan's Lemma 4.3 (item TANUCU), proved from the flagged worst-case
single-qubit Clifford+T approximation. -/
theorem lemma7Cost (hCT : FLAGGED.SingleQubitCliffordTApprox) : Lemma7Cost := by
  obtain ⟨C₀, hC₀⟩ := TANUCU.statement hCT
  obtain ⟨cL, hcL, hlk⟩ := lookup_placed
  refine ⟨8 * cL + 4 * max C₀ 0 + 4,
    fun σ β τ K g hK0 hK hg hblk hcol row hrow η hη0 hη1 => ?_⟩
  obtain ⟨-, hrest⟩ := lemma7C σ β τ K g hK0 hK hg hblk hcol
  obtain ⟨hq, hV, -⟩ := hrest row hrow
  obtain ⟨AP, _, hAP, ℓP, hℓP, hLP⟩ := hlk (1 + (σ + β)) (1 + (σ + β)) (by omega)
  obtain ⟨ℓS, MS, hℓS, hMS, hS⟩ :=
    epsApprox_ctrlSelect (σ := σ) (β := β) (τ := τ) (V := dilTab K g row) hC₀ hV hη0
      (by linarith)
  have hP := epsApprox_ctrlPerm (σ := σ) (β := β) (τ := τ) (q := addrMap row) hq hLP
    (M := (Fintype.card (Wk9 σ β AP Empty) + 1) + (1 + MS)) (by omega)
  have hQ := epsApprox_ctrl_uK (V := dilTab K g row) (q := addrMap row) hV hq hP
    (hS _ (by omega))
  obtain ⟨h1, h2, h3, h4⟩ := four_queries (uK_mem hV hq) hQ
  -- the bounds
  have hΛ := two_lt_lam7 τ hη0 hη1
  obtain ⟨hu0, hu⟩ := ucuBound_le σ β τ (η := η) (by linarith)
  have hb1 : (1 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hT0 : 0 ≤ (2 : ℝ) ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * lam7 τ η) := by positivity
  have hS0 := Real.sqrt_nonneg ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))
  have hB2 : lam7 τ η ≤ ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η := le_mul_of_one_le_left (by linarith) hb1
  have hbnd2 : 2 ≤ bound14L σ β τ (lam7 τ η) := by
    unfold bound14L
    linarith
  have hSb : Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ)) ≤
      bound14L σ β τ (lam7 τ η) := by
    unfold bound14L
    linarith
  obtain ⟨hl1, hl2⟩ := lookup_aux σ β (1 + (σ + β)) le_rfl
  have hlook : Real.sqrt (((1 + (σ + β) : ℕ) : ℝ) * 2 ^ (1 + (σ + β))) +
      ((1 + (σ + β) : ℕ) : ℝ) ≤ 4 * bound14L σ β τ (lam7 τ η) := by
    linarith
  have hlkC := mul_le_mul_of_nonneg_left hlook hcL
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hucuC : C₀ * TANUCU.ucuBound ((1 + (σ + β)) + (1 + τ)) (1 + τ) η ≤
      max C₀ 0 * (4 * bound14L σ β τ (lam7 τ η)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0).trans (mul_le_mul_of_nonneg_left hu hC0)
  have hcb : 0 ≤ cL * bound14L σ β τ (lam7 τ η) := mul_nonneg hcL (by linarith)
  have hT : ((ℓS + 2 * ℓP : ℕ) : ℝ) ≤
      (8 * cL + 4 * max C₀ 0 + 4) * bound14L σ β τ (lam7 τ η) := by
    push_cast
    linarith
  have hcard : Fintype.card (Wk9 σ β AP Empty) = ((1 + (σ + β)) + Fintype.card AP) + 1 := by
    simp only [Wk9, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_eq_zero,
      add_zero]
  have hc : (Fintype.card (Wk9 σ β AP Empty) : ℝ) =
      ((1 + (σ + β) : ℕ) : ℝ) + Fintype.card AP + 1 := by
    rw [hcard]
    push_cast
    ring
  have hA : ((1 + ((Fintype.card (Wk9 σ β AP Empty) + 1) + (1 + MS)) : ℕ) : ℝ) ≤
      (8 * cL + 4 * max C₀ 0 + 4) * bound14L σ β τ (lam7 τ η) := by
    push_cast
    rw [hc]
    linarith
  exact ⟨⟨_, _, h1, hT, hA⟩, ⟨_, _, h2, hT, hA⟩, ⟨_, _, h3, hT, hA⟩, ⟨_, _, h4, hT, hA⟩⟩

end

end QAlgLib.LIUSELECT
