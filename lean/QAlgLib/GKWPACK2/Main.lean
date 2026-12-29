import QAlgLib.GKWPACK2.Statement
import QAlgLib.GKWPACK2.Net
import QAlgLib.GKWPACK.Phase

/-!
# GKWPACK2: Fact 4.16 for every small `ε`, and the item's statement

The proof of Fact 4.16 (GKW24 p. 28) with the packing taken from the flagged covering bound
(`items/GKWPACK2/ITEM.md`, R4), for `n ≥ 1` and `0 < ε ≤ ε₀`. Let `c₀` be the constant of
`exists_sep_qubits`, `c = min(c₀, 1)`, `ε₀ = (c/10)²` and `x = 1/ε`, so `(10/c)² ≤ x`:

1. Packing (`exists_sep_qubits`, at radius `r = 10ε ≤ 1/10`): `M = ⌊(c/(10ε))^{4^n}⌋` unitaries
   pairwise more than `10ε` apart in normalized Hilbert–Schmidt distance; `M ≤ (c₀/(10ε))^{4^n}`
   because `c ≤ c₀`.
2. Selection (item GKWPACK's `card_close_le` and `exists_indep`, the proof of Fact 4.15 with Fact
   4.14, which the printed proof reuses: "The remaining proof is the same as Fact 4.15"): with
   `L = ⌈2/ε⌉`, a subfamily of `N ≥ M/(L + 1)` unitaries whose Choi states are pairwise at trace
   distance at least `ε`.
3. Counting: `c/(10ε) = cx/10 ≥ √x` because `√x ≥ 10/c`, so `M + 1 > x^{4^n/2}`; with `L + 1 ≤ 4x`
   and `x^{(3/8)4^n − 1} ≥ √x ≥ 10` (here `n ≥ 1`), `x^{4^n/8} ≤ N`; and `N ≤ M ≤ x^{4^n}`
   because `c ≤ 1`.

So `c₁ = 1/8`, `c₂ = 1`, `ε₀ = (min(c₀, 1)/10)²`, with `c₀` the flagged result's constant.
-/

namespace QAlgLib.GKWPACK2

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE

noncomputable section

/-- **Fact 4.16** (p. 28) for `n ≥ 1` and every `0 < ε ≤ ε₀`, under the flagged lower bound on the
covering numbers of the unitary group, with `c₁ = 1/8`, `c₂ = 1` and `ε₀ = (min(c₀, 1)/10)²`, `c₀`
the flagged result's constant. -/
theorem fact_4_16 (hcov : FLAGGED.UnitaryCoveringLowerBound) : Fact_4_16 := by
  obtain ⟨c₀, hc₀, hsep⟩ := exists_sep_qubits hcov
  obtain ⟨c, hc0, hc1, hcc⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ c₀ :=
    ⟨min c₀ 1, lt_min hc₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  refine ⟨1 / 8, 1, (c / 10) ^ 2, by norm_num, one_pos, by positivity, ?_⟩
  intro n hn ε hε hε₀
  -- `x = 1/ε`, with `(10/c)² ≤ x`, `100 ≤ x` and `10 ≤ 10/c ≤ √x`
  have hx0 : 0 < 1 / ε := by positivity
  have hxε : 1 / ε * ε = 1 := by field_simp
  have hxc : (10 / c) ^ 2 ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    calc (10 / c) ^ 2 * ε ≤ (10 / c) ^ 2 * (c / 10) ^ 2 :=
          mul_le_mul_of_nonneg_left hε₀ (by positivity)
      _ = 1 := by
          rw [← mul_pow, div_mul_div_comm, mul_comm (10 : ℝ) c, div_self (by positivity), one_pow]
  set x := 1 / ε with hxdef
  have h10c : 10 ≤ 10 / c := by
    rw [le_div_iff₀ hc0]
    linarith
  have hx100 : 100 ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h10c 2
    have h100 : (10 : ℝ) ^ 2 = 100 := by norm_num
    linarith
  have hx1 : 1 ≤ x := by linarith
  have hsx : 10 / c ≤ √x := (Real.le_sqrt' (by positivity)).2 hxc
  have hsx10 : 10 ≤ √x := le_trans h10c hsx
  -- the radius `r = 10ε ≤ 2`
  have hr0 : 0 < 10 * ε := by positivity
  have hr2 : 10 * ε ≤ 2 := by
    have hc10 : c / 10 ≤ 1 / 10 := div_le_div_of_nonneg_right hc1 (by norm_num)
    have h := pow_le_pow_left₀ (by positivity) hc10 2
    have h100 : ((1 : ℝ) / 10) ^ 2 = 1 / 100 := by norm_num
    linarith
  -- `√x ≤ c/(10ε)`
  have hcr : √x ≤ c / (10 * ε) := by
    have h1 : 10 ≤ c * √x := by
      rw [mul_comm]
      exact (div_le_iff₀ hc0).1 hsx
    have h3 : 10 * √x ≤ c * x := by
      calc 10 * √x ≤ c * √x * √x := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg x)
        _ = c * x := by rw [mul_assoc, Real.mul_self_sqrt hx0.le]
    rw [le_div_iff₀ hr0]
    calc √x * (10 * ε) = (10 * √x) * ε := by ring
      _ ≤ (c * x) * ε := mul_le_mul_of_nonneg_right h3 hε.le
      _ = c := by rw [mul_assoc, hxε, mul_one]
  -- step 1: the packing at radius `10ε`
  set M : ℕ := ⌊(c / (10 * ε)) ^ (4 ^ n)⌋₊ with hMdef
  have hB0 : 0 ≤ (c / (10 * ε)) ^ (4 ^ n) := by positivity
  have hMB : (M : ℝ) ≤ (c₀ / (10 * ε)) ^ (4 ^ n) :=
    (Nat.floor_le hB0).trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hcc hr0.le) _)
  obtain ⟨W, hW, hWsep⟩ := hsep n (10 * ε) hr0 hr2 M hMB
  have hsepW : ∀ j k, j ≠ k → 10 * ε ≤ GKWPACK.hsNorm (W j - W k) :=
    fun j k hjk => (hWsep j k hjk).le
  -- step 2: the selection
  set L : ℕ := ⌈2 / ε⌉₊ with hLdef
  have hL : 2 / ε ≤ (L : ℝ) := Nat.le_ceil _
  have hL2 : (L : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨S, -, hind, hcard⟩ := GKWPACK.exists_indep
    (fun j k : Fin M => traceDist (ketbra (choiState (W j))) (ketbra (choiState (W k))) < ε)
    (fun a b h => (GKWPACK.traceDist_choi_comm (hW b) (hW a)).trans_lt h) L Finset.univ
    (fun a _ => GKWPACK.card_close_le W hW hε hsepW hL a)
  have hcardM : (Finset.univ : Finset (Fin M)).card = M := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [hcardM] at hcard
  refine ⟨S.card, ?_, ?_, fun i => W (S.orderEmbOfFin rfl i), fun i => hW _, fun i i' hii' => ?_⟩
  · -- step 3: the lower bound `x^{4^n/8} ≤ N`
    have hXeq : x ^ ((1 / 2 : ℝ) * 4 ^ n) = (x ^ (1 / 2 : ℝ)) ^ (4 ^ n) := by
      have h := Real.rpow_mul_natCast hx0.le (1 / 2 : ℝ) (4 ^ n)
      push_cast at h
      exact h
    have hBX : x ^ ((1 / 2 : ℝ) * 4 ^ n) ≤ (c / (10 * ε)) ^ (4 ^ n) := by
      rw [hXeq, ← Real.sqrt_eq_rpow]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcr _
    have hYeq : x ^ ((1 / 2 : ℝ) * 4 ^ n) =
        x ^ ((1 / 8 : ℝ) * 4 ^ n) * (x * x ^ ((3 / 8 : ℝ) * 4 ^ n - 1)) := by
      have e : (1 / 2 : ℝ) * 4 ^ n = (1 / 8) * 4 ^ n + (1 + ((3 / 8) * 4 ^ n - 1)) := by ring
      rw [e, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
    have h4 : (4 : ℝ) ≤ 4 ^ n := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hZ : (10 : ℝ) ≤ x ^ ((3 / 8 : ℝ) * 4 ^ n - 1) := by
      calc (10 : ℝ) ≤ √x := hsx10
        _ = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
        _ ≤ x ^ ((3 / 8 : ℝ) * 4 ^ n - 1) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hY : 1 ≤ x ^ ((1 / 8 : ℝ) * 4 ^ n) := Real.one_le_rpow hx1 (by positivity)
    have hX10 : 10 * (x * x ^ ((1 / 8 : ℝ) * 4 ^ n)) ≤ x ^ ((1 / 2 : ℝ) * 4 ^ n) := by
      rw [hYeq]
      have hY0 : 0 ≤ x ^ ((1 / 8 : ℝ) * 4 ^ n) := by positivity
      calc 10 * (x * x ^ ((1 / 8 : ℝ) * 4 ^ n)) = x ^ ((1 / 8 : ℝ) * 4 ^ n) * (x * 10) := by ring
        _ ≤ x ^ ((1 / 8 : ℝ) * 4 ^ n) * (x * x ^ ((3 / 8 : ℝ) * 4 ^ n - 1)) := by gcongr
    have hxY : 1 ≤ x * x ^ ((1 / 8 : ℝ) * 4 ^ n) := one_le_mul_of_one_le_of_one_le hx1 hY
    have hMlt : (c / (10 * ε)) ^ (4 ^ n) < M + 1 := Nat.lt_floor_add_one _
    have hcardR : (M : ℝ) ≤ (L + 1) * S.card := by exact_mod_cast hcard
    have hL4 : (L : ℝ) + 1 ≤ 4 * x := by
      have : 2 / ε = 2 * x := by rw [hxdef]; ring
      linarith
    have hLN : ((L : ℝ) + 1) * S.card ≤ 4 * x * S.card :=
      mul_le_mul_of_nonneg_right hL4 (Nat.cast_nonneg _)
    have hfin : x * x ^ ((1 / 8 : ℝ) * 4 ^ n) < x * S.card := by linarith
    exact (lt_of_mul_lt_mul_left hfin hx0.le).le
  · -- the upper bound `N ≤ M ≤ x^{4^n}`
    have h1 : (S.card : ℝ) ≤ M := by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hcx : c / (10 * ε) ≤ x := by
      rw [hxdef, div_le_div_iff₀ hr0 hε]
      nlinarith
    have hpow := Real.rpow_natCast x (4 ^ n)
    push_cast at hpow
    calc (S.card : ℝ) ≤ M := h1
      _ ≤ (c / (10 * ε)) ^ (4 ^ n) := Nat.floor_le hB0
      _ ≤ x ^ (4 ^ n) := pow_le_pow_left₀ (by positivity) hcx _
      _ = x ^ ((1 : ℝ) * 4 ^ n) := by rw [one_mul, hpow]
  · -- pairwise trace distance at least `ε`
    have hi := S.orderEmbOfFin_mem rfl i
    have hi' := S.orderEmbOfFin_mem rfl i'
    have hne : S.orderEmbOfFin rfl i ≠ S.orderEmbOfFin rfl i' :=
      fun h => hii' ((S.orderEmbOfFin rfl).injective h)
    exact not_lt.1 (hind _ hi _ hi' hne)

/-- **The statement of item GKWPACK2**: Fact 4.16 for every `ε` below a constant, under the
flagged lower bound on the covering numbers of the unitary group (Zhao et al. Lemma 9; flag: proof
not found yet). -/
theorem statement : Statement :=
  fact_4_16

end

end QAlgLib.GKWPACK2
