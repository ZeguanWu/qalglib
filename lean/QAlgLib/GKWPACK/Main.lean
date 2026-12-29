import QAlgLib.GKWPACK.Packing
import QAlgLib.GKWPACK.Phase

/-!
# GKWPACK: Fact 4.16 in the restricted range, and the item's statement

The proof of Fact 4.16 (GKW24 p. 28) with the corrected (80) (issue USYN-19, `ITEM.md` R2–R4), for
`n ≥ 1` and `0 < ε ≤ min(ε₀, 2^{-n})`, `ε₀ = 60^{-8}`, with `x = 1/ε`:

1. Packing (`exists_separated`, `skewOf`): `M = ⌊x^{(3/8)4^n}⌋` vectors `w_j ∈ ℝ^{4^n}` of norm at
   most `1/4` and pairwise distance at least `δ = 15ε√(2^n)`, which needs `M ≤ (1/(4δ))^{4^n}`;
   `1/(4δ) = x/(60√(2^n)) ≥ √x/60 ≥ x^{3/8}` uses `2^n ≤ x` and `60 ≤ x^{1/8}`.
2. `A_j = skewOf w_j` are skew-Hermitian with operator norm at most `‖A_j‖_F = 2‖w_j‖ ≤ 1/2` and
   pairwise `‖A_j − A_k‖_HS ≥ 30ε`. The unitaries `U_j = e^{A_j}` (`expUnitary`) are pairwise
   `‖U_j − U_k‖_HS ≥ ‖A_j − A_k‖_HS/3 ≥ 10ε` by (80) (`eq_78_80`).
3. Selection (`card_close_le`, `exists_indep`): with `L = ⌈2x⌉` grid phases, a subfamily of
   `N ≥ M/(L + 1)` unitaries whose Choi states are pairwise at trace distance at least `ε`.
4. Counting: `x^{4^n/16} ≤ N ≤ M ≤ x^{4^n}`, using `n ≥ 1` and `5 ≤ x^{1/4}`.

So `c₁ = 1/16`, `c₂ = 1`, `ε₀ = 60^{-8}`.
-/

namespace QAlgLib.GKWPACK

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open MeasureTheory Metric Module

noncomputable section

/-- **Fact 4.16** (p. 28) for `n ≥ 1` and `0 < ε ≤ min(60^{-8}, 2^{-n})`, with `c₁ = 1/16` and
`c₂ = 1`. -/
theorem fact_4_16_restricted : Fact_4_16_restricted := by
  refine ⟨1 / 16, 1, ((60 : ℝ) ^ 8)⁻¹, by norm_num, one_pos, by positivity, ?_⟩
  intro n hn ε hε hε0 hεn
  -- `x = 1/ε`, with `60^8 ≤ x` and `2^n ≤ x`
  have hx0 : 0 < 1 / ε := by positivity
  have hxε : 1 / ε * ε = 1 := by field_simp
  have hx60 : (60 : ℝ) ^ 8 ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    calc (60 : ℝ) ^ 8 * ε ≤ 60 ^ 8 * (60 ^ 8)⁻¹ := mul_le_mul_of_nonneg_left hε0 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hxn : (2 : ℝ) ^ n ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    calc (2 : ℝ) ^ n * ε ≤ 2 ^ n * (2 ^ n)⁻¹ := mul_le_mul_of_nonneg_left hεn (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  set x := 1 / ε with hxdef
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx60
  have hroot8 : (60 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
    calc (60 : ℝ) = ((60 : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ x ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hx60 (by norm_num)
  have hroot4 : (5 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    calc (5 : ℝ) = ((5 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ x ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) hx60) (by norm_num)
  -- step 1: the packing radius `1/4` and separation `δ = 15ε√(2^n)`
  have hs0 : 0 < √((2 : ℝ) ^ n) := Real.sqrt_pos.2 (by positivity)
  have hδ : 0 < 15 * ε * √((2 : ℝ) ^ n) := by positivity
  have hRδ : x ^ (3 / 8 : ℝ) ≤ 1 / 4 / (15 * ε * √((2 : ℝ) ^ n)) := by
    have hsq : x ^ (1 / 8 : ℝ) * x ^ (3 / 8 : ℝ) = √x := by
      rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
      norm_num
    have hs : √((2 : ℝ) ^ n) ≤ √x := Real.sqrt_le_sqrt hxn
    have key : 60 * x ^ (3 / 8 : ℝ) * √((2 : ℝ) ^ n) ≤ x := by
      calc 60 * x ^ (3 / 8 : ℝ) * √((2 : ℝ) ^ n) ≤ √x * √x := by
            refine mul_le_mul ?_ hs hs0.le (Real.sqrt_nonneg _)
            rw [← hsq]
            exact mul_le_mul_of_nonneg_right hroot8 (by positivity)
        _ = x := Real.mul_self_sqrt hx0.le
    rw [le_div_iff₀ hδ]
    calc x ^ (3 / 8 : ℝ) * (15 * ε * √((2 : ℝ) ^ n))
        = 60 * x ^ (3 / 8 : ℝ) * √((2 : ℝ) ^ n) * ε / 4 := by ring
      _ ≤ x * ε / 4 := by gcongr
      _ = 1 / 4 := by rw [hxε]
  have hD : finrank ℝ (EuclideanSpace ℝ (Qubits n × Qubits n)) = 4 ^ n := by
    rw [finrank_euclideanSpace, Fintype.card_prod, card_qubits, ← mul_pow]
    norm_num
  set M : ℕ := ⌊x ^ ((3 / 8 : ℝ) * 4 ^ n)⌋₊ with hMdef
  have hX0 : 0 ≤ x ^ ((3 / 8 : ℝ) * 4 ^ n) := by positivity
  have hXeq : x ^ ((3 / 8 : ℝ) * 4 ^ n) = (x ^ (3 / 8 : ℝ)) ^ (4 ^ n) := by
    have h := Real.rpow_mul_natCast hx0.le (3 / 8 : ℝ) (4 ^ n)
    push_cast at h
    exact h
  have hM : (M : ℝ) ≤ (1 / 4 / (15 * ε * √((2 : ℝ) ^ n))) ^
      finrank ℝ (EuclideanSpace ℝ (Qubits n × Qubits n)) := by
    rw [hD]
    calc (M : ℝ) ≤ x ^ ((3 / 8 : ℝ) * 4 ^ n) := Nat.floor_le hX0
      _ = (x ^ (3 / 8 : ℝ)) ^ (4 ^ n) := hXeq
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hRδ _
  obtain ⟨v, hvball, hvsep⟩ := exists_separated (E := EuclideanSpace ℝ (Qubits n × Qubits n))
    Measure.addHaar (by norm_num : (0 : ℝ) ≤ 1 / 4) hδ M hM
  -- step 2: skew-Hermitian matrices and their exponentials
  have hop : ∀ j, ‖act (skewOf (v j))‖ ≤ 1 / 2 := fun j => by
    have := mem_closedBall_zero_iff.1 (hvball j)
    linarith [norm_act_skewOf_le (v j)]
  have hU : ∀ j, NormedSpace.exp (skewOf (v j)) ∈ unitaryGroup (Qubits n) ℂ :=
    fun j => expUnitary n _ (skewOf_skew _)
  have hsepU : ∀ j k, j ≠ k →
      10 * ε ≤ hsNorm (NormedSpace.exp (skewOf (v j)) - NormedSpace.exp (skewOf (v k))) := by
    intro j k hjk
    have h80 := eq_78_80 n _ _ (skewOf_skew (v j)) (skewOf_skew (v k)) (hop j) (hop k)
    have hd : 15 * ε * √((2 : ℝ) ^ n) ≤ ‖v j - v k‖ := by
      rw [← dist_eq_norm]
      exact hvsep j k hjk
    have hA : 30 * ε ≤ hsNorm (skewOf (v j) - skewOf (v k)) := by
      rw [skewOf_sub, hsNorm_skewOf, le_div_iff₀ hs0]
      linarith
    linarith [h80.1, h80.2]
  -- step 3: the selection
  set L : ℕ := ⌈2 / ε⌉₊ with hLdef
  have hL : 2 / ε ≤ (L : ℝ) := Nat.le_ceil _
  have hL2 : (L : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨S, -, hind, hcard⟩ := exists_indep
    (fun j k : Fin M => traceDist (ketbra (choiState (NormedSpace.exp (skewOf (v j)))))
      (ketbra (choiState (NormedSpace.exp (skewOf (v k))))) < ε)
    (fun a b h => (traceDist_choi_comm (hU b) (hU a)).trans_lt h) L Finset.univ
    (fun a _ => card_close_le (fun j => NormedSpace.exp (skewOf (v j))) hU hε hsepU hL a)
  have hcardM : (Finset.univ : Finset (Fin M)).card = M := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [hcardM] at hcard
  refine ⟨S.card, ?_, ?_, fun i => NormedSpace.exp (skewOf (v (S.orderEmbOfFin rfl i))),
    fun i => hU _, fun i i' hii' => ?_⟩
  · -- step 4: the lower bound `x^{4^n/16} ≤ N`
    have hYeq : x ^ ((3 / 8 : ℝ) * 4 ^ n) =
        x ^ ((1 / 16 : ℝ) * 4 ^ n) * (x * x ^ ((5 / 16 : ℝ) * 4 ^ n - 1)) := by
      have e : (3 / 8 : ℝ) * 4 ^ n = (1 / 16) * 4 ^ n + (1 + ((5 / 16) * 4 ^ n - 1)) := by ring
      rw [e, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
    have h4 : (4 : ℝ) ≤ 4 ^ n := by
      calc (4 : ℝ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hZ : (5 : ℝ) ≤ x ^ ((5 / 16 : ℝ) * 4 ^ n - 1) :=
      hroot4.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have hY : 1 ≤ x ^ ((1 / 16 : ℝ) * 4 ^ n) := Real.one_le_rpow hx1 (by positivity)
    have hX5 : 5 * (x * x ^ ((1 / 16 : ℝ) * 4 ^ n)) ≤ x ^ ((3 / 8 : ℝ) * 4 ^ n) := by
      rw [hYeq]
      have hY0 : 0 ≤ x ^ ((1 / 16 : ℝ) * 4 ^ n) := by positivity
      calc 5 * (x * x ^ ((1 / 16 : ℝ) * 4 ^ n)) = x ^ ((1 / 16 : ℝ) * 4 ^ n) * (x * 5) := by ring
        _ ≤ x ^ ((1 / 16 : ℝ) * 4 ^ n) * (x * x ^ ((5 / 16 : ℝ) * 4 ^ n - 1)) := by gcongr
    have hxY : 1 ≤ x * x ^ ((1 / 16 : ℝ) * 4 ^ n) := one_le_mul_of_one_le_of_one_le hx1 hY
    have hMlt : x ^ ((3 / 8 : ℝ) * 4 ^ n) < M + 1 := Nat.lt_floor_add_one _
    have hcardR : (M : ℝ) ≤ (L + 1) * S.card := by exact_mod_cast hcard
    have hL4 : (L : ℝ) + 1 ≤ 4 * x := by
      have : 2 / ε = 2 * x := by rw [hxdef]; ring
      linarith
    have hLN : ((L : ℝ) + 1) * S.card ≤ 4 * x * S.card :=
      mul_le_mul_of_nonneg_right hL4 (Nat.cast_nonneg _)
    have hfin : x * x ^ ((1 / 16 : ℝ) * 4 ^ n) < x * S.card := by linarith
    exact (lt_of_mul_lt_mul_left hfin hx0.le).le
  · -- the upper bound `N ≤ M ≤ x^{4^n}`
    have h1 : (S.card : ℝ) ≤ M := by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    calc (S.card : ℝ) ≤ M := h1
      _ ≤ x ^ ((3 / 8 : ℝ) * 4 ^ n) := Nat.floor_le hX0
      _ ≤ x ^ ((1 : ℝ) * 4 ^ n) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  · -- pairwise trace distance at least `ε`
    have hi := S.orderEmbOfFin_mem rfl i
    have hi' := S.orderEmbOfFin_mem rfl i'
    have hne : S.orderEmbOfFin rfl i ≠ S.orderEmbOfFin rfl i' :=
      fun h => hii' ((S.orderEmbOfFin rfl).injective h)
    exact not_lt.1 (hind _ hi _ hi' hne)

/-- **The statement of item GKWPACK**: Eqs. (66)–(68), (75)–(77), Fact 4.14, "`e^A` is a unitary",
Eqs. (78)–(80) with operator norms, and Fact 4.16 for `ε ≤ min(ε₀, 2^{-n})`. -/
theorem statement : Statement :=
  ⟨eq_66_68, eq_75_77, fact_4_14, expUnitary, eq_78_80, fact_4_16_restricted⟩

end

end QAlgLib.GKWPACK
