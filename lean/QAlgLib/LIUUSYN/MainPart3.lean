import QAlgLib.LIUUSYN.Refine

/-!
# LIUUSYN, part 3: the main theorem

`statementPart3 : StatementPart3`, with part 2's constants `C_A = cA` and `c = cc2`, the paper's
`c₀ = c_s = 1`, `C = 80C_A` and `n₀` large enough for `2(256πC_A²)²n² ≤ √N` and `640C_An² ≤ √N`.

* The parameters (`Arith3.lean`): `b` and `D` in both regimes (`exists_blockSize`), `l_*` with
  `l_* ≤ n + 2` (`exists_levelCount`) and `1 ≤ l_*` when `L ≤ L₀` (`one_le_s0`).
* Stage I (`levels_run`): each level `l < l_*` has part 2's data by `LevelStep` at `e = ε_l`,
  `a = a_l`, `s = s_l` (p. 23: "`s_l ≤ N`", "`s_lζ log²(8N) ≤ D/C_A²` and `s_lζ ≤ D`", `level_hyps`),
  and `‖U − W_l‖ ≤ ε_l` by induction (App. E2 "Level contraction").
* Stage II (`first_factor`, `corrections_run`): the first factor is at most `80C_An²L` in both
  regimes (p. 24, "If levels were used, … otherwise …"), and (E12) divides it by `N²` at each
  correction.
* The ideal product (`final_error`): `‖U − W^{(J)}‖ ≤ ρ ≤ 80C_An²L·N^{−2J} ≤ ε/8` with
  `J = 1 + ⌈L/n⌉` (`corrections_suffice`), and `J ≤ 2(1 + L/n)` (`corrections_count`).
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **(E1)'s word length** is at least `3n + 3` for `C_A ≥ 1`: `9216π²C_A log(8N) ≥ 8` (part 2's
`3n + 3 ≤ B`; the same argument as `SanityPart3.wordLength_ge`). -/
lemma wordLength_ge3 {CA : ℝ} (hCA : 1 ≤ CA) (n : ℕ) : 3 * n + 3 ≤ wordLength CA n := by
  unfold wordLength
  have h8 : (8 : ℝ) ≤ 8 * 2 ^ n := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hlog8 : (2 : ℝ) < Real.log 8 := by
    have h := Real.log_two_gt_d9
    have e : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [e]
    linarith
  have hlog : (2 : ℝ) < Real.log (8 * 2 ^ n) :=
    lt_of_lt_of_le hlog8 (Real.log_le_log (by norm_num) h8)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hX : (8 : ℝ) ≤ 9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n) := by
    have a1 : (9216 : ℝ) * 9 ≤ 9216 * Real.pi ^ 2 := by linarith
    have a2 : (9216 : ℝ) * 9 * 1 ≤ 9216 * Real.pi ^ 2 * CA :=
      mul_le_mul a1 hCA (by norm_num) (by positivity)
    have a3 : (9216 : ℝ) * 9 * 1 * 2 ≤ 9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n) :=
      mul_le_mul a2 hlog.le (by norm_num) (by positivity)
    linarith
  have h3 : (3 : ℝ) ≤ Real.logb 2 (9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num
    linarith
  have h4 : (3 : ℕ) ≤ ⌈Real.logb 2 (9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n))⌉₊ := by
    have := Nat.le_ceil (Real.logb 2 (9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n)))
    exact_mod_cast h3.trans this
  omega

/-! ## The two runs at the paper's parameters -/

/-- The test of a level at part 2's constants and `c_s = 1`. -/
def levelP (β τ : ℕ) (L : ℝ) (U : Op (β + τ)) : ℕ → Op (β + τ) → Stage (β + τ) → Prop :=
  LevelOK cA cc2 β τ (wordLength cA (β + τ)) (sL 1 β (β + τ) L) U

/-- The bound `A_j = 80C_An²L·N^{−2j}` on the factor of correction `j` (counted from 0). -/
def corrA (β τ : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  80 * cA * ((β + τ : ℕ) : ℝ) ^ 2 * L / (((2 : ℝ) ^ (β + τ)) ^ 2) ^ j

/-- The test of a correction at part 2's constants. -/
def corrP (β τ : ℕ) (L : ℝ) (U : Op (β + τ)) : ℕ → Op (β + τ) → Stage (β + τ) → Prop :=
  CorrOK cc2 β τ (wordLength cA (β + τ)) (corrA β τ L) U

lemma corrA_succ (β τ : ℕ) (L : ℝ) (j : ℕ) :
    corrA β τ L (j + 1) = corrA β τ L j / ((2 : ℝ) ^ (β + τ)) ^ 2 := by
  simp only [corrA]
  rw [pow_succ (((2 : ℝ) ^ (β + τ)) ^ 2) j, div_div]

lemma corrA_nonneg {β τ : ℕ} {L : ℝ} (hL : 0 ≤ L) (j : ℕ) : 0 ≤ corrA β τ L j := by
  unfold corrA
  have : (0 : ℝ) ≤ cA := le_trans zero_le_one one_le_cA
  positivity

/-- The product of the levels then the corrections is the end of the second run. -/
lemma planProd_greedy {n : ℕ} (P P' : ℕ → Op n → Stage n → Prop) (k J : ℕ) :
    planProd ((List.range k).map (greedySt 1 P) ++
        (List.range J).map (greedySt (greedyW 1 P k) P')) = greedyW (greedyW 1 P k) P' J := by
  rw [planProd_eq, runFrom_append, runFrom_greedy 1 P k, runFrom_greedy]

/-- **Stage I** (Algorithm 4, lines 2–18; App. E2 "Level contraction", pp. 22–23): the run of the
`l_*` levels keeps `‖U − W_l‖ ≤ ε_l`, and every level has part 2's data at `e = ε_l`, `a = a_l`,
`s = s_l`. A level exists only when `L ≤ L₀`, where `√D ≥ (256πC_A²n)` for large `n`
("`√D = Ω(N^{1/4})`", p. 23). -/
lemma levels_run {β τ lstar : ℕ} (hn6 : 6 ≤ β + τ) {L : ℝ} (hnL : ((β + τ : ℕ) : ℝ) ≤ L)
    (hbig : 2 * (256 * Real.pi * cA ^ 2) ^ 2 * ((β + τ : ℕ) : ℝ) ^ 2 ≤
      Real.sqrt ((2 : ℝ) ^ (β + τ)))
    (hBS : BlockSize 1 (β + τ) L β τ) (hLC : LevelCount 1 1 (β + τ) L β lstar)
    {U : Op (β + τ)} (hU : U ∈ unitaryGroup (Qubits (β + τ)) ℂ) :
    ∀ k, k ≤ lstar → LevelInv U k (greedyW 1 (levelP β τ L U) k) ∧
      (k < lstar → levelP β τ L U k (greedyW 1 (levelP β τ L U) k)
        (greedySt 1 (levelP β τ L U) k)) := by
  have h0 : LevelInv U 0 (1 : Op (β + τ)) :=
    ⟨(unitaryGroup (Qubits (β + τ)) ℂ).one_mem, fun _ => rfl, fun k hk => absurd hk (by omega)⟩
  refine greedy_inv 1 (levelP β τ L U) (LevelInv U) lstar h0 ?_ ?_
  · intro k W hk hinv
    have hreg : L ≤ bigL0 1 (β + τ) := by
      by_contra h
      have := hLC.2 (not_le.1 h)
      omega
    have hs1 : 1 ≤ sL 1 β (β + τ) L k := Nat.one_le_iff_ne_zero.2 ((hLC.1 hreg).2 k hk)
    have hτ : (2 : ℝ) ^ τ ≤ 2 * ((2 : ℝ) ^ (β + τ)) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) := by
      rcases hBS.2 with ⟨-, -, hτ⟩ | ⟨hlt, -⟩
      · exact hτ
      · exact absurd hreg (not_le.2 hlt)
    have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg _) hnL
    have hD := level_D_ge (n := β + τ) (β := β) (τ := τ) rfl (by omega) hL0 hreg hτ
    have hD' := level_D_large hD hbig
    obtain ⟨h1, h2, h3⟩ := level_hyps one_le_cA (by omega : β ≤ β + τ) hn6 hnL hD' k
    show ∃ st, LevelOK cA cc2 β τ (wordLength cA (β + τ)) (sL 1 β (β + τ) L) U k W st
    exact level_exists levelStep hU k W hinv hs1 h1 h2 h3 (wordLength_ge3 one_le_cA _)
      (wordLength_E1 one_le_cA β τ)
  · intro k W st _ _ h
    exact level_step k W st h

/-- **The first correction's factor** (p. 24: "If levels were used, `s_{l_*} = 0` gives
`‖G_{0,1}‖ ≤ a_{l_*} < nL/(c_s√D)`; otherwise `‖G_{0,1}‖ ≤ 2π` and `√D ≤ √2 nL`. In both cases, the
flattening bound gives `α₁ = O(n²L)`"): `2C_A√D‖G₀‖log(8N) ≤ 80C_An²L`. -/
lemma first_factor {β τ lstar : ℕ} (hn : 1 ≤ β + τ) {L : ℝ} (hL1 : 1 ≤ L)
    (hBS : BlockSize 1 (β + τ) L β τ) (hLC : LevelCount 1 1 (β + τ) L β lstar)
    (hl1 : L ≤ bigL0 1 (β + τ) → 1 ≤ lstar) {U W : Op (β + τ)}
    (hU : U ∈ unitaryGroup (Qubits (β + τ)) ℂ) (hinv : LevelInv U lstar W) :
    CorrInv cA (corrA β τ L) U 0 W := by
  obtain ⟨hWu, -, hWk⟩ := hinv
  refine ⟨hWu, ?_⟩
  have hA0 : corrA β τ L 0 = 80 * cA * ((β + τ : ℕ) : ℝ) ^ 2 * L := by
    simp only [corrA, pow_zero, div_one]
  rw [hA0]
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hcA := one_le_cA
  have hcA0 : (0 : ℝ) ≤ cA := by linarith
  have hpos : 0 ≤ cA * ((β + τ : ℕ) : ℝ) ^ 2 * L := by positivity
  rcases Nat.eq_zero_or_pos lstar with h0 | hpos'
  · -- only corrections: `‖G₀‖ ≤ 2π` and `D ≤ 2n²L²`
    have hreg : bigL0 1 (β + τ) < L := by
      by_contra h
      have := hl1 (not_lt.1 h)
      omega
    have hmin : ∀ β' : ℕ, β' < β →
        (2 : ℝ) ^ β' < min ((2 : ℝ) ^ (β + τ)) (((β + τ : ℕ) : ℝ) ^ 2 * L ^ 2) := by
      rcases hBS.2 with ⟨hle, -, -⟩ | ⟨-, -, hmin⟩
      · exact absurd hle (not_le.2 hreg)
      · exact hmin
    have hD := corr_D_le hn hL1 hmin
    obtain ⟨-, h2pi⟩ := norm_traceless_pLog hU hWu
    exact alpha1_corr one_le_cA hn hL0 hD (norm_nonneg _) h2pi
  · -- after the levels: `‖G₀‖ ≤ πε_{l_*−1} ≤ a_{l_*}` and `s_{l_*} = 0`
    obtain ⟨k, hk⟩ : ∃ k, lstar = k + 1 := ⟨lstar - 1, by omega⟩
    have hreg : L ≤ bigL0 1 (β + τ) := by
      by_contra h
      have := hLC.2 (not_le.1 h)
      omega
    have hs0 := (hLC.1 hreg).1
    rw [hk, sL_eq_zero_iff] at hs0
    have hUW := hWk k hk
    obtain ⟨hpi, -⟩ := norm_traceless_pLog hU hWu
    have hg : ‖traceless (pLog (U * Wᴴ))‖ ≤ aL (k + 1) :=
      hpi.trans ((mul_le_mul_of_nonneg_left hUW Real.pi_pos.le).trans (pi_eps_le_aL k))
    have hnL : (0 : ℝ) < ((β + τ : ℕ) : ℝ) * L := by
      have : (1 : ℝ) ≤ ((β + τ : ℕ) : ℝ) := by exact_mod_cast hn
      nlinarith
    have hSa : Real.sqrt (2 ^ β) * aL (k + 1) < ((β + τ : ℕ) : ℝ) * L := by
      rw [div_lt_one hnL, one_mul] at hs0
      exact hs0
    have hSg : Real.sqrt (2 ^ β) * ‖traceless (pLog (U * Wᴴ))‖ ≤ ((β + τ : ℕ) : ℝ) * L :=
      (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans hSa.le
    have h8 := alpha1_levels one_le_cA hn hL0 hSg
    linarith

/-- **Stage II** (Algorithm 4, lines 19–30; App. E2 "Corrections and stopping", p. 24): from the
end of the levels, every correction has part 2's data (or none), and (E12) divides the factor bound
by `N²` at each step. -/
lemma corrections_run {β τ : ℕ} {L : ℝ} (hL : 0 ≤ L) {U W₀ : Op (β + τ)}
    (hU : U ∈ unitaryGroup (Qubits (β + τ)) ℂ) (h0 : CorrInv cA (corrA β τ L) U 0 W₀) (J : ℕ) :
    ∀ j, j ≤ J → CorrInv cA (corrA β τ L) U j (greedyW W₀ (corrP β τ L U) j) ∧
      (j < J → corrP β τ L U j (greedyW W₀ (corrP β τ L U) j)
        (greedySt W₀ (corrP β τ L U) j)) := by
  refine greedy_inv W₀ (corrP β τ L U) (CorrInv cA (corrA β τ L) U) J h0 ?_ ?_
  · intro j W _ hinv
    show ∃ st, CorrOK cc2 β τ (wordLength cA (β + τ)) (corrA β τ L) U j W st
    exact corr_exists correctionStep (corrA β τ L) hU j W hinv (wordLength_ge3 one_le_cA _)
      (corrA_nonneg hL j)
  · intro j W st _ _ h
    exact corr_step (B := wordLength cA (β + τ)) one_le_cA rfl (corrA β τ L) (corrA_succ β τ L)
      hU j W st h

/-- **The ideal product after `J ≥ 1` corrections** (p. 24, "the next subsection proves that
`‖U − W^{(j)}‖ ≤ ρ_j`", "By Eq. (E1), `ρ_j ≤ N^{−2}α_j`"): `‖U − W^{(J)}‖ ≤ A_J`. -/
lemma final_error {β τ : ℕ} {L : ℝ} {U W₀ : Op (β + τ)} (J : ℕ) (hJ : 1 ≤ J)
    (hrun : ∀ j, j ≤ J → CorrInv cA (corrA β τ L) U j (greedyW W₀ (corrP β τ L U) j) ∧
      (j < J → corrP β τ L U j (greedyW W₀ (corrP β τ L U) j)
        (greedySt W₀ (corrP β τ L U) j))) :
    ‖U - greedyW W₀ (corrP β τ L U) J‖ ≤ corrA β τ L J := by
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  obtain ⟨-, h⟩ := hrun j (by omega)
  obtain ⟨-, hα0, hαA, -, herr⟩ := h (by omega)
  have hρ := rho_factor_le one_le_cA β τ
  rw [corrA_succ]
  calc ‖U - greedyW W₀ (corrP β τ L U) (j + 1)‖
      = ‖U - (greedySt W₀ (corrP β τ L U) j).update (greedyW W₀ (corrP β τ L U) j)‖ := rfl
    _ ≤ 16 * Real.pi * 2 ^ τ / 2 ^ wordLength cA (β + τ) *
        (greedySt W₀ (corrP β τ L U) j).α := herr
    _ ≤ 1 / ((2 : ℝ) ^ (β + τ)) ^ 2 * corrA β τ L j :=
        mul_le_mul hρ hαA hα0 (by positivity)
    _ = corrA β τ L j / ((2 : ℝ) ^ (β + τ)) ^ 2 := by ring

/-! ## The statement of part 3 -/

/-- **The statement of part 3 of item `LIUUSYN`** (proof of the frozen `StatementPart3`). -/
theorem statementPart3 : StatementPart3 := by
  obtain ⟨n₁, hn₁⟩ := eventually_sq_le (2 * (256 * Real.pi * cA ^ 2) ^ 2)
  obtain ⟨n₂, hn₂⟩ := eventually_sq_le (8 * (80 * cA))
  refine ⟨cA, cc2, 1, 1, 80 * cA, max 6 (max n₁ n₂), one_le_cA, one_pos, one_pos, ?_⟩
  intro n hn ε hε hε2 hLN
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hy0 : 0 ≤ Real.logb 2 (1 / ε) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hε]
    linarith
  have hnL : (n : ℝ) ≤ bigL n ε := by
    unfold bigL
    linarith
  have hL1 : 1 ≤ bigL n ε := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  obtain ⟨β, τ, hBS⟩ := exists_blockSize (by omega : 2 ≤ n) hL1
  obtain rfl : β + τ = n := hBS.1
  obtain ⟨lstar, hLC, hlstar, hl1'⟩ := exists_levelCount (by omega) (by omega : β ≤ β + τ) hL1
  have hl1 : bigL (β + τ) ε ≤ bigL0 1 (β + τ) → 1 ≤ lstar := by
    intro hreg
    apply hl1' hreg
    rcases hBS.2 with ⟨-, -, hτ⟩ | ⟨hlt, -⟩
    · exact one_le_s0 rfl (by omega) hL1 hreg hτ
    · exact absurd hreg (not_le.2 hlt)
  have hcA := one_le_cA
  have h6 : (6 : ℝ) ≤ ((β + τ : ℕ) : ℝ) := by exact_mod_cast hn6
  have hcn : 1 * ((β + τ : ℕ) : ℝ) ≤ cA * ((β + τ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hcA (by positivity)
  refine ⟨β, τ, lstar, hBS, hLC, hl1, ?_, ?_⟩
  · have h1 : (lstar : ℝ) ≤ ((β + τ : ℕ) : ℝ) + 2 := by exact_mod_cast hlstar
    linarith
  · intro U hU
    have hlev := levels_run hn6 hnL (hn₁ _ hn1) hBS hLC hU
    have h0 := first_factor (by omega) hL1 hBS hLC hl1 hU (hlev lstar le_rfl).1
    have hL0 : (0 : ℝ) ≤ bigL (β + τ) ε := by linarith
    have hcor := corrections_run hL0 hU h0 (1 + ⌈bigL (β + τ) ε / ((β + τ : ℕ) : ℝ)⌉₊)
    refine ⟨greedySt 1 (levelP β τ (bigL (β + τ) ε) U),
      greedySt (greedyW 1 (levelP β τ (bigL (β + τ) ε) U) lstar)
        (corrP β τ (bigL (β + τ) ε) U),
      1 + ⌈bigL (β + τ) ε / ((β + τ : ℕ) : ℝ)⌉₊, ?_, ?_, ?_, ?_⟩
    · -- `J ≤ 2(1 + L/n) ≤ 80C_A(1 + L/n)`
      have hc := corrections_count (n := β + τ) (by omega) hL0
      have hx : 0 ≤ 1 + bigL (β + τ) ε / ((β + τ : ℕ) : ℝ) := by positivity
      have hcx : 1 * (1 + bigL (β + τ) ε / ((β + τ : ℕ) : ℝ)) ≤
          cA * (1 + bigL (β + τ) ε / ((β + τ : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hcA hx
      linarith
    · intro l hl
      exact ((hlev l hl.le).2 hl).1
    · intro j hj
      obtain ⟨-, h⟩ := hcor j hj.le
      obtain ⟨hgood, -, hαA, -, -⟩ := h hj
      exact ⟨hgood, hαA⟩
    · rw [planProd_greedy]
      exact (final_error _ (by omega) hcor).trans
        (corrections_suffice (C₁ := 80 * cA) (n := β + τ) (by omega) hε hε2 hLN (hn₂ _ hn2))

end

end QAlgLib.LIUUSYN
