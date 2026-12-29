import QAlgLib.LIUUSYN.Count4
import QAlgLib.LIUUSYN.Bound4
import QAlgLib.LIUUSYN.Statement

/-!
# LIUUSYN, part 4: Theorem 4 (proof)

`statement : Statement`, the frozen target of item `LIUUSYN`: given the flagged single-qubit
synthesis (`FLAGGED.SingleQubitCliffordTApprox`), Theorem 4 with Eq. (16).

* `part3_explicit`: part 3 (`statementPart3`) with its constants shown (`C_A = cA`, `c = cc2`,
  `c₀ = c_s = 1`, `J = 1 + ⌈L/n⌉`); the same proof.
* The precisions (App. E2 "Error analysis", p. 24): each segment to `δ = ε/(8(N_seg + 1))`, each
  rotation to `η = ε/(8(N_rot + 1))`, the phase to `ε/8`, the catalyst to `δ_c = ε/16`; with the
  ideal product's `ε/8` (part 3) the total is `5ε/8 ≤ ε`.
* The count (App. E3 "Resource bounds", pp. 24–25): the levels (`levels_sum_T`, (E13)), the
  corrections (`corr_sum_T`), the catalyst `O(nL)` and the phase `O(L)`, all at most a constant
  times Eq. (16)'s `n³(N^{8/7}L^{3/7} + NL)`; the ancillas `O(N√B + b²B) = O(nN)` (`anc_le`).
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Part 3 with its constants shown -/

/-- **Part 3 with its constants shown**: the proof of `statementPart3` (`MainPart3.lean`), with
`C_A = cA`, `c = cc2`, `c₀ = c_s = 1`, `C = 80C_A` and `J = 1 + ⌈L/n⌉` kept in the statement. -/
theorem part3_explicit : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    bigL n ε ≤ 2 ^ n →
    6 ≤ n ∧ ∃ β τ lstar : ℕ, BlockSize 1 n (bigL n ε) β τ ∧
      LevelCount 1 1 n (bigL n ε) β lstar ∧ lstar ≤ n + 2 ∧
      ∀ U ∈ unitaryGroup (Qubits n) ℂ,
        ∃ (lv cr : ℕ → Stage n),
          (∀ l : ℕ, l < lstar →
            LevelGoodStage cA cc2 n β τ (wordLength cA n) (sL 1 β n (bigL n ε) l) (aL l)
              (lv l)) ∧
          (∀ j : ℕ, j < 1 + ⌈bigL n ε / n⌉₊ →
            CorrGoodStage cc2 n β τ (wordLength cA n) (cr j) ∧
              (cr j).α ≤ 80 * cA * (n : ℝ) ^ 2 * bigL n ε / (((2 : ℝ) ^ n) ^ 2) ^ j) ∧
          ‖U - planProd ((List.range lstar).map lv ++
            (List.range (1 + ⌈bigL n ε / n⌉₊)).map cr)‖ ≤ ε / 8 := by
  obtain ⟨n₁, hn₁⟩ := eventually_sq_le (2 * (256 * Real.pi * cA ^ 2) ^ 2)
  obtain ⟨n₂, hn₂⟩ := eventually_sq_le (8 * (80 * cA))
  refine ⟨max 6 (max n₁ n₂), ?_⟩
  intro n hn ε hε hε2 hLN
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  refine ⟨hn6, ?_⟩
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
  refine ⟨β, τ, lstar, hBS, hLC, hlstar, ?_⟩
  intro U hU
  have hlev := levels_run hn6 hnL (hn₁ _ hn1) hBS hLC hU
  have h0 := first_factor (by omega) hL1 hBS hLC hl1 hU (hlev lstar le_rfl).1
  have hL0 : (0 : ℝ) ≤ bigL (β + τ) ε := by linarith
  have hcor := corrections_run hL0 hU h0 (1 + ⌈bigL (β + τ) ε / ((β + τ : ℕ) : ℝ)⌉₊)
  refine ⟨greedySt 1 (levelP β τ (bigL (β + τ) ε) U),
    greedySt (greedyW 1 (levelP β τ (bigL (β + τ) ε) U) lstar)
      (corrP β τ (bigL (β + τ) ε) U), ?_, ?_, ?_⟩
  · intro l hl
    exact ((hlev l hl.le).2 hl).1
  · intro j hj
    obtain ⟨-, h⟩ := hcor j hj.le
    obtain ⟨hgood, -, hαA, -, -⟩ := h hj
    exact ⟨hgood, hαA⟩
  · rw [planProd_greedy]
    exact (final_error _ (by omega) hcor).trans
      (corrections_suffice (C₁ := 80 * cA) (n := β + τ) (by omega) hε hε2 hLN (hn₂ _ hn2))

/-! ## The constants -/

/-- `K₁ = |c_S||C₃|`: part 1's compiler constant times Lemma 3's. -/
def K1 (hCT : FLAGGED.SingleQubitCliffordTApprox) : ℝ :=
  |cSeg (segmentCompile hCT)| * |C3|

/-- The bound `N_seg + 1 ≤ K_seg N⁴` on the number of segments. -/
def Kseg : ℝ := 84 * cc2 + 4

/-- `log(1/δ) ≤ K_δ L` (p. 24, "`log(1/δ) = O(L)`"). -/
def Kdel : ℝ := 7 + Real.log Kseg

/-- A level's queries: `Q_l ≤ K_q n√D a_l` (p. 24). -/
def Kq : ℝ := |C3| * (144 * cA + 4 * cc2 * Kdel)

/-- The corrections' queries: `∑_j Q_j ≤ K_C n²L` (p. 25). -/
def KC : ℝ := |C3| * (80 * cA + 10 * Kdel + 2)

/-- The bound `N_rot + 1 ≤ K_r N⁴` on the number of rotations. -/
def Kr : ℝ := |C3| * (9 * Kq + KC) + 1

/-- `log₂(2/η) ≤ K_λ L` (p. 24, "each rotation costs `O(L)`"). -/
def Klam : ℝ := 8 + Real.logb 2 Kr

/-- The first term of (E13). -/
def Ka : ℝ := cc2 * |C3| * (432 * cA + 8 * cc2 * Kdel)

/-- The levels cost at most `K_lev n³(N^{8/7}L^{3/7} + NL)`. -/
def Klev (hCT : FLAGGED.SingleQubitCliffordTApprox) : ℝ :=
  6 * cc2 + 14 * Ka + 27 * (4 * cc2 * Kq) + 9 * (K1 hCT * (6 + Klam) * Kq)

/-- The corrections cost at most `K_cor n³NL`. -/
def Kcor (hCT : FLAGGED.SingleQubitCliffordTApprox) : ℝ :=
  8 * cc2 + 18 * cc2 * KC + K1 hCT * (4 + Klam) * KC

/-- Part 1's catalyst constant (`CatalystPrep`). -/
def cPrep (hCT : FLAGGED.SingleQubitCliffordTApprox) : ℝ :=
  Classical.choose (catalystPrep hCT)

/-- The flagged synthesis constant (the phase). -/
def cPh (hCT : FLAGGED.SingleQubitCliffordTApprox) : ℝ :=
  Classical.choose hCT

/-- Theorem 4's constant for the T-count. -/
def Ktot (hCT : FLAGGED.SingleQubitCliffordTApprox) : ℝ :=
  Klev hCT + Kcor hCT + 520 * |cPrep hCT| + 5 * |cPh hCT|

/-- Theorem 4's constant for the ancillas. -/
def Kanc : ℝ := 6 * |C3| + 19 * cc2 + 6

lemma one_le_Kseg : 1 ≤ Kseg := by
  unfold Kseg
  have := cc2_nonneg
  linarith

lemma Kdel_nonneg : 0 ≤ Kdel := by
  unfold Kdel
  have := Real.log_nonneg one_le_Kseg
  linarith

lemma Kq_nonneg : 0 ≤ Kq := by
  unfold Kq
  have := cc2_nonneg
  have := cA_pos
  have := Kdel_nonneg
  positivity

lemma KC_nonneg : 0 ≤ KC := by
  unfold KC
  have := cA_pos
  have := Kdel_nonneg
  positivity

lemma one_le_Kr : 1 ≤ Kr := by
  unfold Kr
  have := Kq_nonneg
  have := KC_nonneg
  have : 0 ≤ |C3| * (9 * Kq + KC) := by positivity
  linarith

lemma Klam_nonneg : 0 ≤ Klam := by
  unfold Klam
  have := Real.logb_nonneg (b := 2) (by norm_num) one_le_Kr
  linarith

lemma Ka_nonneg : 0 ≤ Ka := by
  unfold Ka
  have := cc2_nonneg
  have := cA_pos
  have := Kdel_nonneg
  positivity

lemma K1_nonneg (hCT : FLAGGED.SingleQubitCliffordTApprox) : 0 ≤ K1 hCT := by
  unfold K1
  positivity

lemma Klev_nonneg (hCT : FLAGGED.SingleQubitCliffordTApprox) : 0 ≤ Klev hCT := by
  unfold Klev
  have := cc2_nonneg
  have := Ka_nonneg
  have := Kq_nonneg
  have := Klam_nonneg
  have := K1_nonneg hCT
  positivity

lemma Kcor_nonneg (hCT : FLAGGED.SingleQubitCliffordTApprox) : 0 ≤ Kcor hCT := by
  unfold Kcor
  have := cc2_nonneg
  have := KC_nonneg
  have := Klam_nonneg
  have := K1_nonneg hCT
  positivity

lemma Ktot_nonneg (hCT : FLAGGED.SingleQubitCliffordTApprox) : 0 ≤ Ktot hCT := by
  unfold Ktot
  have := Klev_nonneg hCT
  have := Kcor_nonneg hCT
  have : 0 ≤ |cPrep hCT| := abs_nonneg _
  have : 0 ≤ |cPh hCT| := abs_nonneg _
  linarith

lemma Kanc_nonneg : 0 ≤ Kanc := by
  unfold Kanc
  have := cc2_nonneg
  have : 0 ≤ |C3| := abs_nonneg _
  linarith

/-! ## Eq. (16) -/

lemma bigL_ge {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : (n : ℝ) + 1 ≤ bigL n ε := by
  unfold bigL
  have := logb_inv_eps_ge hε hε2
  linarith

lemma bound16_ge {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    (n : ℝ) ^ 3 * ((2 : ℝ) ^ n * bigL n ε) ≤ bound16 n ε := by
  unfold bound16
  have hL := bigL_ge (n := n) hε hε2
  have hL0 : 0 < bigL n ε := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hy : 0 ≤ ((2 : ℝ) ^ n) ^ ((8 : ℝ) / 7) * bigL n ε ^ ((3 : ℝ) / 7) := by positivity
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hn3

lemma nL_le_bound16 {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    (n : ℝ) * bigL n ε ≤ bound16 n ε := by
  have h := bound16_ge hn hε hε2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := bigL_ge (n := n) hε hε2
  have hL0 : 0 ≤ bigL n ε := by linarith
  have hN : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn' (by norm_num)
  have h1 : bigL n ε ≤ (2 : ℝ) ^ n * bigL n ε := le_mul_of_one_le_left hL0 hN
  have h2 : (n : ℝ) * bigL n ε ≤ (n : ℝ) ^ 3 * ((2 : ℝ) ^ n * bigL n ε) :=
    mul_le_mul hn3 h1 hL0 (by positivity)
  linarith

lemma L_le_bound16 {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    bigL n ε ≤ bound16 n ε := by
  have h := nL_le_bound16 hn hε hε2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := bigL_ge (n := n) hε hε2
  have : bigL n ε ≤ (n : ℝ) * bigL n ε := le_mul_of_one_le_left (by linarith) hn'
  linarith

/-! ## The levels -/

/-- The parameters of a level (App. E1 (E2), p. 21; `LevelGoodStage`): `s_l ≥ 1`, `a + 1 ≤ n + 5`,
`s_l nL ≤ √D a_l < 2 s_l nL`. -/
lemma level_s_facts {n β τ B : ℕ} (hβ : β ≤ n) (hn : 1 ≤ n) {L : ℝ} (hL : (n : ℝ) ≤ L) {l : ℕ}
    (hs1 : sL 1 β n L l ≠ 0) {st : Stage n}
    (hst : LevelGoodStage cA cc2 n β τ B (sL 1 β n L l) (aL l) st) :
    1 ≤ sL 1 β n L l ∧ ((st.a : ℝ) + 1 ≤ n + 5) ∧
      (sL 1 β n L l : ℝ) * (n * L) ≤ Real.sqrt (2 ^ β) * aL l ∧
      Real.sqrt (2 ^ β) * aL l ≤ 2 * (n * L) * sL 1 β n L l := by
  obtain ⟨-, ⟨σ, ha, hσ⟩, -, -⟩ := hst
  have hs1' : 1 ≤ sL 1 β n L l := Nat.one_le_iff_ne_zero.2 hs1
  have hs1r : (1 : ℝ) ≤ sL 1 β n L l := by exact_mod_cast hs1'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnL : 0 < (n : ℝ) * L := by nlinarith
  have hx0 : 0 ≤ 1 * Real.sqrt (2 ^ β) * aL l / (n * L) := by
    have := aL_nonneg l
    positivity
  have hfl : (sL 1 β n L l : ℝ) ≤ 1 * Real.sqrt (2 ^ β) * aL l / (n * L) := Nat.floor_le hx0
  have hfl2 : 1 * Real.sqrt (2 ^ β) * aL l / (n * L) < (sL 1 β n L l : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [le_div_iff₀ hnL] at hfl
  rw [div_lt_iff₀ hnL] at hfl2
  refine ⟨hs1', ?_, by linarith, ?_⟩
  · have h2 : (2 : ℝ) ^ σ ≤ 9 * 2 ^ β := by
      have : (2 : ℝ) ^ σ * 1 ≤ (2 : ℝ) ^ σ * sL 1 β n L l :=
        mul_le_mul_of_nonneg_left hs1r (by positivity)
      linarith
    have h3 := sigma_le_of h2
    rw [ha]
    have h4 : σ + 1 + 1 ≤ n + 5 := by omega
    exact_mod_cast h4
  · have : ((sL 1 β n L l : ℝ) + 1) * (n * L) ≤ 2 * (n * L) * sL 1 β n L l := by nlinarith
    linarith

/-- **A level's queries before (E13)** (Lemma 3 and `LevelGoodStage`):
`Q_l ≤ C₃(∑_kα t_k + N_q log(1/δ))`. -/
lemma level_q_fact {n β τ B s : ℕ} {al δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {st : Stage n}
    (hst : LevelGoodStage cA cc2 n β τ B s al st) :
    qsum st δ ≤ |C3| * (36 * cA * al * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ n) +
      cc2 * s * ((n : ℝ) + 1) ^ 2 * Real.log (1 / δ)) := by
  obtain ⟨hgood, -, hNq, hαt⟩ := hst
  have hq := qsum_le hgood hδ0 hδ1
  have hlog : 0 ≤ Real.log (1 / δ) := (log_inv_pos hδ0 hδ1).le
  have h1 : (st.Nq : ℝ) * Real.log (1 / δ) ≤ cc2 * s * ((n : ℝ) + 1) ^ 2 * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right hNq hlog
  have h2 : ∑ u, st.α * st.t u + st.Nq * Real.log (1 / δ) ≤
      36 * cA * al * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ n) +
        cc2 * s * ((n : ℝ) + 1) ^ 2 * Real.log (1 / δ) := by linarith
  exact hq.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

/-- **The levels' queries** (p. 24: "`Q_l = O(a_l√D n)`", with `∑_l a_l = O(1)`). -/
lemma levels_q_sum {n β lstar : ℕ} (hn : 1 ≤ n) {L δ : ℝ} (hL : (n : ℝ) ≤ L)
    (hℓδ : Real.log (1 / δ) ≤ Kdel * L) (q : ℕ → ℝ) (s : ℕ → ℕ)
    (h : ∀ l, l < lstar → (s l : ℝ) * (n * L) ≤ Real.sqrt (2 ^ β) * aL l ∧
      q l ≤ |C3| * (36 * cA * aL l * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ n) +
        cc2 * s l * ((n : ℝ) + 1) ^ 2 * Real.log (1 / δ))) :
    ∑ l ∈ Finset.range lstar, q l ≤ 9 * Kq * n * Real.sqrt (2 ^ β) := by
  have hper : ∀ l, l < lstar → q l ≤ Kq * n * Real.sqrt (2 ^ β) * aL l := by
    intro l hl
    obtain ⟨hs, hq⟩ := h l hl
    exact level_q hn hL cc2_nonneg (abs_nonneg _) cA_pos.le Kdel_nonneg (aL_nonneg l) hℓδ hs hq
  have hK : 0 ≤ Kq * n * Real.sqrt (2 ^ β) := by
    have := Kq_nonneg
    positivity
  calc ∑ l ∈ Finset.range lstar, q l ≤
        ∑ l ∈ Finset.range lstar, Kq * n * Real.sqrt (2 ^ β) * aL l :=
        Finset.sum_le_sum fun l hl => hper l (Finset.mem_range.1 hl)
    _ = Kq * n * Real.sqrt (2 ^ β) * ∑ l ∈ Finset.range lstar, aL l := by rw [Finset.mul_sum]
    _ ≤ Kq * n * Real.sqrt (2 ^ β) * 9 := mul_le_mul_of_nonneg_left (sum_aL_le lstar) hK
    _ = 9 * Kq * n * Real.sqrt (2 ^ β) := by ring

/-- **The levels in Eq. (16)'s form** (p. 25: "Balancing these terms with `b = Θ(N^{3/7}L^{2/7})`
gives `O(n²N^{8/7}L^{3/7})`"). -/
lemma levels_rhs_le {n β τ lstar : ℕ} (hn : 1 ≤ n) (hβτ : β + τ = n) {L : ℝ} (hL1 : 1 ≤ L)
    (hlstar : lstar ≤ n + 2)
    (hτ1 : 1 / 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) ≤ 2 ^ τ)
    (hτ2 : (2 : ℝ) ^ τ ≤ 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7))
    {c Ka Kb Kc : ℝ} (hc : 0 ≤ c) (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) (hKc : 0 ≤ Kc) :
    (lstar : ℝ) * (2 * (c * Real.sqrt (2 ^ n))) +
        7 * Ka * (n : ℝ) ^ 2 * ((2 : ℝ) ^ n * Real.sqrt (Real.sqrt (2 ^ β) * L)) +
        9 * Kb * (n : ℝ) ^ 2 * (Real.sqrt (2 ^ β) * ((2 : ℝ) ^ τ) ^ 2) +
        9 * Kc * n * Real.sqrt (2 ^ β) * L ≤
      (6 * c + 14 * Ka + 27 * Kb + 9 * Kc) *
        ((n : ℝ) ^ 3 * (((2 : ℝ) ^ n) ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7) + (2 : ℝ) ^ n * L)) := by
  have hL0 : 0 < L := by linarith
  have h1 := level_main_le hβτ hL0 hτ1
  have h2 := level_b2_le hβτ hL0 hτ2
  have hSD : Real.sqrt ((2 : ℝ) ^ β) ≤ 2 ^ n := by
    have a1 : Real.sqrt ((2 : ℝ) ^ β) ≤ 2 ^ β := sqrt_le_self' (one_le_pow₀ (by norm_num))
    have a2 : (2 : ℝ) ^ β ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  set N : ℝ := (2 : ℝ) ^ n with hN
  set y := N ^ ((8 : ℝ) / 7) * L ^ ((3 : ℝ) / 7) with hy
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hy0 : 0 ≤ y := by positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn' (by norm_num)
  have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn' (by norm_num)
  have hSN : Real.sqrt N ≤ N := sqrt_le_self' hN1
  have hls : (lstar : ℝ) ≤ 3 * n := by
    have : (lstar : ℝ) ≤ n + 2 := by exact_mod_cast hlstar
    linarith
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  have hNL : N ≤ N * L := le_mul_of_one_le_right (by positivity) hL1
  have hA : (n : ℝ) ^ 2 * y ≤ (n : ℝ) ^ 3 * (y + N * L) := by
    have a1 : (n : ℝ) ^ 2 * y ≤ (n : ℝ) ^ 3 * y := mul_le_mul_of_nonneg_right hn2 hy0
    have a2 : (n : ℝ) ^ 3 * y ≤ (n : ℝ) ^ 3 * (y + N * L) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hn3
    linarith
  have hB : (n : ℝ) * N ≤ (n : ℝ) ^ 3 * (y + N * L) := by
    have a1 : (n : ℝ) * N ≤ (n : ℝ) ^ 3 * N := mul_le_mul_of_nonneg_right hn1 (by positivity)
    have a2 : (n : ℝ) ^ 3 * N ≤ (n : ℝ) ^ 3 * (y + N * L) :=
      mul_le_mul_of_nonneg_left (by linarith) hn3
    linarith
  have hC : (n : ℝ) * Real.sqrt (2 ^ β) * L ≤ (n : ℝ) ^ 3 * (y + N * L) := by
    have a1 : (n : ℝ) * Real.sqrt (2 ^ β) * L ≤ (n : ℝ) ^ 3 * (N * L) := by
      have e : (n : ℝ) * Real.sqrt (2 ^ β) * L = (n : ℝ) * (Real.sqrt (2 ^ β) * L) := by ring
      rw [e]
      exact mul_le_mul hn1 (mul_le_mul_of_nonneg_right hSD hL0.le) (by positivity) hn3
    have a2 : (n : ℝ) ^ 3 * (N * L) ≤ (n : ℝ) ^ 3 * (y + N * L) :=
      mul_le_mul_of_nonneg_left (by linarith) hn3
    linarith
  have t1 : (lstar : ℝ) * (2 * (c * Real.sqrt N)) ≤ 6 * c * ((n : ℝ) * N) := by
    calc (lstar : ℝ) * (2 * (c * Real.sqrt N)) ≤ (3 * n) * (2 * (c * N)) := by
          apply mul_le_mul hls _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSN hc) (by norm_num)
      _ = 6 * c * ((n : ℝ) * N) := by ring
  have t2 : 7 * Ka * (n : ℝ) ^ 2 * (N * Real.sqrt (Real.sqrt (2 ^ β) * L)) ≤
      14 * Ka * ((n : ℝ) ^ 2 * y) := by
    calc 7 * Ka * (n : ℝ) ^ 2 * (N * Real.sqrt (Real.sqrt (2 ^ β) * L)) ≤
          7 * Ka * (n : ℝ) ^ 2 * (2 * y) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 14 * Ka * ((n : ℝ) ^ 2 * y) := by ring
  have t3 : 9 * Kb * (n : ℝ) ^ 2 * (Real.sqrt (2 ^ β) * ((2 : ℝ) ^ τ) ^ 2) ≤
      27 * Kb * ((n : ℝ) ^ 2 * y) := by
    calc 9 * Kb * (n : ℝ) ^ 2 * (Real.sqrt (2 ^ β) * ((2 : ℝ) ^ τ) ^ 2) ≤
          9 * Kb * (n : ℝ) ^ 2 * (3 * y) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 27 * Kb * ((n : ℝ) ^ 2 * y) := by ring
  have u1 : 6 * c * ((n : ℝ) * N) ≤ 6 * c * ((n : ℝ) ^ 3 * (y + N * L)) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have u2 : 14 * Ka * ((n : ℝ) ^ 2 * y) ≤ 14 * Ka * ((n : ℝ) ^ 3 * (y + N * L)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have u3 : 27 * Kb * ((n : ℝ) ^ 2 * y) ≤ 27 * Kb * ((n : ℝ) ^ 3 * (y + N * L)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have u4 : 9 * Kc * n * Real.sqrt (2 ^ β) * L ≤ 9 * Kc * ((n : ℝ) ^ 3 * (y + N * L)) := by
    have e : 9 * Kc * n * Real.sqrt (2 ^ β) * L = 9 * Kc * ((n : ℝ) * Real.sqrt (2 ^ β) * L) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hC (by positivity)
  have e : (6 * c + 14 * Ka + 27 * Kb + 9 * Kc) * ((n : ℝ) ^ 3 * (y + N * L)) =
      6 * c * ((n : ℝ) ^ 3 * (y + N * L)) + 14 * Ka * ((n : ℝ) ^ 3 * (y + N * L)) +
        27 * Kb * ((n : ℝ) ^ 3 * (y + N * L)) + 9 * Kc * ((n : ℝ) ^ 3 * (y + N * L)) := by ring
  rw [e]
  linarith

/-- **The levels' cost** (App. E3, pp. 24–25): (E13) summed over the levels, with the changes of
basis, the rotations and the reflections, at most `K_lev` times Eq. (16)'s bound. -/
lemma levels_sum_T (hCT : FLAGGED.SingleQubitCliffordTApprox) {n β τ lstar B : ℕ} (hn : 1 ≤ n)
    {ε δ η : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hBS : BlockSize 1 n (bigL n ε) β τ) (hLC : LevelCount 1 1 n (bigL n ε) β lstar)
    (hlstar : lstar ≤ n + 2) (hB : B ≤ 4 * n) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hℓδ : Real.log (1 / δ) ≤ Kdel * bigL n ε) (hlam0 : 0 ≤ Real.logb 2 (2 / η))
    (hlam : Real.logb 2 (2 / η) ≤ Klam * bigL n ε) (lv : ℕ → Stage n)
    (hlv : ∀ l, l < lstar →
      LevelGoodStage cA cc2 n β τ B (sL 1 β n (bigL n ε) l) (aL l) (lv l))
    (T : ℕ → ℝ)
    (hT : ∀ l, l < lstar → T l ≤ stageCost (segmentCompile hCT) cc2
      ((2 : ℝ) ^ n * Real.sqrt ((B : ℝ) / (sL 1 β n (bigL n ε) l : ℝ)) +
        ((2 : ℝ) ^ τ) ^ 2 * B) (lv l) δ η) :
    ∑ l ∈ Finset.range lstar, T l ≤ Klev hCT * bound16 n ε := by
  have hβτ : β + τ = n := hBS.1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := bigL_ge (n := n) hε hε2
  have hnL : (n : ℝ) ≤ bigL n ε := by linarith
  have hL1 : 1 ≤ bigL n ε := by linarith
  have hb16 : 0 ≤ bound16 n ε := le_trans (by positivity) (L_le_bound16 hn hε hε2)
  rcases Nat.eq_zero_or_pos lstar with h0 | hpos
  · rw [h0, Finset.sum_range_zero]
    exact mul_nonneg (Klev_nonneg hCT) hb16
  have hreg : bigL n ε ≤ bigL0 1 n := by
    by_contra h
    have := hLC.2 (not_le.1 h)
    omega
  obtain ⟨hτ1, hτ2⟩ : 1 / 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * bigL n ε ^ ((2 : ℝ) / 7) ≤ 2 ^ τ ∧
      (2 : ℝ) ^ τ ≤ 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * bigL n ε ^ ((2 : ℝ) / 7) := by
    rcases hBS.2 with ⟨-, h1, h2⟩ | ⟨hlt, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd hreg (not_le.2 hlt)
  have hlev := levels_T (k := lstar) (τ := τ) hn hnL (Nat.cast_nonneg B) (by exact_mod_cast hB)
    cc2_nonneg (abs_nonneg C3) cA_pos.le Kdel_nonneg Klam_nonneg (K1_nonneg hCT) hℓδ hlam0 hlam T
    (fun l => qsum (lv l) δ) (fun l => sL 1 β n (bigL n ε) l) (fun l => (lv l).a)
    (fun l hl => by
      obtain ⟨h1, h2, h3, h4⟩ :=
        level_s_facts (by omega) hn hnL ((hLC.1 hreg).2 l hl) (hlv l hl)
      exact ⟨h1, h2, h3, h4, qsum_nonneg _ _, level_q_fact hδ0 hδ1 (hlv l hl), hT l hl⟩)
  refine hlev.1.trans ?_
  exact levels_rhs_le hn hβτ hL1 hlstar hτ1 hτ2 cc2_nonneg Ka_nonneg
    (by have := Kq_nonneg; have := cc2_nonneg; positivity : (0 : ℝ) ≤ 4 * cc2 * Kq)
    (by have := Kq_nonneg; have := Klam_nonneg; have := K1_nonneg hCT; positivity :
      (0 : ℝ) ≤ K1 hCT * (6 + Klam) * Kq)

/-! ## The corrections -/

lemma div_third (ℓ j n : ℝ) (hj : 0 < j) (hn : 0 < n) : ℓ / (j * n / 3) = 3 * ℓ / n * j⁻¹ := by
  field_simp

/-- **A correction's queries** (p. 24: "Simulating `e^{iG̃₁}` requires `O(α₁ + L)` queries"; p. 25:
"The short-time simulation bound in Lemma 3 therefore gives `O(1 + L/((j−1)n))` queries"). -/
lemma corr_facts {n β τ B : ℕ} (hn : 1 ≤ n) {L δ : ℝ} (hL0 : 0 ≤ L) (hLN : L ≤ 2 ^ n)
    (hbig : 120 * cA * (n : ℝ) ^ 2 ≤ Real.sqrt (2 ^ n)) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {j : ℕ} {st : Stage n} (hst : CorrGoodStage cc2 n β τ B st)
    (hα : st.α ≤ 80 * cA * (n : ℝ) ^ 2 * L / (((2 : ℝ) ^ n) ^ 2) ^ j) :
    (j = 0 → qsum st δ ≤ |C3| * (80 * cA * (n : ℝ) ^ 2 * L + Real.log (1 / δ))) ∧
      (1 ≤ j → qsum st δ ≤ |C3| * (1 + 3 * Real.log (1 / δ) / n * (j : ℝ)⁻¹)) := by
  obtain ⟨hgood, -, hNq, ht⟩ := hst
  have hlog : 0 < Real.log (1 / δ) := log_inv_pos hδ0 hδ1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 ≤ |C3| := abs_nonneg _
  have hcA := cA_pos
  have hsum : ∑ u, st.α * st.t u = st.Nq * st.α := by
    simp only [ht, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq := qsum_le hgood hδ0 hδ1
  rw [hsum] at hq
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [pow_zero, div_one] at hα
    rcases (by omega : st.Nq = 0 ∨ st.Nq = 1) with h0 | h1
    · rw [h0] at hq
      have : (0 : ℝ) ≤ 80 * cA * (n : ℝ) ^ 2 * L + Real.log (1 / δ) := by positivity
      calc qsum st δ ≤ |C3| * (((0 : ℕ) : ℝ) * st.α + ((0 : ℕ) : ℝ) * Real.log (1 / δ)) := hq
        _ = 0 := by simp
        _ ≤ _ := mul_nonneg hC this
    · rw [h1] at hq
      refine hq.trans (mul_le_mul_of_nonneg_left ?_ hC)
      push_cast
      linarith
  · intro hj
    rcases (by omega : st.Nq = 0 ∨ st.Nq = 1) with h0 | h1
    · rw [h0] at hq
      have : (0 : ℝ) ≤ 1 + 3 * Real.log (1 / δ) / n * (j : ℝ)⁻¹ := by positivity
      calc qsum st δ ≤ |C3| * (((0 : ℕ) : ℝ) * st.α + ((0 : ℕ) : ℝ) * Real.log (1 / δ)) := hq
        _ = 0 := by simp
        _ ≤ _ := mul_nonneg hC this
    · have hα0 : 0 < st.α := (hgood.2.2 ⟨0, by omega⟩).2.2.1.2.1
      obtain ⟨hθ0, hθ1, hθlog⟩ := corr_theta hn hL0 hLN hcA.le hbig hα0 hj hα
      have hs := qsum_short hgood hδ0 hδ1 ht rfl hθ0 hθ1
      rw [h1] at hs
      refine hs.trans (mul_le_mul_of_nonneg_left ?_ hC)
      have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hjn : 0 < (j : ℝ) * n / 3 := by positivity
      have h2 : Real.log (1 / δ) / Real.log (1 / (Real.exp 1 * st.α * |(1 : ℝ)| / 2)) ≤
          Real.log (1 / δ) / ((j : ℝ) * n / 3) := div_le_div_of_nonneg_left hlog.le hjn hθlog
      have e := div_third (Real.log (1 / δ)) j n hj' (by positivity)
      push_cast
      linarith

/-- **The corrections' cost** (p. 25), at most `K_cor` times Eq. (16)'s bound. -/
lemma corr_sum_T (hCT : FLAGGED.SingleQubitCliffordTApprox) {n β τ k B : ℕ} (hn : 1 ≤ n)
    (hβ : β ≤ n) {ε δ η : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hLN : bigL n ε ≤ 2 ^ n)
    (hB : B ≤ 4 * n) (hb2 : ((2 : ℝ) ^ τ) ^ 2 ≤ 4 * 2 ^ n) (hk : (k : ℝ) ≤ 2 * bigL n ε)
    (hlam0 : 0 ≤ Real.logb 2 (2 / η)) (hlam : Real.logb 2 (2 / η) ≤ Klam * bigL n ε)
    (cr : ℕ → Stage n) (hcr : ∀ j, j < k + 1 → CorrGoodStage cc2 n β τ B (cr j))
    (hqs : ∑ j ∈ Finset.range (k + 1), qsum (cr j) δ ≤ KC * (n : ℝ) ^ 2 * bigL n ε)
    (T : ℕ → ℝ)
    (hT : ∀ j, j < k + 1 → T j ≤ stageCost (segmentCompile hCT) cc2
      ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) (cr j) δ η) :
    ∑ j ∈ Finset.range (k + 1), T j ≤ Kcor hCT * bound16 n ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := bigL_ge (n := n) hε hε2
  have hnL : (n : ℝ) ≤ bigL n ε := by linarith
  have hT' : ∀ j, j < k + 1 → T j ≤ 2 * (cc2 * Real.sqrt (2 ^ n)) +
      (cc2 * ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) +
        K1 hCT * (((β + 1 + 1 : ℕ) : ℝ) + 1) + K1 hCT * Real.logb 2 (2 / η)) *
          qsum (cr j) δ := by
    intro j hj
    have h := hT j hj
    unfold stageCost at h
    rw [(hcr j hj).2.1] at h
    exact h
  have h := corr_T (k := k) hn hβ hnL hLN (Nat.cast_nonneg B) (by exact_mod_cast hB) cc2_nonneg
    (K1_nonneg hCT) Klam_nonneg KC_nonneg hlam0 hlam hb2 (by positivity) (by linarith) T
    (fun j => qsum (cr j) δ) (fun j => qsum_nonneg _ _) hqs hT'
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left (bound16_ge hn hε hε2) (Kcor_nonneg hCT)

/-! ## The counts of segments and rotations -/

/-- **The number of segments** is polynomial in `N` (p. 24, "make `N_sim` polynomial in `N`"):
`N_seg + 1 ≤ K_seg N⁴`. -/
lemma nseg_le {n β lstar J : ℕ} (hn : 1 ≤ n) (hβ : β ≤ n) {L : ℝ} (hL : (n : ℝ) ≤ L)
    (hLN : L ≤ 2 ^ n) (hlstar : lstar ≤ n + 2) (hJ : (J : ℝ) ≤ L + 2) (Nl Nc s : ℕ → ℕ)
    (hl : ∀ l, l < lstar → (s l : ℝ) * (n * L) ≤ Real.sqrt (2 ^ β) * aL l ∧
      (Nl l : ℝ) ≤ cc2 * s l * ((n : ℝ) + 1) ^ 2)
    (hc : ∀ j, j < J → Nc j ≤ 1) :
    (((∑ l ∈ Finset.range lstar, Nl l + ∑ j ∈ Finset.range J, Nc j : ℕ) : ℝ)) + 1 ≤
      Kseg * ((2 : ℝ) ^ n) ^ 4 := by
  have hnN : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hSD : Real.sqrt ((2 : ℝ) ^ β) ≤ 2 ^ n := by
    have a1 : Real.sqrt ((2 : ℝ) ^ β) ≤ 2 ^ β := sqrt_le_self' (one_le_pow₀ (by norm_num))
    have a2 : (2 : ℝ) ^ β ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hβ
    linarith
  set N : ℝ := (2 : ℝ) ^ n with hN
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hc0 := cc2_nonneg
  have hL1 : 1 ≤ L := le_trans hn' hL
  have hper : ∀ l, l < lstar → (Nl l : ℝ) ≤ 28 * cc2 * N ^ 3 := by
    intro l hlt
    obtain ⟨hs, hN'⟩ := hl l hlt
    have ha := aL_le_two_pi l
    have ha0 := aL_nonneg l
    have hpi := Real.pi_lt_d2
    have hs0 : (0 : ℝ) ≤ s l := Nat.cast_nonneg _
    have hnL1 : (1 : ℝ) ≤ n * L := by nlinarith
    have hsN : (s l : ℝ) ≤ 7 * N := by
      have h1 : (s l : ℝ) ≤ (s l : ℝ) * (n * L) := le_mul_of_one_le_right hs0 hnL1
      have h2 : Real.sqrt (2 ^ β) * aL l ≤ N * 7 :=
        mul_le_mul hSD (by linarith) ha0 (by positivity)
      linarith
    have hn1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    calc (Nl l : ℝ) ≤ cc2 * s l * ((n : ℝ) + 1) ^ 2 := hN'
      _ ≤ cc2 * (7 * N) * (4 * N ^ 2) := by gcongr
      _ = 28 * cc2 * N ^ 3 := by ring
  push_cast
  have hsl : ∑ l ∈ Finset.range lstar, (Nl l : ℝ) ≤ lstar * (28 * cc2 * N ^ 3) := by
    calc ∑ l ∈ Finset.range lstar, (Nl l : ℝ) ≤ ∑ _l ∈ Finset.range lstar, 28 * cc2 * N ^ 3 :=
          Finset.sum_le_sum fun l hl' => hper l (Finset.mem_range.1 hl')
      _ = lstar * (28 * cc2 * N ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsc : ∑ j ∈ Finset.range J, (Nc j : ℝ) ≤ J := by
    calc ∑ j ∈ Finset.range J, (Nc j : ℝ) ≤ ∑ _j ∈ Finset.range J, (1 : ℝ) :=
          Finset.sum_le_sum fun j hj => by exact_mod_cast hc j (Finset.mem_range.1 hj)
      _ = J := by simp
  have hls : (lstar : ℝ) ≤ 3 * N := by
    have : (lstar : ℝ) ≤ n + 2 := by exact_mod_cast hlstar
    linarith
  have hN3 : 0 ≤ 28 * cc2 * N ^ 3 := by positivity
  have hN4 : N ≤ N ^ 4 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN41 : 1 ≤ N ^ 4 := one_le_pow₀ hN1
  have e1 : (lstar : ℝ) * (28 * cc2 * N ^ 3) ≤ 84 * cc2 * N ^ 4 := by
    calc (lstar : ℝ) * (28 * cc2 * N ^ 3) ≤ 3 * N * (28 * cc2 * N ^ 3) :=
          mul_le_mul_of_nonneg_right hls hN3
      _ = 84 * cc2 * N ^ 4 := by ring
  unfold Kseg
  linarith

/-- **The number of rotations** is polynomial in `N` (p. 24: "The query bounds in Lemma 3 make
`N_rot` polynomial in `N`"): `N_rot + 1 ≤ K_r N⁴`. -/
lemma nrot_le {n β : ℕ} (hβ : β ≤ n) {L Nrot ql qc : ℝ} (hLN : L ≤ 2 ^ n)
    (hql : ql ≤ 9 * Kq * n * Real.sqrt (2 ^ β)) (hqc : qc ≤ KC * (n : ℝ) ^ 2 * L)
    (hN : Nrot ≤ |C3| * (ql + qc)) : Nrot + 1 ≤ Kr * ((2 : ℝ) ^ n) ^ 4 := by
  have hnN : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hSD : Real.sqrt ((2 : ℝ) ^ β) ≤ 2 ^ n := by
    have a1 : Real.sqrt ((2 : ℝ) ^ β) ≤ 2 ^ β := sqrt_le_self' (one_le_pow₀ (by norm_num))
    have a2 : (2 : ℝ) ^ β ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hβ
    linarith
  set N : ℝ := (2 : ℝ) ^ n with hN'
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hKq := Kq_nonneg
  have hKC := KC_nonneg
  have hC := abs_nonneg C3
  have h1 : (n : ℝ) * Real.sqrt (2 ^ β) ≤ N ^ 4 := by
    have a1 : (n : ℝ) * Real.sqrt (2 ^ β) ≤ N * N :=
      mul_le_mul hnN hSD (Real.sqrt_nonneg _) (by positivity)
    have a2 : N * N ≤ N ^ 4 := by
      calc N * N = N ^ 2 := by ring
        _ ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have h2 : (n : ℝ) ^ 2 * L ≤ N ^ 4 := by
    have a1 : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_left hLN (by positivity)
    have a2 : (n : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnN 2
    have a3 : (n : ℝ) ^ 2 * N ≤ N ^ 2 * N := mul_le_mul_of_nonneg_right a2 (by positivity)
    have a4 : N ^ 2 * N ≤ N ^ 4 := by
      calc N ^ 2 * N = N ^ 3 := by ring
        _ ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have h3 : ql + qc ≤ (9 * Kq + KC) * N ^ 4 := by
    have a1 : 9 * Kq * n * Real.sqrt (2 ^ β) ≤ 9 * Kq * N ^ 4 := by
      have e : 9 * Kq * n * Real.sqrt (2 ^ β) = 9 * Kq * ((n : ℝ) * Real.sqrt (2 ^ β)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have a2 : KC * (n : ℝ) ^ 2 * L ≤ KC * N ^ 4 := by
      have e : KC * (n : ℝ) ^ 2 * L = KC * ((n : ℝ) ^ 2 * L) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h2 hKC
    linarith
  have h4 : Nrot ≤ |C3| * ((9 * Kq + KC) * N ^ 4) := hN.trans (mul_le_mul_of_nonneg_left h3 hC)
  have hN41 : 1 ≤ N ^ 4 := one_le_pow₀ hN1
  unfold Kr
  have e : (|C3| * (9 * Kq + KC) + 1) * N ^ 4 = |C3| * ((9 * Kq + KC) * N ^ 4) + N ^ 4 := by ring
  rw [e]
  linarith

lemma mul_div_succ_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) : M * (ε / (8 * (M + 1))) ≤ ε / 8 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ## The ancillas -/

/-- **The ancillas** (p. 25: "`O(N√B + b²B) = O(nN)`"). -/
lemma anc_le {n τ B : ℕ} (hn : 1 ≤ n) (hB : B ≤ 4 * n) (hb2 : ((2 : ℝ) ^ τ) ^ 2 ≤ 4 * 2 ^ n) :
    ((⌊|C3| * ((n : ℝ) + 5)⌋₊ + ⌊cc2 * ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B)⌋₊ +
      ⌊cc2 * Real.sqrt (2 ^ n)⌋₊ + 1 + (B + 1) : ℕ) : ℝ) ≤ Kanc * ((n : ℝ) * 2 ^ n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := cc2_nonneg
  have hC := abs_nonneg C3
  have hB' : (B : ℝ) ≤ 4 * n := by exact_mod_cast hB
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hsB : Real.sqrt B ≤ 2 * n := by
    have h4 : Real.sqrt (4 * n) ≤ 2 * n := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    exact (Real.sqrt_le_sqrt hB').trans h4
  have f1 : (⌊|C3| * ((n : ℝ) + 5)⌋₊ : ℝ) ≤ |C3| * ((n : ℝ) + 5) := Nat.floor_le (by positivity)
  have f2 : (⌊cc2 * ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B)⌋₊ : ℝ) ≤
      cc2 * ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) := Nat.floor_le (by positivity)
  have f3 : (⌊cc2 * Real.sqrt (2 ^ n)⌋₊ : ℝ) ≤ cc2 * Real.sqrt (2 ^ n) :=
    Nat.floor_le (by positivity)
  set N : ℝ := (2 : ℝ) ^ n with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hnN : (n : ℝ) ≤ n * N := le_mul_of_one_le_right (by positivity) hN1
  have hNn : N ≤ n * N := le_mul_of_one_le_left (by positivity) hn'
  have g1 : |C3| * ((n : ℝ) + 5) ≤ 6 * |C3| * ((n : ℝ) * N) := by
    have : (n : ℝ) + 5 ≤ 6 * ((n : ℝ) * N) := by linarith
    calc |C3| * ((n : ℝ) + 5) ≤ |C3| * (6 * ((n : ℝ) * N)) := mul_le_mul_of_nonneg_left this hC
      _ = 6 * |C3| * ((n : ℝ) * N) := by ring
  have g2 : cc2 * (N * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) ≤ 18 * cc2 * ((n : ℝ) * N) := by
    have a1 : N * Real.sqrt B ≤ N * (2 * n) := mul_le_mul_of_nonneg_left hsB (by positivity)
    have a2 : ((2 : ℝ) ^ τ) ^ 2 * B ≤ (4 * N) * (4 * n) := mul_le_mul hb2 hB' hB0 (by positivity)
    have : N * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B ≤ 18 * ((n : ℝ) * N) := by nlinarith
    calc cc2 * (N * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) ≤ cc2 * (18 * ((n : ℝ) * N)) :=
          mul_le_mul_of_nonneg_left this hc
      _ = 18 * cc2 * ((n : ℝ) * N) := by ring
  have g3 : cc2 * Real.sqrt N ≤ cc2 * ((n : ℝ) * N) :=
    mul_le_mul_of_nonneg_left ((sqrt_le_self' hN1).trans hNn) hc
  have g4 : (B : ℝ) + 2 ≤ 6 * ((n : ℝ) * N) := by linarith
  push_cast
  unfold Kanc
  nlinarith

/-! ## Theorem 4 for one `n`, `ε` and `U` -/

lemma add_le_W {x y A Bq C : ℕ} (hx : x ≤ A) (hy : y ≤ Bq) : x + y ≤ A + Bq + C + 1 := by
  omega

lemma le_W {A Bq C : ℕ} : C ≤ A + Bq + C + 1 := by
  omega

/-- **Theorem 4 for one `n`, `ε` and `U`** (Algorithm 2 with Algorithm 4; App. E2 "Error analysis"
and App. E3 "Resource bounds", pp. 24–25), from part 3's plan. -/
theorem core (hCT : FLAGGED.SingleQubitCliffordTApprox) {n β τ lstar : ℕ} (hn6 : 6 ≤ n)
    (hBw : wordLength cA n ≤ 4 * n) (hbig : 120 * cA * (n : ℝ) ^ 2 ≤ Real.sqrt (2 ^ n))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hLN : bigL n ε ≤ 2 ^ n)
    (hBS : BlockSize 1 n (bigL n ε) β τ) (hLC : LevelCount 1 1 n (bigL n ε) β lstar)
    (hlstar : lstar ≤ n + 2) (U : Op n) (lv cr : ℕ → Stage n)
    (hlv : ∀ l, l < lstar →
      LevelGoodStage cA cc2 n β τ (wordLength cA n) (sL 1 β n (bigL n ε) l) (aL l) (lv l))
    (hcr : ∀ j, j < ⌈bigL n ε / n⌉₊ + 1 →
      CorrGoodStage cc2 n β τ (wordLength cA n) (cr j) ∧
        (cr j).α ≤ 80 * cA * (n : ℝ) ^ 2 * bigL n ε / (((2 : ℝ) ^ n) ^ 2) ^ j)
    (hid : ‖U - planProd ((List.range lstar).map lv ++
      (List.range (⌈bigL n ε / n⌉₊ + 1)).map cr)‖ ≤ ε / 8) :
    ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧ (ℓ : ℝ) ≤ Ktot hCT * bound16 n ε ∧
      (m : ℝ) ≤ Kanc * ((n : ℝ) * 2 ^ n) := by
  -- the parameters
  have hn1 : 1 ≤ n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hβτ : β + τ = n := hBS.1
  have hβ : β ≤ n := by omega
  have hL := bigL_ge (n := n) hε hε2
  have hnL : (n : ℝ) ≤ bigL n ε := by linarith
  have hL1 : 1 ≤ bigL n ε := by linarith
  have hL0 : 0 < bigL n ε := by linarith
  have hB2 : 2 ≤ wordLength cA n := by
    have := wordLength_ge3 one_le_cA n
    omega
  obtain ⟨B, hBdef⟩ : ∃ B, B = wordLength cA n := ⟨_, rfl⟩
  rw [← hBdef] at hlv hcr hBw hB2
  obtain ⟨k, hkdef⟩ : ∃ k, k = ⌈bigL n ε / n⌉₊ := ⟨_, rfl⟩
  rw [← hkdef] at hcr hid
  have hk : (k : ℝ) ≤ 2 * bigL n ε := by
    have h0 : 0 ≤ bigL n ε / n := by positivity
    have h1 := Nat.ceil_lt_add_one h0
    rw [← hkdef] at h1
    have h2 : bigL n ε / n ≤ bigL n ε := div_le_self hL0.le hn'
    linarith
  have hb2 : ((2 : ℝ) ^ τ) ^ 2 ≤ 4 * 2 ^ n := by
    rcases hBS.2 with ⟨hreg, -, hτ2⟩ | ⟨hreg, hmin, -⟩
    · exact b2_le_level hn1 hL0.le hreg hτ2
    · have := b2_le_corr hβτ hn1 hreg hmin
      have : (0 : ℝ) ≤ 2 ^ n := by positivity
      linarith
  have hreg_of : ∀ l, l < lstar → bigL n ε ≤ bigL0 1 n := by
    intro l hl
    by_contra h
    have := hLC.2 (not_le.1 h)
    omega
  have hsf : ∀ l, l < lstar → 1 ≤ sL 1 β n (bigL n ε) l ∧ (((lv l).a : ℝ) + 1 ≤ n + 5) ∧
      (sL 1 β n (bigL n ε) l : ℝ) * (n * bigL n ε) ≤ Real.sqrt (2 ^ β) * aL l ∧
      Real.sqrt (2 ^ β) * aL l ≤ 2 * (n * bigL n ε) * sL 1 β n (bigL n ε) l := fun l hl =>
    level_s_facts hβ hn1 hnL ((hLC.1 (hreg_of l hl)).2 l hl) (hlv l hl)
  -- the segments' precision `δ`
  obtain ⟨Nseg, hNseg⟩ : ∃ M : ℕ,
      M = ∑ l ∈ Finset.range lstar, (lv l).Nq + ∑ j ∈ Finset.range (k + 1), (cr j).Nq :=
    ⟨_, rfl⟩
  have hNsegK : (Nseg : ℝ) + 1 ≤ Kseg * ((2 : ℝ) ^ n) ^ 4 := by
    rw [hNseg]
    refine nseg_le hn1 hβ hnL hLN hlstar ?_ (fun l => (lv l).Nq) (fun j => (cr j).Nq)
      (fun l => sL 1 β n (bigL n ε) l) (fun l hl => ⟨(hsf l hl).2.2.1, (hlv l hl).2.2.1⟩)
      (fun j hj => (hcr j hj).1.2.2.1)
    push_cast
    have : bigL n ε / n ≤ bigL n ε := div_le_self hL0.le hn'
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ bigL n ε / n by positivity)
    rw [← hkdef] at h1
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (8 * ((Nseg : ℝ) + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ8 : δ ≤ ε / 8 := by
    rw [hδdef]
    exact div_le_div_of_nonneg_left hε.le (by norm_num)
      (by have := Nat.cast_nonneg (α := ℝ) Nseg; linarith)
  have hδ1 : δ < 1 / 2 := by linarith
  have hℓδ : Real.log (1 / δ) ≤ Kdel * bigL n ε := by
    rw [hδdef]
    exact log_delta_le hn1 hε hε2 one_le_Kseg (Nat.cast_nonneg _) hNsegK
  have hℓδ0 : 0 ≤ Real.log (1 / δ) := (log_inv_pos hδ0 hδ1).le
  -- the queries
  have hqlv : ∑ l ∈ Finset.range lstar, qsum (lv l) δ ≤ 9 * Kq * n * Real.sqrt (2 ^ β) :=
    levels_q_sum hn1 hnL hℓδ (fun l => qsum (lv l) δ) (fun l => sL 1 β n (bigL n ε) l)
      (fun l hl => ⟨(hsf l hl).2.2.1, level_q_fact hδ0 hδ1 (hlv l hl)⟩)
  have hcf : ∀ j, j < k + 1 →
      (j = 0 → qsum (cr j) δ ≤ |C3| * (80 * cA * (n : ℝ) ^ 2 * bigL n ε + Real.log (1 / δ))) ∧
      (1 ≤ j → qsum (cr j) δ ≤ |C3| * (1 + 3 * Real.log (1 / δ) / n * (j : ℝ)⁻¹)) :=
    fun j hj => corr_facts hn1 hL0.le hLN hbig hδ0 hδ1 (hcr j hj).1 (hcr j hj).2
  have hqcr : ∑ j ∈ Finset.range (k + 1), qsum (cr j) δ ≤ KC * (n : ℝ) ^ 2 * bigL n ε := by
    refine corr_queries hn1 (fun j => qsum (cr j) δ) hnL hLN (abs_nonneg _) cA_pos.le
      Kdel_nonneg hℓδ0 hℓδ hk ((hcf 0 (by omega)).1 rfl) ?_
    intro j hj
    have h := (hcf (j + 1) (by omega)).2 (by omega)
    rw [Nat.cast_succ] at h
    exact h
  -- the rotations' precision `η`
  obtain ⟨Nrot, hNrot⟩ : ∃ M : ℝ,
      M = ∑ l ∈ Finset.range lstar, rsum (lv l) δ + ∑ j ∈ Finset.range (k + 1), rsum (cr j) δ :=
    ⟨_, rfl⟩
  have hNrot0 : 0 ≤ Nrot := by
    rw [hNrot]
    exact add_nonneg (Finset.sum_nonneg fun l _ => rsum_nonneg _ _)
      (Finset.sum_nonneg fun j _ => rsum_nonneg _ _)
  have hNrotq : Nrot ≤ |C3| * (∑ l ∈ Finset.range lstar, qsum (lv l) δ +
      ∑ j ∈ Finset.range (k + 1), qsum (cr j) δ) := by
    rw [hNrot, mul_add, Finset.mul_sum, Finset.mul_sum]
    apply add_le_add
    · exact Finset.sum_le_sum fun l hl => rsum_le (hlv l (Finset.mem_range.1 hl)).1 hδ0 hδ1
    · exact Finset.sum_le_sum fun j hj => rsum_le (hcr j (Finset.mem_range.1 hj)).1.1 hδ0 hδ1
  have hNrotK : Nrot + 1 ≤ Kr * ((2 : ℝ) ^ n) ^ 4 := nrot_le hβ hLN hqlv hqcr hNrotq
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (8 * (Nrot + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hη8 : η ≤ ε / 8 := by
    rw [hηdef]
    exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have hη1 : η < 1 := by linarith
  have hlam : Real.logb 2 (2 / η) ≤ Klam * bigL n ε := by
    rw [hηdef]
    exact logb_eta_le hn1 hε hε2 one_le_Kr hNrot0 hNrotK
  have hlam0 : 0 ≤ Real.logb 2 (2 / η) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hη0]; linarith)
  -- the ancillas `W`
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ, W = ⌊|C3| * ((n : ℝ) + 5)⌋₊ +
      ⌊cc2 * ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B)⌋₊ +
      ⌊cc2 * Real.sqrt (2 ^ n)⌋₊ + 1 := ⟨_, rfl⟩
  have hWb : ⌊cc2 * Real.sqrt (2 ^ n)⌋₊ ≤ W := by rw [hWdef]; exact le_W
  -- the levels' programs
  have hPlv : ∀ l, ∃ P : Program ((n + W) + (B + 1)), l < lstar →
      (tCount P : ℝ) ≤ stageCost (segmentCompile hCT) cc2
        ((2 : ℝ) ^ n * Real.sqrt ((B : ℝ) / (sL 1 β n (bigL n ε) l : ℝ)) +
          ((2 : ℝ) ^ τ) ^ 2 * B) (lv l) δ η ∧
      ApproxOp P (stageOp (lv l)) (rsum (lv l) δ * η + (lv l).Nq * δ) := by
    intro l
    by_cases hl : l < lstar
    · obtain ⟨hs1, ha5, -, -⟩ := hsf l hl
      have hgood := (hlv l hl).1
      have hW1 : ∀ u, (segC (lv l) δ u).1 + ⌊cc2 * ((2 : ℝ) ^ n *
          Real.sqrt ((B : ℝ) / (sL 1 β n (bigL n ε) l : ℝ)) + ((2 : ℝ) ^ τ) ^ 2 * B)⌋₊ ≤ W := by
        intro u
        have h1 := ancilla_le hgood hδ0 hδ1 u
        have h2 : ⌊|C3| * (((lv l).a : ℝ) + 1)⌋₊ ≤ ⌊|C3| * ((n : ℝ) + 5)⌋₊ :=
          Nat.floor_le_floor (mul_le_mul_of_nonneg_left ha5 (abs_nonneg _))
        have h3 : ⌊cc2 * ((2 : ℝ) ^ n * Real.sqrt ((B : ℝ) / (sL 1 β n (bigL n ε) l : ℝ)) +
            ((2 : ℝ) ^ τ) ^ 2 * B)⌋₊ ≤
            ⌊cc2 * ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B)⌋₊ := by
          apply Nat.floor_le_floor
          apply mul_le_mul_of_nonneg_left _ cc2_nonneg
          have : Real.sqrt ((B : ℝ) / (sL 1 β n (bigL n ε) l : ℝ)) ≤ Real.sqrt B :=
            Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hs1))
          have : (0 : ℝ) ≤ 2 ^ n := by positivity
          nlinarith
        rw [hWdef]
        exact add_le_W (h1.trans h2) h3
      obtain ⟨P, h1, h2⟩ := stage_bound (segmentCompile hCT) (lv l) hgood hδ0 hδ1 hη0 hη1 hW1 hWb
      exact ⟨P, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hl⟩
  choose Plv hPlv using hPlv
  -- the corrections' programs
  have hPcr : ∀ j, ∃ P : Program ((n + W) + (B + 1)), j < k + 1 →
      (tCount P : ℝ) ≤ stageCost (segmentCompile hCT) cc2
        ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) (cr j) δ η ∧
      ApproxOp P (stageOp (cr j)) (rsum (cr j) δ * η + (cr j).Nq * δ) := by
    intro j
    by_cases hj : j < k + 1
    · obtain ⟨⟨hgood, ha, -, -⟩, -⟩ := hcr j hj
      have hW1 : ∀ u, (segC (cr j) δ u).1 +
          ⌊cc2 * ((2 : ℝ) ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B)⌋₊ ≤ W := by
        intro u
        have h1 := ancilla_le hgood hδ0 hδ1 u
        have ha5 : ((cr j).a : ℝ) + 1 ≤ n + 5 := by
          rw [ha]
          have : β + 1 + 1 + 1 ≤ n + 5 := by omega
          exact_mod_cast this
        have h2 : ⌊|C3| * (((cr j).a : ℝ) + 1)⌋₊ ≤ ⌊|C3| * ((n : ℝ) + 5)⌋₊ :=
          Nat.floor_le_floor (mul_le_mul_of_nonneg_left ha5 (abs_nonneg _))
        rw [hWdef]
        exact add_le_W (h1.trans h2) le_rfl
      obtain ⟨P, h1, h2⟩ := stage_bound (segmentCompile hCT) (cr j) hgood hδ0 hδ1 hη0 hη1 hW1 hWb
      exact ⟨P, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose Pcr hPcr using hPcr
  -- the accumulated phase
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ,
      Φ = (((List.range lstar).map lv ++ (List.range (k + 1)).map cr).map Stage.φ).sum := ⟨_, rfl⟩
  obtain ⟨Pφ, hPφt, hPφ⟩ := phase_piece hCT (n := n) (W := W) (B := B)
    (by rw [hWdef]; omega) Φ (η := ε / 8) (by positivity) (by linarith)
  -- the pieces in sequence
  have hAlv : ApproxOp ((List.range lstar).flatMap Plv)
      ((List.range lstar).foldl (fun X i => stageOp (lv i) * X) 1)
      (∑ i ∈ Finset.range lstar, (rsum (lv i) δ * η + (lv i).Nq * δ)) ∧
      ‖(List.range lstar).foldl (fun X i => stageOp (lv i) * X) 1‖ ≤ 1 :=
    approxOp_range Plv (fun l => stageOp (lv l)) (fun l => rsum (lv l) δ * η + (lv l).Nq * δ)
      lstar (fun l hl => (hPlv l hl).2)
      (fun l hl => norm_le_one_of_unitary (stageOp_mem (hlv l hl).1))
      (fun l _ => add_nonneg (mul_nonneg (rsum_nonneg _ _) hη0.le)
        (mul_nonneg (Nat.cast_nonneg _) hδ0.le))
  have hAcr : ApproxOp ((List.range (k + 1)).flatMap Pcr)
      ((List.range (k + 1)).foldl (fun X i => stageOp (cr i) * X) 1)
      (∑ i ∈ Finset.range (k + 1), (rsum (cr i) δ * η + (cr i).Nq * δ)) ∧
      ‖(List.range (k + 1)).foldl (fun X i => stageOp (cr i) * X) 1‖ ≤ 1 :=
    approxOp_range Pcr (fun j => stageOp (cr j)) (fun j => rsum (cr j) δ * η + (cr j).Nq * δ)
      (k + 1) (fun j hj => (hPcr j hj).2)
      (fun j hj => norm_le_one_of_unitary (stageOp_mem (hcr j hj).1.1))
      (fun j _ => add_nonneg (mul_nonneg (rsum_nonneg _ _) hη0.le)
        (mul_nonneg (Nat.cast_nonneg _) hδ0.le))
  obtain ⟨hA1, hN1⟩ := hAlv
  obtain ⟨hA2, hN2⟩ := hAcr
  have he2 : 0 ≤ ∑ i ∈ Finset.range (k + 1), (rsum (cr i) δ * η + (cr i).Nq * δ) :=
    Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (rsum_nonneg _ _) hη0.le)
      (mul_nonneg (Nat.cast_nonneg _) hδ0.le)
  have he1 : 0 ≤ ∑ i ∈ Finset.range lstar, (rsum (lv i) δ * η + (lv i).Nq * δ) :=
    Finset.sum_nonneg fun l _ => add_nonneg (mul_nonneg (rsum_nonneg _ _) hη0.le)
      (mul_nonneg (Nat.cast_nonneg _) hδ0.le)
  have hA12 := approxOp_append hA1 hA2 hN1 he2
  have hG12 : ‖(List.range (k + 1)).foldl (fun X i => stageOp (cr i) * X) 1 *
      (List.range lstar).foldl (fun X i => stageOp (lv i) * X) 1‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hN2).trans hN1)
  have hA := approxOp_append hA12 hPφ hG12 (by positivity : (0 : ℝ) ≤ ε / 8)
  have hG : ‖(eI Φ • (1 : Op n)) * ((List.range (k + 1)).foldl (fun X i => stageOp (cr i) * X) 1 *
      (List.range lstar).foldl (fun X i => stageOp (lv i) * X) 1)‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_eI_smul_one_le Φ)).trans hG12)
  have hGU : ‖(eI Φ • (1 : Op n)) * ((List.range (k + 1)).foldl (fun X i => stageOp (cr i) * X) 1 *
      (List.range lstar).foldl (fun X i => stageOp (lv i) * X) 1) - U‖ ≤ ε / 8 := by
    rw [hΦ, ← planProd_split, norm_sub_rev]
    exact hid
  -- the catalyst
  obtain ⟨Pc, hPct, hPc⟩ := Classical.choose_spec (catalystPrep hCT) B hB2 (ε / 16)
    (by positivity) (by linarith)
  have hE := epsApprox_wrap hA hG hGU (add_nonneg (add_nonneg he1 he2) (by positivity))
    (by positivity) (by positivity) Pc hPc
  refine ⟨_, _, LIUSELECT.epsApprox_mono ?_ hE, ?_, ?_⟩
  · -- the error: `(N_rotη + N_segδ) + ε/8 + 2δ_c + ε/8 ≤ 5ε/8`
    have hs1 : ∑ l ∈ Finset.range lstar, (rsum (lv l) δ * η + ((lv l).Nq : ℝ) * δ) =
        (∑ l ∈ Finset.range lstar, rsum (lv l) δ) * η +
          (∑ l ∈ Finset.range lstar, ((lv l).Nq : ℝ)) * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    have hs2 : ∑ j ∈ Finset.range (k + 1), (rsum (cr j) δ * η + ((cr j).Nq : ℝ) * δ) =
        (∑ j ∈ Finset.range (k + 1), rsum (cr j) δ) * η +
          (∑ j ∈ Finset.range (k + 1), ((cr j).Nq : ℝ)) * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    have h2 : Nrot * η ≤ ε / 8 := by rw [hηdef]; exact mul_div_succ_le hNrot0 hε.le
    have h3 : (Nseg : ℝ) * δ ≤ ε / 8 := by
      rw [hδdef]; exact mul_div_succ_le (Nat.cast_nonneg _) hε.le
    rw [hNrot] at h2
    rw [hNseg] at h3
    push_cast at h3
    rw [hs1, hs2]
    linarith
  · -- the T-count
    have e1 : tCount (((List.range lstar).flatMap Plv ++ (List.range (k + 1)).flatMap Pcr) ++ Pφ) =
        ∑ l ∈ Finset.range lstar, tCount (Plv l) + ∑ j ∈ Finset.range (k + 1), tCount (Pcr j) +
          tCount Pφ := by
      rw [tCount_append, tCount_append, tCount_flatMap_range, tCount_flatMap_range]
    rw [e1]
    push_cast
    have hTlv := levels_sum_T hCT hn1 hε hε2 hBS hLC hlstar hBw hδ0 hδ1 hℓδ hlam0 hlam lv hlv
      (fun l => (tCount (Plv l) : ℝ)) (fun l hl => (hPlv l hl).1)
    have hTcr := corr_sum_T hCT (k := k) hn1 hβ hε hε2 hLN hBw hb2 hk hlam0 hlam cr
      (fun j hj => (hcr j hj).1) hqcr (fun j => (tCount (Pcr j) : ℝ)) (fun j hj => (hPcr j hj).1)
    have hb16 := L_le_bound16 hn1 hε hε2
    have hTc : (tCount Pc : ℝ) ≤ 260 * |cPrep hCT| * bound16 n ε := by
      have hX0 : 0 ≤ (B : ℝ) * Real.log (B / (ε / 16)) := by
        have hB1 : (1 : ℝ) ≤ B / (ε / 16) := by
          rw [le_div_iff₀ (by positivity)]
          have : (2 : ℝ) ≤ B := by exact_mod_cast hB2
          linarith
        have := Real.log_nonneg hB1
        positivity
      have h1 : (tCount Pc : ℝ) ≤ |cPrep hCT| * ((B : ℝ) * Real.log (B / (ε / 16))) :=
        hPct.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX0)
      have h2 := catalyst_log_le hn1 hB2 hBw hε hε2
      have h3 := nL_le_bound16 hn1 hε hε2
      have h4 : |cPrep hCT| * ((B : ℝ) * Real.log (B / (ε / 16))) ≤
          |cPrep hCT| * (260 * n * bigL n ε) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h5 : |cPrep hCT| * (260 * n * bigL n ε) ≤ |cPrep hCT| * (260 * bound16 n ε) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        linarith
      linarith
    have hTφ : (tCount Pφ : ℝ) ≤ 5 * |cPh hCT| * bound16 n ε := by
      have hX0 : 0 ≤ Real.logb 2 (2 / (ε / 8)) :=
        Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
      have h1 : (tCount Pφ : ℝ) ≤ |cPh hCT| * Real.logb 2 (2 / (ε / 8)) :=
        hPφt.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX0)
      have h2 := phase_log_le hn1 hε hε2
      have h4 : |cPh hCT| * Real.logb 2 (2 / (ε / 8)) ≤ |cPh hCT| * (5 * bigL n ε) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h5 : |cPh hCT| * (5 * bigL n ε) ≤ |cPh hCT| * (5 * bound16 n ε) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        linarith
      linarith
    unfold Ktot
    linarith
  · -- the ancillas
    rw [hWdef]
    exact anc_le hn1 hBw hb2

/-! ## The statement -/

/-- **The statement of item `LIUUSYN`** (proof of the frozen `Statement`): given the flagged
single-qubit synthesis, Theorem 4 with Eq. (16). -/
theorem statement : Statement := by
  intro hCT
  obtain ⟨n₃, hn₃⟩ := part3_explicit
  obtain ⟨nB, hnB⟩ := eventually_wordLength_le
  obtain ⟨nθ, hnθ⟩ := eventually_sq_le (120 * cA)
  refine ⟨max n₃ (max nB nθ), Ktot hCT + Kanc, ?_⟩
  intro n hn U hU ε hε hε2 hLN
  have h3 : n₃ ≤ n := le_trans (le_max_left _ _) hn
  have hB : nB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hθ : nθ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨hn6, β, τ, lstar, hBS, hLC, hlstar, hrest⟩ := hn₃ n h3 ε hε hε2 hLN
  obtain ⟨lv, cr, hlv, hcr, hid⟩ := hrest U hU
  rw [Nat.add_comm 1] at hcr hid
  obtain ⟨ℓ, m, hE, hℓ, hm⟩ :=
    core hCT hn6 (hnB n hB) (hnθ n hθ) hε hε2 hLN hBS hLC hlstar U lv cr hlv hcr hid
  have hn1 : 1 ≤ n := by omega
  have h16 : 0 ≤ bound16 n ε :=
    le_trans (le_trans (by linarith [bigL_ge (n := n) hε hε2]) (L_le_bound16 hn1 hε hε2)) le_rfl
  refine ⟨ℓ, m, hE, ?_, ?_⟩
  · refine hℓ.trans (mul_le_mul_of_nonneg_right ?_ h16)
    linarith [Kanc_nonneg]
  · refine hm.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [Ktot_nonneg hCT]

end

end QAlgLib.LIUUSYN
