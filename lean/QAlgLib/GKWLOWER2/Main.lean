import QAlgLib.GKWLOWER2.Statement
import QAlgLib.GKWPACK2.Main
import QAlgLib.AGCLIFF.Count

/-!
# GKWLOWER2: proof of Proposition 4.13 and Theorem 4.3 for every small `ε`

Item `GKWLOWER2` (`items/GKWLOWER2/ITEM.md`). The source's route (GKW24 pp. 26 and 28), as item
`GKWLOWER` ran it, with three results from other items:

* **Fact 4.16** for every `ε` below a constant: item `GKWPACK2`'s `fact_4_16`, under the flagged lower
  bound on the covering numbers of the unitary group (`FLAGGED.UnitaryCoveringLowerBound`, proof not
  found yet). This is the only place where the flagged result enters.
* **The number of Clifford unitaries** up to a scalar: item `AGCLIFF`'s `cliffordCount`, proved.
* **Claim 4.11**: item `CTADAPTIVE`'s `claim_4_11`.

The counting lemmas (`card_le_of_bad`, `card_code_le`) and the real-number steps (`log_step`,
`count_arith`, `sqrt_logb_le`, `exists_isFloor`) are item `GKWLOWER`'s, reused as they are: none of them
has a condition that links `ε` and `n` (`sqrt_logb_le` asks for `ε ≤ 1/36`). What is run again here is
the assembly, which item `GKWLOWER` wrote for `2^n ε ≤ ε₁` and `4^n ε ≤ ε₁`:

* `exists_hard_unitary`: the counting argument at one `n` and one small enough `ε` (`hL`).
* `proposition_4_13`: Fact 4.16 at the error `3ε`, and `ε₀` small enough for the counting.
* `theorem_4_3_of_proposition_4_13`: the reduction through Claim 4.11, at the error `√(6ε)`.
* `theorem_4_3`, `statement`.
-/

namespace QAlgLib.GKWLOWER2

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open QAlgLib.PAULI (UOp cliffordGroup)
open QAlgLib.GKWLOWER (card_le_of_bad card_code_le log_step count_arith sqrt_logb_le exists_isFloor
  traceDist_symm)
open scoped ENNReal

noncomputable section

/-- **The counting argument of Proposition 4.13 at one `n` and one `ε`** (GKW24 p. 28: "the same
counting argument used in the proof of Proposition 4.12, but now with the unitaries `U = U_j` for each
`j ∈ [N]` from Fact 4.16").

Let `S K` be a finite set of at most `2^{c₀ K²}` unitaries that contains every `K`-qubit Clifford
unitary up to a scalar, and let `U_1, …, U_N` be `n`-qubit operators, `N ≥ (1/(3ε))^{c₁ 4^n}`, whose
Choi states are pairwise at trace distance at least `3ε`. If `c² · 8(2 + c₀) = c₁` and
`c₁ log₂(1/ε) > 4c₁ + 26 + 24c₀`, then for some `j` every Clifford circuit with Pauli postselection that
prepares a state within `ε` of the Choi state of `U_j` has at least `c 2^n √(log₂(1/ε))` magic states.
No condition links `ε` and `n`.

If not, each `U_j` has a circuit with fewer than `T = ⌈c 2^n √(log₂(1/ε))⌉` magic states; the canonical
forms of Lemma 4.8 then tell the `U_j` apart (`card_le_of_bad`), so `N` is at most the number of
canonical forms (`card_code_le`), and the two counts give `c₁ log₂(1/ε) ≤ 4c₁ + 26 + 24c₀`
(`log_step`, `count_arith`). -/
theorem exists_hard_unitary {c0 c₁ c ε : ℝ} {n N : ℕ} (hc0 : 0 ≤ c0) (hc₁ : 0 < c₁) (hc : 0 ≤ c)
    (hcc : c ^ 2 * (8 * (2 + c0)) = c₁) (S : (K : ℕ) → Finset (UOp K))
    (hScard : ∀ K : ℕ, ((S K).card : ℝ) ≤ (2 : ℝ) ^ (c0 * (K : ℝ) ^ 2))
    (hScover : ∀ K, ∀ C ∈ cliffordGroup K, ∃ D ∈ S K, ∃ z : ℂ, (C : Op K) = z • (D : Op K))
    (hε : 0 < ε) (hL : 4 * c₁ + 26 + 24 * c0 < c₁ * Real.logb 2 (1 / ε)) (U : Fin N → Op n)
    (hN : (1 / (3 * ε)) ^ (c₁ * (4 : ℝ) ^ n) ≤ (N : ℝ))
    (hsep : ∀ j k, j ≠ k →
      3 * ε ≤ traceDist (ketbra (choiState (U j))) (ketbra (choiState (U k)))) :
    ∃ j : Fin N, ∀ (t a : ℕ) (𝒞 : PostCircuit (n + n + t + a)) (φ : State (n + n)),
      ‖φ‖ = 1 → 𝒞.Maps (ket 0) φ → traceDist (ketbra φ) (ketbra (choiState (U j))) ≤ ε →
        c * 2 ^ n * √(Real.logb 2 (1 / ε)) ≤ (t : ℝ) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈c * 2 ^ n * √(Real.logb 2 (1 / ε))⌉₊ := ⟨_, rfl⟩
  by_contra hcon
  have hbad : ∀ j : Fin N, ∃ (t a : ℕ) (𝒞 : PostCircuit (n + n + t + a)) (φ : State (n + n)),
      ‖φ‖ = 1 ∧ 𝒞.Maps (ket 0) φ ∧ traceDist (ketbra φ) (ketbra (choiState (U j))) ≤ ε ∧
        t < T := by
    intro j
    by_contra hj
    refine hcon ⟨j, fun t a 𝒞 φ hφ hM hd => ?_⟩
    by_contra ht
    rw [not_le] at ht
    exact hj ⟨t, a, 𝒞, φ, hφ, hM, hd, by rw [hT]; exact Nat.lt_ceil.2 ht⟩
  have hcard := card_le_of_bad S hScover (fun j => ketbra (choiState (U j))) hε hsep hbad
  have hup := card_code_le hc0 S hScard n T
  have hlog := log_step hc₁ hε (hN.trans ((Nat.cast_le.2 hcard).trans hup))
  have hLpos : 0 < Real.logb 2 (1 / ε) := by
    by_contra h
    have h' := mul_nonpos_of_nonneg_of_nonpos hc₁.le (not_lt.1 h)
    linarith
  have hB : 0 ≤ c * 2 ^ n * √(Real.logb 2 (1 / ε)) :=
    mul_nonneg (mul_nonneg hc (by positivity)) (Real.sqrt_nonneg _)
  have hTle : (T : ℝ) ≤ c * 2 ^ n * √(Real.logb 2 (1 / ε)) + 1 := by
    rw [hT]
    exact (Nat.ceil_lt_add_one hB).le
  have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have key := count_arith hc0 hc hcc (one_le_pow₀ one_le_two) (Nat.cast_nonneg n) hn2 hLpos.le
    (Nat.cast_nonneg T) hTle rfl hlog
  linarith

/-- **Proposition 4.13** (GKW24 p. 27) for every `ε` below a constant and without its `log(1/ε)` term,
under the flagged lower bound on the covering numbers of the unitary group. With `c₀` the constant of
the number of Clifford unitaries, `c₁, ε′` those of Fact 4.16 and `L₀ = (4c₁ + 26 + 24c₀)/c₁`, the
constants are `c = √(c₁/(8(2 + c₀)))` and `ε₀ = min(ε′/3, 2^{−(L₀ + 1)})`: Fact 4.16 is used at the
error `3ε`, and `ε ≤ 2^{−(L₀ + 1)}` is what "since `ε < 1/8`" (p. 28, in the proof of Proposition 4.12,
whose counting this one reuses) becomes with these constants. -/
theorem proposition_4_13 (hcov : FLAGGED.UnitaryCoveringLowerBound) : Proposition_4_13 := by
  obtain ⟨c0, hc0, hCC⟩ := AGCLIFF.cliffordCount
  choose S hScard hScover using hCC
  obtain ⟨c₁, c₂, ε₀, hc₁, -, hε₀, hF⟩ := GKWPACK2.fact_4_16 hcov
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = (4 * c₁ + 26 + 24 * c0) / c₁ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(c₁ / (8 * (2 + c0))) := ⟨_, rfl⟩
  have hc_pos : 0 < c := by
    rw [hc]
    exact Real.sqrt_pos.2 (by positivity)
  have hcc : c ^ 2 * (8 * (2 + c0)) = c₁ := by
    rw [hc, Real.sq_sqrt (show (0 : ℝ) ≤ c₁ / (8 * (2 + c0)) by positivity)]
    exact div_mul_cancel₀ c₁ (by positivity)
  refine ⟨c, min (ε₀ / 3) ((2 : ℝ) ^ (-(L0 + 1))), hc_pos,
    lt_min (by positivity) (Real.rpow_pos_of_pos two_pos _), ?_⟩
  intro n hn ε hε hεε
  have h3ε : 3 * ε ≤ ε₀ := by
    have := hεε.trans (min_le_left _ _)
    linarith
  -- `log₂(1/ε) ≥ L₀ + 1`
  have hL : L0 + 1 ≤ Real.logb 2 (1 / ε) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), le_div_iff₀ hε]
    calc (2 : ℝ) ^ (L0 + 1) * ε ≤ (2 : ℝ) ^ (L0 + 1) * (2 : ℝ) ^ (-(L0 + 1)) :=
          mul_le_mul_of_nonneg_left (hεε.trans (min_le_right _ _)) (by positivity)
      _ = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have hL' : 4 * c₁ + 26 + 24 * c0 < c₁ * Real.logb 2 (1 / ε) := by
    have h1 : L0 < Real.logb 2 (1 / ε) := by linarith
    rw [hL0, div_lt_iff₀ hc₁] at h1
    linarith
  -- the packing of Fact 4.16 at the error `3ε`
  obtain ⟨N, hN, -, U, hU, hsep⟩ := hF n hn (3 * ε) (by positivity) h3ε
  obtain ⟨j, hj⟩ := exists_hard_unitary hc0.le hc₁ hc_pos.le hcc S hScard hScover hε hL' U hN hsep
  exact ⟨U j, hU j, hj⟩

/-- **The reduction through Claim 4.11** (GKW24 p. 26: "By Claim 4.11, it suffices to prove the following
Proposition 4.12 and Proposition 4.13 to obtain Theorem 4.2 and Theorem 4.3 respectively"), for every
`ε` below a constant. Proposition 4.13 with the constants `c, ε₀`, taken at the error `√(6ε)`, gives
Theorem 4.3 with `c/4` and `min(ε₀²/6, 1/36)`. It uses no flagged result. -/
theorem theorem_4_3_of_proposition_4_13 (h : Proposition_4_13) : Theorem_4_3 := by
  obtain ⟨c, ε₀, hc, hε₀, h⟩ := h
  refine ⟨c / 4, min (ε₀ ^ 2 / 6) (1 / 36), by positivity, lt_min (by positivity) (by norm_num), ?_⟩
  intro n hn ε hε hεε
  have hε36 : ε ≤ 1 / 36 := hεε.trans (min_le_right _ _)
  have hε6 : ε < 1 / 6 := by linarith
  have hδ : 0 < √(6 * ε) := Real.sqrt_pos.2 (by positivity)
  have hδε : √(6 * ε) ≤ ε₀ := by
    rw [Real.sqrt_le_left hε₀.le]
    have := hεε.trans (min_le_left _ _)
    linarith
  obtain ⟨U, hU, hP⟩ := h n hn (√(6 * ε)) hδ hδε
  refine ⟨U, hU, fun a 𝒜 hH hI => ?_⟩
  -- a circuit with `𝒯(𝒜) = ∞` meets the bound
  rcases eq_or_ne 𝒜.Tworst ⊤ with htop | htop
  · rw [htop]
    exact le_top
  obtain ⟨t, ht, htT⟩ := exists_isFloor htop
  obtain ⟨m, a', 𝒞, φ, -, hφ, hM, hd⟩ := claim_4_11 n a 𝒜 U ε t hH hU hε6 hI ht
  have hd' : traceDist (ketbra φ) (ketbra (choiState U)) ≤ √(6 * ε) := by
    rw [traceDist_symm]
    exact hd
  have key := hP t a' 𝒞 φ hφ hM hd'
  have hmul := mul_le_mul_of_nonneg_left (sqrt_logb_le hε hε36)
    (show (0 : ℝ) ≤ c * 2 ^ n by positivity)
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- **Theorem 4.3** (GKW24 p. 22), the target, for every `ε` below a constant and without its `log(1/ε)`
term, under the flagged lower bound on the covering numbers of the unitary group (Zhao et al.,
arXiv:2310.19882v2, Lemma 9; flag: proof not found yet). -/
theorem theorem_4_3 (hcov : FLAGGED.UnitaryCoveringLowerBound) : Theorem_4_3 :=
  theorem_4_3_of_proposition_4_13 (proposition_4_13 hcov)

/-- **The statement of item `GKWLOWER2`**: under the flagged lower bound on the covering numbers of the
unitary group, its only unproved input, Proposition 4.13 and Theorem 4.3 hold for every `ε` below a
constant, without their `log(1/ε)` terms. -/
theorem statement : Statement :=
  fun hcov => ⟨proposition_4_13 hcov, theorem_4_3 hcov⟩

end

end QAlgLib.GKWLOWER2
