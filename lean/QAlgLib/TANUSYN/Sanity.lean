import QAlgLib.TANUSYN.Statement
import QAlgLib.CTMODEL.Ancilla

/-!
# TANUSYN: sanity checks

* **`L` is a positive number.** `one_lt_bigL`: for `n ≥ 2` and `0 < ε < 2` it is above `1`, so every root
  and power in the two claims is taken of a positive number.
* **Hypotheses.** `mainBound_hyps`, `tradeOff_hyps`: the hypotheses hold together. For the second part
  every `k ≥ 1` occurs, for example with `n = 4k + 2` and `ε = 1/2`. `tradeOff_lt`: an allowed `k` is
  below `n/3`, so `k ≤ n − 1` as the proof needs.
* **The conclusion is Definition 1.2's.** `epsApprox_iff_tanApprox`: `EpsApprox U ε ℓ m` says that some
  unitary `V` on `n + m₁` qubits implements `U` to error `ε` and has an exact Clifford+T implementation with
  `ℓ` T gates and `m₂` ancillas, `m₁ + m₂ = m`.
* **Errors `ε ≥ 2`.** `epsApprox_empty`: for `ε ≥ 2` the empty circuit, with no T gate and no ancilla,
  `ε`-approximates every unitary. `not_epsApprox_empty`: for `ε < 2` the empty circuit does not
  `ε`-approximate `U = −I`, whatever the number of idle ancillas. (It rules out only the empty circuit.)
* **The block's range.** `statement_block`: block `tanusyn` states both parts for `0 < ε < 1`.
-/

namespace QAlgLib.TANUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

/-! ## `L` -/

/-- `L = n + log₂(1/ε)` is above `n − 1` for `ε < 2`. -/
lemma sub_one_lt_bigL (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) : (n : ℝ) - 1 < bigL n ε := by
  have h : Real.logb 2 ε < 1 := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_lt_logb (by norm_num) hε hε2
  rw [bigL, one_div, Real.logb_inv]
  linarith

/-- **`L > 1`** for `n ≥ 2` and `0 < ε < 2`. -/
theorem one_lt_bigL {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) : 1 < bigL n ε := by
  have h := sub_one_lt_bigL n hε hε2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ## The hypotheses -/

/-- **The hypotheses of `MainBound` hold together** for every `n ≥ 2` and `0 < ε < 2`. -/
theorem mainBound_hyps (n : ℕ) (_hn : 2 ≤ n) (ε : ℝ) (_hε : 0 < ε) (_hε2 : ε < 2) :
    ∃ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ :=
  ⟨1, one_mem _⟩

/-- **Every `k ≥ 1` occurs in `TradeOff`**: `n = 4k + 2` and `ε = 1/2` meet its hypotheses. There
`L = 4k + 3`, and `log₂(4k + 3) ≤ k + 2`. -/
theorem tradeOff_hyps (k : ℕ) (_hk : 1 ≤ k) :
    2 ≤ 4 * k + 2 ∧
      (k : ℝ) ≤ (((4 * k + 2 : ℕ) : ℝ) - Real.logb 2 (bigL (4 * k + 2) (1 / 2))) / 3 := by
  refine ⟨by omega, ?_⟩
  have hL : bigL (4 * k + 2) (1 / 2) = 4 * k + 3 := by
    rw [bigL, one_div_one_div, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  have h1 : (4 * k + 3 : ℝ) ≤ 2 ^ (k + 2) := by
    have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h' : (k + 1 : ℝ) ≤ 2 ^ k := by exact_mod_cast h
    rw [pow_add]
    linarith
  have h2 : Real.logb 2 (4 * k + 3) ≤ k + 2 := by
    refine (Real.logb_le_logb_of_le (by norm_num) (by positivity) h1).trans ?_
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast
    exact le_rfl
  rw [hL]
  push_cast
  linarith

/-- **An allowed `k` is below `n/3`**, hence at most `n − 1`. -/
theorem tradeOff_lt {n k : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2)
    (hk : (k : ℝ) ≤ ((n : ℝ) - Real.logb 2 (bigL n ε)) / 3) : 3 * k < n := by
  have h := Real.logb_pos (b := 2) (by norm_num) (one_lt_bigL hn hε hε2)
  have h3 : ((3 * k : ℕ) : ℝ) < n := by
    push_cast
    linarith
  exact_mod_cast h3

/-! ## The conclusion -/

/-- **The conclusion is Definition 1.2's**, with all ancillas counted (item `CTMODEL`, claim
`AncillaCount`). -/
theorem epsApprox_iff_tanApprox {n : ℕ} (U : Op n) (ε : ℝ) (ℓ m : ℕ) :
    EpsApprox U ε ℓ m ↔ ∃ m₁ m₂ : ℕ, m₁ + m₂ = m ∧
      ∃ V : Op (n + m₁), V ∈ unitaryGroup (Qubits (n + m₁)) ℂ ∧ ImplementsWithin V U ε ∧
        HasExactImpl V ℓ m₂ :=
  ancillaCount_claim n U ε ℓ m

/-! ## Errors `ε ≥ 2` -/

/-- **For `ε ≥ 2` the empty circuit `ε`-approximates every unitary**, with no T gate and no ancilla. -/
theorem epsApprox_empty {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) {ε : ℝ}
    (hε : 2 ≤ ε) : EpsApprox U ε 0 0 := by
  refine ⟨[], rfl, ?_⟩
  rw [implementsWithin_iff_norm, progOp_nil, Matrix.one_mul]
  have hJ := norm_J_le n 0
  have h1 : ‖J n 0 * U‖ ≤ 1 := by
    have h := mul_le_mul hJ (norm_le_one_of_unitary hU) (norm_nonneg _) zero_le_one
    rw [one_mul] at h
    exact (l2_opNorm_mul _ _).trans h
  have h2 := norm_sub_le (J n 0) (J n 0 * U)
  linarith

/-- **For `ε < 2` the empty circuit does not `ε`-approximate `U = −I`**, whatever the number `m` of idle
ancillas. -/
theorem not_epsApprox_empty (n m : ℕ) {ε : ℝ} (hε : ε < 2) :
    ¬ ImplementsWithin (progOp ([] : Program (n + m))) (-1 : Op n) ε := by
  have hJ : ‖J n m‖ = 1 := by
    have h := l2_opNorm_conjTranspose_mul_self (J n m)
    rw [J_conj_mul_J, CStarRing.norm_one] at h
    nlinarith [norm_nonneg (J n m)]
  have e : (1 : Op (n + m)) * J n m - J n m * (-1 : Op n) = (2 : ℂ) • J n m := by
    rw [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add, two_smul]
  rw [implementsWithin_iff_norm, progOp_nil, not_le, e, norm_smul, hJ, mul_one]
  simpa using hε

/-! ## The block's range -/

/-- **Block `tanusyn`** states the two parts for `0 < ε < 1`; they are special cases. -/
theorem statement_block (H : Statement) :
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ U ∈ unitaryGroup (Qubits n) ℂ,
      ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
        (ℓ : ℝ) ≤
          C * ((2 : ℝ) ^ (4 * (n : ℝ) / 3) * bigL n ε ^ ((2 : ℝ) / 3) + 2 ^ n * bigL n ε) ∧
        (m : ℝ) ≤ C * ((2 : ℝ) ^ (2 * (n : ℝ) / 3) * bigL n ε ^ ((1 : ℝ) / 3) + bigL n ε)) ∧
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ ((n : ℝ) - Real.logb 2 (bigL n ε)) / 3 → ∀ U ∈ unitaryGroup (Qubits n) ℂ,
        ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
          (ℓ : ℝ) ≤ C * ((2 : ℝ) ^ ((3 * (n : ℝ) - k) / 2) * Real.sqrt (bigL n ε)) ∧
          (m : ℝ) ≤ C * ((2 : ℝ) ^ (((n : ℝ) + k) / 2) * Real.sqrt (bigL n ε))) := by
  obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := H
  exact ⟨⟨C, fun n hn ε hε hε1 => hC n hn ε hε (by linarith)⟩,
    ⟨D, fun n hn ε hε hε1 => hD n hn ε hε (by linarith)⟩⟩

end

end QAlgLib.TANUSYN
