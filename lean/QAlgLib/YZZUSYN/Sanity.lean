import QAlgLib.YZZUSYN.Basic
import QAlgLib.EXACTAMP.Response
import QAlgLib.TANUSYN.Sanity

/-!
# YZZUSYN: sanity checks

These theorems are not part of the statement.

* **Theorem V.4's hypotheses.** `two_le_of_hyps` (in `Basic.lean`): `0 < ε < 1/2` and `L ≤ 2^n` force
  `n ≥ 2`, so the claim is about `n ≥ 2` without saying so. `theoremV4_hyps`: for every `n ≥ 2` they hold,
  with `ε = 1/4` (`L = n + 2`) and every unitary `U`. `one_lt_bigL` (in `Basic.lean`): `L > n + 1`, so every
  power and root of `L` in the bounds is taken of a number above `1`.
* **The bound is (97)'s.** `form_97`: `d^{5/4} L^{5/8} log₂ d = n 2^{5n/4} L^{5/8}` for `d = 2^n`.
* **The conclusion is not trivial.** `not_epsApprox_empty`: for `ε < 1/2` the empty circuit does not
  implement `U = −I`, whatever the number of idle ancillas.
* **`L` is Tan's.** `bigL_eq_tanusyn`: the same `L` as item `TANUSYN`.
* **(67)–(69)'s hypotheses.** `eq67to69_hyps`: for every `r ≥ 0` and `k ≥ 1` there are a block-flattened
  unitary `V` and a degree `Q` of Lemma V.1 at `c = 1/ρ` (item `EXACTAMP`'s `lemmaV1`).
-/

namespace QAlgLib.YZZUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Theorem V.4 -/

/-- **The hypotheses of Theorem V.4 hold together** for every `n ≥ 2`: `ε = 1/4` gives `L = n + 2 ≤ 2^n`,
and every unitary `U` (for example `U = I`) is allowed. -/
theorem theoremV4_hyps (n : ℕ) (hn : 2 ≤ n) :
    (0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 4 < 1 / 2 ∧ bigL n (1 / 4) = n + 2 ∧ bigL n (1 / 4) ≤ 2 ^ n ∧
      (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ := by
  have hL : bigL n (1 / 4) = n + 2 := by
    rw [bigL, one_div_one_div, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  exact ⟨by norm_num, by norm_num, hL, hL ▸ add_two_le_two_pow hn, one_mem _⟩

/-- **The bound is (97)'s**: with `d = 2^n`, `d^{5/4} L^{5/8} log₂ d = n 2^{5n/4} L^{5/8}`. -/
theorem form_97 (n : ℕ) (L : ℝ) :
    ((2 : ℝ) ^ n) ^ ((5 : ℝ) / 4) * L ^ ((5 : ℝ) / 8) * Real.logb 2 (2 ^ n) =
      (n : ℝ) * (2 : ℝ) ^ (5 * (n : ℝ) / 4) * L ^ ((5 : ℝ) / 8) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), show (n : ℝ) * (5 / 4) = 5 * n / 4 by ring]
  ring

/-- **The conclusion is not trivial**: for `ε < 1/2` the empty circuit does not implement `U = −I` with error
`ε`, whatever the number `m` of idle ancillas. -/
theorem not_epsApprox_empty (n m : ℕ) {ε : ℝ} (hε2 : ε < 1 / 2) :
    ¬ ImplementsWithin (progOp ([] : Program (n + m))) (-1 : Op n) ε :=
  TANUSYN.not_epsApprox_empty n m (by linarith)

/-- **`L` is item `TANUSYN`'s `L`.** -/
theorem bigL_eq_tanusyn : bigL = TANUSYN.bigL :=
  rfl

/-! ## (67)–(69) -/

/-- **The hypotheses of (67)–(69) hold together** for every `r ≥ 0` and `k ≥ 1`: a block-flattened unitary
`V` exists (Lemma III.1 for `U = I`), and Lemma V.1 at `c = 1/ρ` gives some `Q` and `P`. -/
theorem eq67to69_hyps (r k : ℕ) (hk : 1 ≤ k) :
    (∃ V : Op (r + k), BLOCKDIL.IsBlockFlat V) ∧
      ∃ (Q : ℕ) (P : Polynomial ℂ), EXACTAMP.IsResponse (BLOCKDIL.rho r k)⁻¹ Q P := by
  obtain ⟨D₁, D₂, -, -, hV⟩ := BLOCKDIL.exists_isBlockFlat (r := r) hk (one_mem _)
  have h1 := one_le_rho r k
  exact ⟨⟨_, hV⟩, EXACTAMP.lemmaV1 _ (inv_pos.2 (by linarith)) (inv_le_one_of_one_le₀ h1)⟩

end

end QAlgLib.YZZUSYN
