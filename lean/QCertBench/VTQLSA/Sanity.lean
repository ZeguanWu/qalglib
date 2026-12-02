import QCertBench.VTQLSA.Bounds

/-!
# VTQLSA: sanity checks (not part of the proof)

* `hyps_hold`: the hypotheses of the four claims hold together (`κ = 2`, `α = 1`, `ε = λ = 1/2`).
* `numStages_bounds`, `alphaMax_bounds`: the printed parameters behave as CGJ use them: `m ≥ 2`, `2^m ≤ 4κ`,
  `2^{-k} α_max ≥ 2` at every stage (footnote 19) and `α_max ≤ 8κ` (`α_max = O(κ)`).
* `stage_params`: at every stage the simulation precision is in `(0, 1)`, `ε′ ∈ (0, 1)` and `2^k ≥ 2`, so `simAlg`
  and `invPair` are the algorithms of MATPOWER's Theorem 7 and Lemma 9, not the identity of their `else` case
  (the cost claims are not about an empty construction).
* `simAlg_spec`, `invPair_spec`: there they carry MATPOWER's guarantees (a block-encoding of `e^{iH}`, of `H^{-1}`).
* `vtaaTimes_mono`: the stage costs given to VTAAPORT are monotone, as its theorems require.
-/

namespace QCertBench.VTQLSA.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.VTQLSA

theorem hyps_hold :
    (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≤ 1 / 2 := by
  norm_num

theorem numStages_bounds {κ : ℝ} (hκ : 2 ≤ κ) :
    2 ≤ numStages κ ∧ (2 : ℝ) ^ numStages κ ≤ 4 * κ :=
  VTQLSA.numStages_bounds hκ

theorem alphaMax_bounds {κ : ℝ} (hκ : 2 ≤ κ) :
    (∀ j : Fin (numStages κ), 2 ≤ prec (j.val + 1) * alphaMax κ) ∧ alphaMax κ ≤ 8 * κ := by
  obtain ⟨-, h2⟩ := numStages_bounds hκ
  refine ⟨fun j => ?_, ?_⟩
  · have hj : j.val + 1 ≤ numStages κ := j.isLt
    have hp : (2 : ℝ) ^ (j.val + 1) ≤ 2 ^ numStages κ := pow_le_pow_right₀ (by norm_num) hj
    have hpos : (0 : ℝ) < 2 ^ (j.val + 1) := by positivity
    unfold prec alphaMax
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos, pow_succ (2 : ℝ) (numStages κ)]
    linarith
  · unfold alphaMax
    rw [pow_succ]
    linarith

theorem stage_params {κ ε : ℝ} (hκ : 2 ≤ κ) (hε : 0 < ε) (hε1 : ε < 1) (j : Fin (numStages κ)) :
    0 < epsPrime κ ε ∧ epsPrime κ ε < 1 ∧ 0 < simPrec κ ε (j.val + 1) ∧ simPrec κ ε (j.val + 1) < 1 ∧
      2 ≤ (prec (j.val + 1))⁻¹ :=
  VTQLSA.stage_params hκ hε hε1 j

/-- Where the stages use it, `simAlg` is MATPOWER's Theorem 7 algorithm: a `(1, a + 3, η)`-block-encoding of
`e^{iH}` for every Hermitian `H` and every `(α, a, δ)`-block-encoding `U` of `H` with `2δ ≤ η`. -/
theorem simAlg_spec (a s : ℕ) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (hη1 : η < 1)
    (H : Op s) (U : Op (a + s)) (δ : ℝ) (hH : H.IsHermitian) (hU : IsBlockEncoding α a δ H U)
    (hδ : 2 * δ ≤ η) :
    IsBlockEncoding 1 (a + 3) η (MATPOWER.expI 1 H) ((simAlg a s α η).eval U) := by
  unfold simAlg
  rw [dite_eq_left ⟨hα, hη, hη1⟩]
  exact (MATPOWER.statement.2.1.choose_spec.2 a s α 1 η hα hη hη1).choose_spec.2 H U δ hH hU
    (by simpa using hδ)

/-- Where the stages use it, `invPair` is MATPOWER's Lemma 9 algorithm at `c = 1`: a `(2κ, b, ε)`-block-encoding of
`H^{-1}` for every `H` with `I/κ ⪯ H ⪯ I` and every `(α, a, δ)`-block-encoding `U` of `H` with `δ` small enough. -/
theorem invPair_spec (a s : ℕ) {κ α ε : ℝ} (hκ : 2 ≤ κ) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (H : Op s) (U : Op (a + s)) (δ : ℝ), H.IsHermitian → MATPOWER.Sandwiched κ H →
      IsBlockEncoding α a δ H U →
      δ ≤ ε / (C₀ * κ ^ ((1 : ℝ) + 1) * (1 + 1) * Real.log (κ ^ ((1 : ℝ) + 1) / ε) ^ 3) →
      IsBlockEncoding (2 * κ ^ (1 : ℝ)) (invPair a s κ α ε).1 ε (MATPOWER.hpow H (-1))
        ((invPair a s κ α ε).2.eval U) := by
  refine ⟨MATPOWER.statement.2.2.2.2.2.1.choose, MATPOWER.statement.2.2.2.2.2.1.choose_spec.choose_spec.1, ?_⟩
  intro H U δ hH hS hU hδ
  unfold invPair
  rw [dite_eq_left ⟨hκ, hα, hε, hε1⟩]
  exact (MATPOWER.statement.2.2.2.2.2.1.choose_spec.choose_spec.2.2 a s 1 κ α ε one_pos hκ hα hε
    hε1).choose_spec.choose_spec.2.2 H U δ hH hS hU hδ

theorem vtaaTimes_mono (a s : ℕ) (κ α ε : ℝ) (TU Tψ : ℕ) : Monotone (vtaaTimes a s κ α ε TU Tψ) := by
  intro i j hij
  unfold vtaaTimes cumUses
  have hsub : Finset.univ.filter (fun l : Fin (numStages κ) => l.val < i.val + 1) ⊆
      Finset.univ.filter (fun l : Fin (numStages κ) => l.val < j.val + 1) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    have : i.val ≤ j.val := hij
    omega
  have := Finset.sum_le_sum_of_subset hsub (f := fun l => (stageAlg a s κ α ε l).uses)
  have := Nat.mul_le_mul_left TU this
  omega

end QCertBench.VTQLSA.Sanity
