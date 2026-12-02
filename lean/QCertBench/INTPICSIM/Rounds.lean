import QCertBench.INTPICSIM.Statement
import QCertBench.DYSONSIM.Final

/-!
# INTPICSIM: rounds with a measurement after each

For a unitary `Q` on `n + s` qubits with block `W = (⟨0| ⊗ 𝟙)Q(|0⟩ ⊗ 𝟙)`, `L` rounds that each keep outcome
`0` leave `|0⟩ ⊗ W^Lψ/‖W^Lψ‖` (`roundsOut_succ_tensor`), with probability `‖W^Lψ‖²` (`roundsProb_tensor`).
LW18's (12)–(13) for contractions (`norm_pow_sub_pow_le`) and `‖W^L − V‖ ≤ ε` for a unitary `V` then give
`SimulatesInRounds` (`simulatesInRounds_of_norm`).
-/

namespace QCertBench.INTPICSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n s : ℕ}

/-- `W^{L+1}χ = W^L(Wχ)`. -/
lemma act_pow_succ (W : Op s) (L : ℕ) (χ : State s) :
    act (W ^ (L + 1)) χ = act (W ^ L) (act W χ) := by
  rw [pow_succ, act_mul]
  rfl

/-- One round from `|0⟩|χ⟩` leaves `|0⟩ ⊗ Wχ/‖Wχ‖`. -/
lemma roundPost_tensor (Q : Op (n + s)) (χ : State s) :
    roundPost Q (tensor (ket 0) χ) =
      tensor (ket 0) (((‖act (block Q) χ‖ : ℂ))⁻¹ • act (block Q) χ) := by
  rw [roundPost, post, QUBSIM.measProj_block, norm_tensor, norm_ket, one_mul, tensor_smul_right]

/-- One round from `|0⟩|χ⟩` keeps outcome `0` with probability `‖Wχ‖²`. -/
lemma roundProb_tensor (Q : Op (n + s)) (χ : State s) :
    roundProb Q (tensor (ket 0) χ) = ‖act (block Q) χ‖ ^ 2 := by
  rw [roundProb, prob, QUBSIM.measProj_block, norm_tensor, norm_ket, one_mul]

/-- The renormalization: `(‖r⁻¹u‖)⁻¹ r⁻¹ = ‖u‖⁻¹` for `r > 0`. -/
lemma inv_norm_smul_inv {m : ℕ} {r : ℝ} (hr : 0 < r) (u : State m) :
    ((‖((r : ℂ))⁻¹ • u‖ : ℂ))⁻¹ * ((r : ℂ))⁻¹ = ((‖u‖ : ℂ))⁻¹ := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [mul_inv, inv_inv, mul_comm (r : ℂ) _, mul_assoc, mul_inv_cancel₀ hr', mul_one]

/-- **`L + 1` rounds** from `|0⟩|χ⟩`, for any `χ`, leave `|0⟩ ⊗ W^{L+1}χ/‖W^{L+1}χ‖`. -/
lemma roundsOut_succ_tensor (Q : Op (n + s)) (L : ℕ) (χ : State s) :
    roundsOut Q (L + 1) (tensor (ket 0) χ) =
      ((‖act (block Q ^ (L + 1)) χ‖ : ℂ))⁻¹ • tensor (ket 0) (act (block Q ^ (L + 1)) χ) := by
  induction L generalizing χ with
  | zero =>
    rw [roundsOut.eq_2, roundPost_tensor, roundsOut.eq_1, zero_add, pow_one, tensor_smul_right]
  | succ L ih =>
    rw [roundsOut.eq_2, roundPost_tensor, ih, act_pow_succ (block Q) (L + 1), map_smul,
      tensor_smul_right, smul_smul]
    congr 1
    rcases (norm_nonneg (act (block Q) χ)).lt_or_eq with hpos | hzero
    · exact inv_norm_smul_inv hpos _
    · have h0 : act (block Q) χ = 0 := norm_eq_zero.1 hzero.symm
      simp [h0]

/-- **`L` rounds** from `|0⟩|χ⟩`, `‖χ‖ = 1`, all keep outcome `0` with probability `‖W^Lχ‖²`. -/
lemma roundsProb_tensor (Q : Op (n + s)) (L : ℕ) (χ : State s) (hχ : ‖χ‖ = 1) :
    roundsProb Q L (tensor (ket 0) χ) = ‖act (block Q ^ L) χ‖ ^ 2 := by
  induction L generalizing χ with
  | zero =>
    rw [roundsProb.eq_1, pow_zero, act_one, ContinuousLinearMap.one_apply, hχ, one_pow]
  | succ L ih =>
    rw [roundsProb.eq_2, roundProb_tensor, roundPost_tensor, act_pow_succ]
    rcases (norm_nonneg (act (block Q) χ)).lt_or_eq with hpos | hzero
    · have hu : ‖((‖act (block Q) χ‖ : ℂ))⁻¹ • act (block Q) χ‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ hpos.ne']
      have hne := hpos.ne'
      rw [ih _ hu, map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      field_simp
    · have h0 : act (block Q) χ = 0 := norm_eq_zero.1 hzero.symm
      simp [h0]

/-- **LW18 (12)–(13) for contractions**: `‖X^L − Y^L‖ ≤ L‖X − Y‖` when `‖X‖, ‖Y‖ ≤ 1`. -/
lemma norm_pow_sub_pow_le {X Y : Op s} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (L : ℕ) :
    ‖X ^ L - Y ^ L‖ ≤ L * ‖X - Y‖ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have e : X ^ (L + 1) - Y ^ (L + 1) = X ^ L * (X - Y) + (X ^ L - Y ^ L) * Y := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      abel
    have hXL : ‖X ^ L‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h, pow_zero]
        exact norm_one.le
      · exact (norm_pow_le' X h).trans (pow_le_one₀ (norm_nonneg _) hX)
    calc ‖X ^ (L + 1) - Y ^ (L + 1)‖ ≤ ‖X ^ L‖ * ‖X - Y‖ + ‖X ^ L - Y ^ L‖ * ‖Y‖ := by
          rw [e]
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * ‖X - Y‖ + (L * ‖X - Y‖) * 1 := by
          gcongr
      _ = ((L + 1 : ℕ) : ℝ) * ‖X - Y‖ := by
          push_cast
          ring

/-- **`SimulatesInRounds` from the norm bound**: for a unitary `Q` and a unitary `V`,
`‖W^L − V‖ ≤ ε` gives the output state and the success probability `≥ 1 − 2ε`. -/
lemma simulatesInRounds_of_norm {Q : Op (n + s)} {V : Op s} {L : ℕ} {ε : ℝ}
    (hQ : Q ∈ unitaryGroup (Qubits (n + s)) ℂ) (hV : V ∈ unitaryGroup (Qubits s) ℂ)
    (h : ‖block Q ^ L - V‖ ≤ ε) : SimulatesInRounds Q L V ε := by
  refine ⟨hQ, h, fun ψ hψ => ⟨?_, ?_⟩⟩
  · cases L with
    | zero =>
      rw [roundsOut.eq_1, pow_zero, act_one, ContinuousLinearMap.one_apply, hψ]
      simp
    | succ L => exact roundsOut_succ_tensor Q L ψ
  · rw [roundsProb_tensor Q L ψ hψ]
    set X := block Q ^ L
    have h1 : ‖act V ψ‖ = 1 := by rw [AA.norm_act_unitary hV, hψ]
    have h2 : ‖act (X - V) ψ‖ ≤ ε := by
      refine (ROAA.norm_act_le _ _).trans ?_
      rw [hψ, mul_one]
      exact h
    have h3 : ‖act V ψ‖ ≤ ‖act X ψ‖ + ‖act (X - V) ψ‖ := by
      have e : act V ψ = act X ψ - act (X - V) ψ := by
        rw [AA.act_sub, _root_.sub_apply]
        abel
      rw [e]
      exact norm_sub_le _ _
    have h4 := norm_nonneg (act X ψ)
    have hb : 1 - ε ≤ ‖act X ψ‖ := by linarith
    by_cases hc : 0 ≤ 1 - ε
    · have := pow_le_pow_left₀ hc hb 2
      nlinarith [sq_nonneg ε]
    · have := sq_nonneg ‖act X ψ‖
      linarith

end

end QCertBench.INTPICSIM
