import QAlgLib.GKWLOWER.Statement
import QAlgLib.CTADAPTIVE.Sanity
import QAlgLib.CTADAPTIVE.Main
import QAlgLib.DIAMOND.TraceNorm

/-!
# GKWLOWER: sanity checks

1. **The ranges are not empty**: for every `ε₁ > 0` and every `n`, `ε = ε₁/4^n` lies in the range
   of `Theorem_4_3_restricted` and `ε = ε₁/2^n` in that of `Proposition_4_13_restricted`.
2. **The hypotheses of Theorem 4.3 hold together**, for every `n`, `a` and `ε ≥ 0`: the circuit with
   no gate and no measurement ends with probability one and implements the identity exactly
   (item `CTADAPTIVE`'s sanity checks).
3. **The conclusion of Theorem 4.3 is not trivial**: that circuit has `𝒯 = 0`, below
   `c · 2^n · √(log₂(1/ε))` for every `c > 0`, `n ≥ 1` and `0 < ε < 1`. So the unitary that the
   theorem asserts is not the identity.
4. **The hypotheses of Proposition 4.13 hold together**, for every `n` and `ε ≥ 0`: Claim 4.11 on
   that circuit gives a Clifford circuit with Pauli postselection and no magic state (`t = 0`) that
   prepares `|ι_I⟩` exactly. For `U = I` the conclusion `c · 2^n · √(log₂(1/ε)) ≤ t` fails.
5. **`CliffordCount` at `K = 0`**: one unitary, `I`, covers the Clifford group on no qubits up to a
   scalar, within the bound `2^{c · 0} = 1`. For `K ≥ 1` the count is not proved here (see the
   statement).
-/

namespace QAlgLib.GKWLOWER

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open QAlgLib.PAULI (UOp cliffordGroup)
open scoped ENNReal

noncomputable section

/-! ## 1. The ranges -/

/-- `ε = ε₁/4^n` is in the range of Theorem 4.3. -/
theorem range_4_3 {ε₁ : ℝ} (h : 0 < ε₁) (n : ℕ) :
    0 < ε₁ / 4 ^ n ∧ (4 : ℝ) ^ n * (ε₁ / 4 ^ n) ≤ ε₁ :=
  ⟨by positivity, (mul_div_cancel₀ ε₁ (by positivity)).le⟩

/-- `ε = ε₁/2^n` is in the range of Proposition 4.13. -/
theorem range_4_13 {ε₁ : ℝ} (h : 0 < ε₁) (n : ℕ) :
    0 < ε₁ / 2 ^ n ∧ (2 : ℝ) ^ n * (ε₁ / 2 ^ n) ≤ ε₁ :=
  ⟨by positivity, (mul_div_cancel₀ ε₁ (by positivity)).le⟩

/-! ## 2 and 3. Theorem 4.3 -/

/-- The empty program has no `T` gate. -/
lemma tCount_nil (N : ℕ) : tCount ([] : Program N) = 0 := rfl

/-- The bound of the conclusion is positive for `c > 0`, `n ≥ 1` and `0 < ε < 1`. -/
lemma bound_pos (n : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1) :
    0 < c * 2 ^ n * √(Real.logb 2 (1 / ε)) := by
  have hl : 0 < Real.logb 2 (1 / ε) :=
    Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hε, one_mul]; exact hε1)
  positivity

/-- **The hypotheses of Theorem 4.3 hold together**: for every `n`, `a` and `ε ≥ 0`, the circuit
with no gate and no measurement ends with probability one and implements the identity, a unitary, up
to error `ε` in diamond distance. -/
theorem theorem_4_3_hyps (n a : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ ∧ (ofProgram ([] : Program (n + a))).Halts ∧
      (ofProgram ([] : Program (n + a))).Implements 1 ε :=
  ⟨one_mem _, (hypotheses_4_11 [] (exactImpl_nil n a) hε).1,
    (hypotheses_4_11 [] (exactImpl_nil n a) hε).2.1⟩

/-- **The conclusion of Theorem 4.3 is not trivial**: the circuit of `theorem_4_3_hyps` has
`𝒯 = 0 < c · 2^n · √(log₂(1/ε))`. -/
theorem theorem_4_3_conclusion_fails_at_one (n a : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hε1 : ε < 1) :
    ¬ ENNReal.ofReal (c * 2 ^ n * √(Real.logb 2 (1 / ε))) ≤
      (ofProgram ([] : Program (n + a))).Tworst := by
  rw [(tcounts_ofProgram ([] : Program (n + a))).2.1, tCount_nil, Nat.cast_zero, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero, not_le]
  exact bound_pos n hc hε hε1

/-! ## 4. Proposition 4.13 -/

/-- The trace distance is symmetric. -/
lemma traceDist_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    traceDist ρ σ = traceDist σ ρ := by
  rw [traceDist, traceDist, DIAMOND.traceNorm_sub_comm]

/-- **The hypotheses of Proposition 4.13 hold together**, with `t = 0` and `U = I`, for every `n`
and every `ε ≥ 0`. -/
theorem proposition_4_13_hyps (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (a : ℕ) (𝒞 : PostCircuit (n + n + 0 + a)) (φ : State (n + n)),
      ‖φ‖ = 1 ∧ 𝒞.Maps (ket 0) φ ∧ traceDist (ketbra φ) (ketbra (choiState (1 : Op n))) ≤ ε := by
  obtain ⟨hH, hI, hF⟩ := hypotheses_4_11 ([] : Program (n + 0)) (exactImpl_nil n 0) le_rfl
  rw [tCount_nil, mul_zero] at hF
  obtain ⟨_, a', 𝒞, φ, -, hφ, hm, hd⟩ :=
    claim_4_11 n 0 _ 1 0 0 hH (one_mem _) (by norm_num) hI (by exact_mod_cast hF)
  refine ⟨a', 𝒞, φ, hφ, hm, ?_⟩
  rw [traceDist_comm]
  rw [mul_zero, Real.sqrt_zero] at hd
  exact hd.trans hε

/-- **The conclusion of Proposition 4.13 is not trivial**: it fails for `t = 0`. -/
theorem proposition_4_13_conclusion_fails_at_zero (n : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hε1 : ε < 1) : ¬ c * 2 ^ n * √(Real.logb 2 (1 / ε)) ≤ ((0 : ℕ) : ℝ) := by
  rw [Nat.cast_zero, not_le]
  exact bound_pos n hc hε hε1

/-! ## 5. `CliffordCount` at `K = 0` -/

/-- On no qubits, the identity covers every Clifford unitary up to a scalar, and `1 ≤ 2^{c · 0}`. -/
theorem cliffordCount_zero (c : ℝ) :
    ∃ S : Finset (UOp 0), (S.card : ℝ) ≤ (2 : ℝ) ^ (c * ((0 : ℕ) : ℝ) ^ 2) ∧
      ∀ C ∈ cliffordGroup 0, ∃ D ∈ S, ∃ z : ℂ, (C : Op 0) = z • (D : Op 0) := by
  refine ⟨{1}, by simp, fun C _ => ⟨1, Finset.mem_singleton_self 1, (C : Op 0) default default, ?_⟩⟩
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simp

end

end QAlgLib.GKWLOWER
