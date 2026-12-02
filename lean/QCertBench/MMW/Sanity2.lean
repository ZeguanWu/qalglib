import QCertBench.MMW.Statement2

/-!
# MMW: sanity checks for statement 2

Not part of the proof. They check that the hypotheses of each claim of `Statement2` can hold
together, and why `AGGWTheorem5` needs `n ≥ 2` and `BSTheorem8` needs `T ≥ 1`:

* **Golden–Thompson in the commuting case** (labelled: this is *not* `GoldenThompson`, which is
  flagged and never proved here): for commuting `A`, `B`, `e^{A+B} = e^A e^B`, so the traces are
  equal. It covers the `1 × 1` case.
* **The regret claims' hypotheses**: zero losses on `ℂ²`, `ε = 1/4`, `η = 1/2`, a unit vector and the
  density matrix `I/2`.
* **BS16 Theorem 8's hypotheses**: `max Tr(0·X)` subject to `Tr X ≤ 1` on `ℂ²`, `α = δ = 1/2`
  (`ε = 1/8`), `ω = 1`, `T = 256` and the answer `0` in every round.
* **AGGW17 Theorem 5's hypotheses**: the same SDP, `α = 0`, `ε = 1`, `w = 1`, the Oracle that always
  answers `0`.
* **One row**: for the SDP `max Tr(X)` subject to `Tr X ≤ 1` on `ℂ¹` the printed `T` of AGGW17 is
  `⌈9w²R² ln 1/ε²⌉ = 0` (and BS16's `16R⁴ ln 1/(α²δ²)` is `0`), and then `ȳ = (1/2)e₁` is not dual
  feasible; every other hypothesis of `AGGWTheorem5` holds (`ITEM.md` R14, R15).
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

/-! ## Golden–Thompson in the commuting case (not the flagged statement) -/

/-- **Golden–Thompson for commuting matrices** (with equality). This is *not* the flagged
`QCertBench.FLAGGED.GoldenThompson`, which is never proved here. -/
theorem goldenThompson_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (h : Commute A B) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  rw [Matrix.exp_add_of_commute A B h]

/-- The `1 × 1` case of Golden–Thompson (a commuting case). -/
theorem goldenThompson_one (A B : Matrix (Fin 1) (Fin 1) ℂ) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  refine goldenThompson_of_commute A B ?_
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-! ## The regret claims -/

theorem inInterval_zero_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    InInterval (0 : Matrix ι ι ℂ) 0 1 := by
  refine ⟨by simpa using PosSemidef.zero, by simpa using PosSemidef.one⟩

theorem inInterval_zero_neg_one_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    InInterval (0 : Matrix ι ι ℂ) (-1) 1 := by
  refine ⟨by simpa using PosSemidef.one, by simpa using PosSemidef.one⟩

/-- **The hypotheses of `KaleTheorem10`, `KaleCorollary3`, `BSLemma7` and `AGGWTheorem2` hold
together**: zero losses on `ℂ²`, `ε = 1/4`, `η = 1/2`, the unit vector `e₀`, the density `I/2`. -/
theorem regret_hypotheses :
    (∀ t : ℕ, InInterval ((fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) t) 0 1) ∧
      (∀ t : ℕ, InInterval ((fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) t) (-1) 1) ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      star (Pi.single 0 1 : Fin 2 → ℂ) ⬝ᵥ (Pi.single 0 1 : Fin 2 → ℂ) = 1 ∧
      IsDensity ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨fun _ => inInterval_zero_zero_one, fun _ => inInterval_zero_neg_one_one, by norm_num,
    by norm_num, by norm_num, by norm_num, by simp, ?_, ?_⟩
  · exact PosSemidef.one.smul (by rw [Complex.nonneg_iff]; norm_num)
  · rw [trace_smul, trace_one]
    norm_num

/-! ## The primal-dual runs -/

/-- `max Tr(0·X)` subject to `Tr X ≤ 1` on `ℂ²`. -/
def sdpRun : SDP (Fin 2) (Fin 1) :=
  ⟨0, fun _ => 1, fun _ => 1⟩

theorem sdpRun_hermitian : sdpRun.IsHermitianData :=
  ⟨isHermitian_zero, fun _ => isHermitian_one⟩

theorem sdpRun_slack (z : Fin 1 → ℝ) : sdpRun.slack z = ((z 0 : ℝ) : ℂ) • 1 := by
  simp [SDP.slack, sdpRun]

theorem zero_mem_polytope (α ε : ℝ) (hα : 0 ≤ α) (hε : 0 ≤ ε) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun _ => (0 : ℝ)) ∈ sdpRun.polytope α ε X := by
  refine ⟨⟨fun _ => le_rfl, by simpa [SDP.dualValue] using hα⟩, ?_⟩
  simp [SDP.gap, sdpRun, ip, hε]

theorem normLE_smul_one (c w : ℝ) (h1 : c ≤ w) (h2 : -w ≤ c) :
    NormLE (((c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) w := by
  refine ⟨?_, ?_⟩
  · have : ((w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) - ((c : ℝ) : ℂ) • 1 =
        (((w - c : ℝ)) : ℂ) • 1 := by
      rw [← sub_smul]
      push_cast
      rfl
    rw [this]
    exact PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
  · have : ((c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (w : ℂ) • 1 =
        (((c + w : ℝ)) : ℂ) • 1 := by
      rw [← add_smul]
      push_cast
      rfl
    rw [this]
    exact PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))

/-- **The hypotheses of `BSTheorem8` hold together**: `sdpRun` (`A₀ = I`, `b₀ = R = 1`), `α = δ = 1/2`
(`ε = 1/8`), `ω = 1`, `T = 256` and the answer `0` in every round. -/
theorem bsTheorem8_hypotheses :
    sdpRun.IsHermitianData ∧ sdpRun.A 0 = 1 ∧ sdpRun.b 0 = 1 ∧ (0 : ℝ) < 1 ∧
      (∀ j, NormLE (sdpRun.A j) 1) ∧ NormLE sdpRun.C 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) * (1 / 2) / (2 * 1 ^ 2) < 1 / 2 ∧
      (0 : ℝ) < 1 ∧ (∀ z ∈ sdpRun.dualBox (1 / 2), NormLE (sdpRun.slack z) 1) ∧
      (1 : ℝ) ≤ 4 / 3 * 1 * (1 + 1 / 2 * (1 / 2) / (2 * 1 ^ 2)) ∧ 1 ≤ 256 ∧
      16 * (1 : ℝ) ^ 4 * Real.log (Fintype.card (Fin 2)) / ((1 / 2) ^ 2 * (1 / 2) ^ 2) ≤
        ((256 : ℕ) : ℝ) ∧
      ∀ t < 256, (fun _ => fun _ => (0 : ℝ)) t ∈
        sdpRun.polytope (1 / 2) 0
          (bsState sdpRun (1 / 2 * (1 / 2) / (2 * 1 ^ 2)) 1 (fun _ => fun _ => 0) t) := by
  refine ⟨sdpRun_hermitian, rfl, rfl, one_pos, fun _ => ?_, ?_, by norm_num, by norm_num, by norm_num,
    one_pos, ?_, by norm_num, by norm_num, ?_, fun t _ => zero_mem_polytope _ _ (by norm_num) le_rfl _⟩
  · have := normLE_smul_one 1 1 le_rfl (by norm_num)
    simpa [sdpRun] using this
  · have := normLE_smul_one 0 1 (by norm_num) (by norm_num)
    simpa [sdpRun] using this
  · rintro z ⟨hz, hv⟩
    rw [sdpRun_slack]
    have h0 : z 0 ≤ 1 / 2 := by simpa [SDP.dualValue, sdpRun] using hv
    exact normLE_smul_one _ _ (by linarith) (by linarith [hz 0])
  · have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    norm_num
    linarith

/-- The Oracle that always answers `0`. -/
def zeroOracle : Matrix (Fin 2) (Fin 2) ℂ → Option (Fin 1 → ℝ) :=
  fun _ => some (fun _ => 0)

/-- **The hypotheses of `AGGWTheorem5` hold together**: `sdpRun`, `α = 0`, `ε = 1`, `w = 1`, the
Oracle `zeroOracle`, `n = 2`, and the answer `0` in every round. -/
theorem aggwTheorem5_hypotheses :
    sdpRun.IsHermitianData ∧ sdpRun.A 0 = 1 ∧ sdpRun.b 0 = 1 ∧ (0 : ℝ) < 1 ∧
      (∀ j, NormLE (sdpRun.A j) 1) ∧ NormLE sdpRun.C 1 ∧ (-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧
      (0 : ℝ) < 1 ∧ sdpRun.IsOracleOn 0 (1 / 3) zeroOracle ∧ sdpRun.HasWidth zeroOracle 1 ∧
      (0 : ℝ) < 1 ∧ 2 ≤ Fintype.card (Fin 2) ∧
      ∀ (η : ℝ) (t : ℕ), zeroOracle ((1 : ℝ) • aggwState sdpRun η 1 (fun _ => fun _ => 0) t) =
        some ((fun _ => fun _ => (0 : ℝ)) t) := by
  refine ⟨sdpRun_hermitian, rfl, rfl, one_pos, fun _ => ?_, ?_, by norm_num, zero_le_one, one_pos,
    fun X _ => ⟨fun y hy => ?_, fun h => ?_⟩, fun X _ y hy => ?_, one_pos, by simp,
    fun _ _ => rfl⟩
  · have := normLE_smul_one 1 1 le_rfl (by norm_num)
    simpa [sdpRun] using this
  · have := normLE_smul_one 0 1 (by norm_num) (by norm_num)
    simpa [sdpRun] using this
  · simp only [zeroOracle, Option.some.injEq] at hy
    rw [← hy]
    exact zero_mem_polytope _ _ le_rfl (by norm_num) _
  · simp [zeroOracle] at h
  · simp only [zeroOracle, Option.some.injEq] at hy
    rw [← hy, sdpRun_slack]
    exact normLE_smul_one _ _ (by norm_num) (by norm_num)

/-! ## One row: why `n ≥ 2` and `T ≥ 1` -/

/-- `max Tr(X)` subject to `Tr X ≤ 1` on `ℂ¹`. -/
def sdpRow : SDP (Fin 1) (Fin 1) :=
  ⟨1, fun _ => 1, fun _ => 1⟩

/-- With one row the printed number of rounds of AGGW17 Meta-Algorithm 1 is `0`. -/
theorem aggwRounds_one (w R ε : ℝ) : aggwRounds (Fintype.card (Fin 1)) w R ε = 0 := by
  simp [aggwRounds]

/-- With no rounds, `ȳ = (1/2)e₀` is not dual feasible for `sdpRow`: its slack is `(1/2 − 1)I`. -/
theorem sdpRow_not_dualFeasible (y : ℕ → Fin 1 → ℝ) :
    ¬ sdpRow.DualFeasible (avgDual 0 (1 / 2) y 0) := by
  rintro ⟨-, h⟩
  have hd := h.diag_nonneg (i := 0)
  have : sdpRow.slack (avgDual 0 (1 / 2) y 0) 0 0 = ((-(1 / 2) : ℝ) : ℂ) := by
    simp [SDP.slack, sdpRow, avgDual]
    norm_num
  rw [this] at hd
  have := Complex.zero_le_real.1 hd
  norm_num at this

/-- The Oracle for `sdpRow` that always answers `1`. -/
def oneOracle : Matrix (Fin 1) (Fin 1) ℂ → Option (Fin 1 → ℝ) :=
  fun _ => some (fun _ => 1)

/-- **One row, every other hypothesis of `AGGWTheorem5`**: `sdpRow`, `α = 1`, `ε = 1/2`, `w = 1`,
`oneOracle`. The printed `T` is `0`, so the run has no round, and `ȳ = (ε/R)e₀ = (1/2)e₀` is not dual
feasible: the printed Theorem 5 fails for `n = 1` (`ITEM.md` R15). BS16's printed
`T = 16R⁴ ln(n)/(α²δ²)` is `0` too, with the same `ȳ` for `α = 1`, `δ = 1/2` (R14). -/
theorem aggwTheorem5_one_row :
    sdpRow.IsHermitianData ∧ sdpRow.A 0 = 1 ∧ sdpRow.b 0 = 1 ∧ (0 : ℝ) < 1 ∧
      (∀ j, NormLE (sdpRow.A j) 1) ∧ NormLE sdpRow.C 1 ∧ (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
      (0 : ℝ) < 1 / 2 ∧ sdpRow.IsOracleOn 1 (1 / 2 / 3) oneOracle ∧ sdpRow.HasWidth oneOracle 1 ∧
      (0 : ℝ) < 1 ∧ aggwRounds (Fintype.card (Fin 1)) 1 1 (1 / 2) = 0 ∧
      ∀ y : ℕ → Fin 1 → ℝ, ¬ sdpRow.DualFeasible (avgDual 0 (1 / 2 / 1) y 0) := by
  have hI : NormLE (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
    refine ⟨by simpa using PosSemidef.zero, ?_⟩
    have : (1 : Matrix (Fin 1) (Fin 1) ℂ) + ((1 : ℝ) : ℂ) • 1 = ((2 : ℝ) : ℂ) • 1 := by
      rw [show ((2 : ℝ) : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      simp
    rw [this]
    exact PosSemidef.one.smul (Complex.zero_le_real.2 (by norm_num))
  refine ⟨⟨isHermitian_one, fun _ => isHermitian_one⟩, rfl, rfl, one_pos, fun _ => hI, hI,
    by norm_num, le_rfl, by norm_num, fun X _ => ⟨fun y hy => ?_, fun h => ?_⟩,
    fun X _ y hy => ?_, one_pos, aggwRounds_one _ _ _, fun y => ?_⟩
  · simp only [oneOracle, Option.some.injEq] at hy
    rw [← hy]
    refine ⟨⟨fun _ => zero_le_one, by simp [SDP.dualValue, sdpRow]⟩, ?_⟩
    simp [SDP.gap, sdpRow]
    norm_num
  · simp [oneOracle] at h
  · simp only [oneOracle, Option.some.injEq] at hy
    rw [← hy]
    have : sdpRow.slack (fun _ => 1) = 0 := by simp [SDP.slack, sdpRow]
    rw [this]
    exact ⟨by simpa using PosSemidef.one, by simpa using PosSemidef.one⟩
  · simpa using sdpRow_not_dualFeasible y

end

end QCertBench.MMW
