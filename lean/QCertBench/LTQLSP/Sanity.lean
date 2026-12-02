import QCertBench.LTQLSP.Statement
import QCertBench.EIGFILTER.Sanity
import QCertBench.QLSP.Main
import QCertBench.QLSP.Sanity
import QCertBench.TORDERED.Main
import QCertBench.DENSITY.Basic

/-!
# LTQLSP: checks of the statement, written before the freeze

These use no result of the proof. They show that the hypotheses of every claim of `Statement.lean` can
hold together:
* `κ = 1` with the `2 × 2` matrix `A = Z = diag(1, −1)` (item `EIGFILTER`'s `zdiag`, an indefinite `A`),
  `b = |0⟩`, `U_A = A` as a `(1, 0, 0)`-block-encoding (GSLW Definition 44), `O_B` from item `QLSP`, and the
  input `|0⟩|x⟩`: `h1Spectral_hyps`, `encodings_hyps`, `filterStage_hyps`;
* `κ = 2` with the `2 × 2` positive definite `A = diag(1, 1/2)` (`pdiag`), `b = |0⟩`, its
  `(1, 1, 0)`-block-encoding `pdEnc = I ⊗ |0⟩⟨0| + R_y(2π/3) ⊗ |1⟩⟨1|` and, for every AQC time `T`, a propagator
  of the AQC(3/2) evolution (item `TORDERED`'s time-ordered exponential): `pathSpectral_hyps`, `aqc_hyps`,
  `compose_hyps`.
-/

namespace QCertBench.LTQLSP.Sanity

open Matrix Set QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC QCertBench.StatePrep
open QCertBench.LTQLSP
open QCertBench.QLSP (IsQLSPMatrix solState)
open QCertBench.ADIABATIC (realSpectrum IsPropagator)
open QCertBench.DENSITY (kron ketbra kron_apply kron_mul_kron kron_conjTranspose kron_one_one)
open QCertBench.EIGFILTER.Sanity (zdiag zdiag_isHermitian zdiag_unitary realSpectrum_zdiag)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### Tools -/

/-- `spectrum ℝ A` of a complex matrix is its real spectrum. -/
theorem spectrum_real_eq {n : ℕ} (A : Op n) : spectrum ℝ A = realSpectrum A := by
  ext μ
  rw [← spectrum.preimage_algebraMap ℂ]
  simp [realSpectrum]

/-- A property of the two one-qubit labels holds for all labels. -/
theorem forall_q1 {p : Qubits 1 → Prop} (h0 : p fun _ => 0) (h1 : p fun _ => 1) : ∀ x, p x := by
  intro x
  have hx : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hx]
  generalize x 0 = a
  fin_cases a
  · exact h0
  · exact h1

theorem q1_ne : (fun _ => (1 : Fin 2)) ≠ (fun _ : Fin 1 => (0 : Fin 2)) := fun h => by
  have := congrFun h 0
  simp at this

/-- A unit `b` has a state preparation without garbage. -/
theorem exists_prep {n : ℕ} {b : State n} (hb : ‖b‖ = 1) : ∃ OB : Op n, IsStatePrep (g := 0) b OB := by
  obtain ⟨B, hB, -⟩ := QLSP.exists_isStatePrep (g := 0) (γ := ket (0 : Qubits 0)) hb (norm_ket _)
  exact ⟨B, hB⟩

/-- The solution state is a unit vector. -/
theorem solState_unit {n : ℕ} {κ : ℝ} {A : Op n} {b : State n} (hA : IsQLSPMatrix κ A) (hb : ‖b‖ = 1) :
    ‖solState A b‖ = 1 :=
  QLSP.targetUnit n A b (QLSP.invertible n κ A hA) fun h => by rw [h, norm_zero] at hb; exact zero_ne_one hb

/-- `|0⟩|x⟩` has overlap `1` with itself. -/
theorem overlap_self {n : ℕ} {x : State n} (hx : ‖x‖ = 1) :
    ‖tensor (ket (0 : Qubits 1)) x‖ = 1 ∧
      (1 : ℝ) ≤ ‖inner ℂ (tensor (ket (0 : Qubits 1)) x) (tensor (ket 0) x)‖ := by
  have h : ‖tensor (ket (0 : Qubits 1)) x‖ = 1 := by rw [norm_tensor, norm_ket, hx, one_mul]
  refine ⟨h, ?_⟩
  rw [inner_self_eq_norm_sq_to_K, h]
  simp

/-! ### `κ = 1`, `A = Z` -/

theorem zdiag_isQLSP : IsQLSPMatrix 1 zdiag := by
  refine ⟨le_rfl, zdiag_isHermitian, ?_⟩
  rw [spectrum_real_eq, realSpectrum_zdiag]
  rintro μ (rfl | h)
  · exact Or.inr (by norm_num)
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact Or.inl (by norm_num)

/-- **`H1Spectral`'s hypotheses** at `κ = 1`, `A = Z`, `b = |0⟩`. -/
theorem h1Spectral_hyps : IsQLSPMatrix 1 zdiag ∧ ‖(ket (0 : Qubits 1))‖ = 1 :=
  ⟨zdiag_isQLSP, norm_ket _⟩

/-- **`QbEnc`'s and `H1Enc`'s hypotheses**: `m = 0`, `n = 1`, `α = 1`, `U_A = Z` as a
`(1, 0, 0)`-block-encoding of `Z`, `b = |0⟩` and a preparation `O_B`. -/
theorem encodings_hyps :
    IsBlockEncoding 1 0 0 zdiag (trivialEnc zdiag) ∧ ‖(ket (0 : Qubits 1))‖ = 1 ∧
      ∃ OB : Op 1, IsStatePrep (g := 0) (ket (0 : Qubits 1)) OB :=
  ⟨BLOCKENC.statement.2 1 zdiag zdiag_unitary, norm_ket _, exists_prep (norm_ket _)⟩

/-- **`FilterStage`'s hypotheses** hold together at `m = 0`, `n = 1`, `α = 1`, `κ = 1`, `γ = 1`, `ε = 1/2`,
`A = Z`, `b = |0⟩`, `U_A = Z`, with the input `|x̃₀⟩ = |0⟩|x⟩`. -/
theorem filterStage_hyps :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      IsQLSPMatrix 1 zdiag ∧ ‖(ket (0 : Qubits 1))‖ = 1 ∧
      IsBlockEncoding 1 0 0 zdiag (trivialEnc zdiag) ∧
      (∃ OB : Op 1, IsStatePrep (g := 0) (ket (0 : Qubits 1)) OB) ∧
      ‖tensor (ket (0 : Qubits 1)) (solState zdiag (ket 0))‖ = 1 ∧
      (1 : ℝ) ≤ ‖inner ℂ (tensor (ket (0 : Qubits 1)) (solState zdiag (ket 0)))
        (tensor (ket 0) (solState zdiag (ket 0)))‖ := by
  have hx := overlap_self (solState_unit zdiag_isQLSP (norm_ket (0 : Qubits 1)))
  exact ⟨one_pos, le_rfl, by norm_num, by norm_num, zdiag_isQLSP, norm_ket _,
    encodings_hyps.1, exists_prep (norm_ket _), hx.1, hx.2⟩

/-! ### `κ = 2`, `A = diag(1, 1/2)` -/

/-- The diagonal of `A = diag(1, 1/2)`. -/
def pd (x : Qubits 1) : ℝ :=
  if x 0 = 0 then 1 else 1 / 2

/-- `A = diag(1, 1/2)` on one qubit. -/
def pdiag : Op 1 :=
  Matrix.diagonal fun x => (pd x : ℂ)

theorem pdiag_isHermitian : pdiag.IsHermitian := by
  rw [pdiag, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp

theorem pd_mem (x : Qubits 1) : pd x = 1 ∨ pd x = 1 / 2 := by
  unfold pd
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pdiag_isPD : IsPDQLSPMatrix 2 pdiag := by
  have hs : spectrum ℝ pdiag ⊆ Icc (2 : ℝ)⁻¹ 1 := by
    rw [spectrum_real_eq, pdiag, ADIABATIC.realSpectrum_diagonal]
    rintro μ ⟨x, rfl⟩
    rcases pd_mem x with h | h <;> rw [h] <;> constructor <;> norm_num
  exact ⟨⟨by norm_num, pdiag_isHermitian, hs.trans fun μ hμ => Or.inr hμ⟩, hs⟩

/-- `|0⟩⟨0|` on one qubit. -/
def P0 : Op 1 :=
  Matrix.single (fun _ => 0) (fun _ => 0) 1

/-- `|1⟩⟨1|` on one qubit. -/
def P1 : Op 1 :=
  Matrix.single (fun _ => 1) (fun _ => 1) 1

/-- `R_y(2π/3)`, whose top-left entry is `cos(π/3) = 1/2`. -/
def R : Op 1 :=
  op1 (ryMat (2 * Real.pi / 3))

/-- The `(1, 1, 0)`-block-encoding `I ⊗ |0⟩⟨0| + R_y(2π/3) ⊗ |1⟩⟨1|` of `diag(1, 1/2)`, the ancilla first. -/
def pdEnc : Op (1 + 1) :=
  kron 1 P0 + kron R P1

theorem kron_zero_right {m n : ℕ} (A : Op m) : kron A (0 : Op n) = 0 := by
  simp [kron]

theorem kron_add_right {m n : ℕ} (A : Op m) (B C : Op n) : kron A (B + C) = kron A B + kron A C := by
  ext i j
  simp [kron, Matrix.kroneckerMap_apply, mul_add]

theorem P0_mul_P0 : P0 * P0 = P0 := by
  simp [P0, Matrix.single_mul_single_same]

theorem P1_mul_P1 : P1 * P1 = P1 := by
  simp [P1, Matrix.single_mul_single_same]

theorem P0_mul_P1 : P0 * P1 = 0 := by
  simp [P0, P1, q1_ne.symm]

theorem P1_mul_P0 : P1 * P0 = 0 := by
  simp [P0, P1, q1_ne]

theorem P0_add_P1 : P0 + P1 = 1 := by
  ext x y
  revert x y
  refine forall_q1 (forall_q1 ?_ ?_) (forall_q1 ?_ ?_) <;>
    simp [P0, P1, q1_ne, q1_ne.symm]

theorem P0_herm : P0ᴴ = P0 := by
  simp [P0]

theorem P1_herm : P1ᴴ = P1 := by
  simp [P1]

theorem R_unitary : Rᴴ * R = 1 := by
  rw [R, ← op1_conjTranspose, ← op1_mul, ryMat_conjTranspose]
  have h := ryMat_mul_neg (-(2 * Real.pi / 3))
  rw [neg_neg] at h
  rw [h, op1_one]

theorem pdEnc_unitary : pdEnc ∈ unitaryGroup (Qubits (1 + 1)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, pdEnc, conjTranspose_add, kron_conjTranspose,
    kron_conjTranspose, conjTranspose_one, P0_herm, P1_herm, add_mul, mul_add, mul_add, kron_mul_kron,
    kron_mul_kron, kron_mul_kron, kron_mul_kron, P0_mul_P0, P0_mul_P1, P1_mul_P0, P1_mul_P1, kron_zero_right,
    kron_zero_right, add_zero, zero_add, R_unitary, one_mul, ← kron_add_right, P0_add_P1, kron_one_one]

theorem R_zero_zero : R (fun _ => 0) (fun _ => 0) = 1 / 2 := by
  rw [R, op1, Matrix.of_apply, ryMat]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  push_cast
  ring

theorem block_pdEnc : block pdEnc = pdiag := by
  ext x y
  rw [block_apply, pdEnc, Matrix.add_apply, kron_apply, kron_apply, Matrix.one_apply_eq]
  have h0 : (0 : Qubits 1) = fun _ => 0 := rfl
  rw [h0, R_zero_zero]
  revert x y
  refine forall_q1 (forall_q1 ?_ ?_) (forall_q1 ?_ ?_) <;>
    simp [P0, P1, pdiag, pd, q1_ne, q1_ne.symm]

theorem pdEnc_isBlockEncoding : IsBlockEncoding 1 1 0 pdiag pdEnc := by
  refine ⟨pdEnc_unitary, one_pos, le_rfl, ?_⟩
  rw [block_pdEnc]
  simp

/-- Every `H` continuous on `[0, 1]` has a propagator on `[0, 1]` for every `T`: the time-ordered exponential
(item `TORDERED`) of `−iT H` extended constantly outside `[0, 1]`. -/
theorem exists_propagator {N : ℕ} (T : ℝ) (G : ℝ → Op N) (hG : ContinuousOn G (Icc 0 1)) :
    ∃ U : ℝ → Op N, IsPropagator T 1 G U := by
  set G' : ℝ → Op N :=
    fun s => (-(Complex.I * (T : ℂ))) • G (projIcc (0 : ℝ) 1 zero_le_one s) with hG'
  have h1 : Continuous fun s => G (projIcc (0 : ℝ) 1 zero_le_one s) :=
    hG.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  have hc : Continuous G' := h1.const_smul (-(Complex.I * (T : ℂ)))
  obtain ⟨⟨h0, hd⟩, -⟩ := (TORDERED.statement (Qubits N)).1 G' hc 0
  refine ⟨TORDERED.texp G' 0, h0, fun t ht => ?_⟩
  have h := (hd t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  convert h using 1
  simp [hG', projIcc_of_mem zero_le_one ht]

/-- The schedule (12) at `p = 3/2` is continuous on `[0, 1]` for `κ > 1`. -/
theorem schedule_continuousOn {κ : ℝ} (hκ : 1 < κ) :
    ContinuousOn (schedule (3 / 2) κ) (Icc 0 1) := by
  have hk : 1 ≤ κ ^ ((3 : ℝ) / 2 - 1) := Real.one_le_rpow hκ.le (by norm_num)
  refine continuousOn_const.mul (continuousOn_const.sub (ContinuousOn.rpow_const (by fun_prop) ?_))
  intro s hs
  left
  have : 0 ≤ s * (κ ^ ((3 : ℝ) / 2 - 1) - 1) := mul_nonneg hs.1 (by linarith)
  linarith

theorem continuous_Hf {n : ℕ} (A : Op n) (b : State n) : Continuous (Hf A b) := by
  unfold Hf
  fun_prop

/-- **The propagators exist**: for `κ > 1`, every `A`, `b` and AQC time `T`, the AQC(3/2) evolution has a
propagator on `[0, 1]`. -/
theorem exists_propagator_schedule {n : ℕ} {κ : ℝ} (hκ : 1 < κ) (A : Op n) (b : State n) (T : ℝ) :
    ∃ U : ℝ → Op (1 + n), IsPropagator T 1 (fun s => Hf A b (schedule (3 / 2) κ s)) U :=
  exists_propagator T _ ((continuous_Hf A b).comp_continuousOn (schedule_continuousOn hκ))

/-- **`PathSpectral`'s hypotheses** at `κ = 2`, `A = diag(1, 1/2)`, `b = |0⟩`, every `f ∈ [0, 1]`. -/
theorem pathSpectral_hyps :
    IsPDQLSPMatrix 2 pdiag ∧ ‖(ket (0 : Qubits 1))‖ = 1 ∧ (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨pdiag_isPD, norm_ket _, by constructor <;> norm_num⟩

/-- **`AQC`'s hypotheses** at `κ = 2`, `A = diag(1, 1/2)`, `b = |0⟩`, for every AQC time `T > 0`. -/
theorem aqc_hyps : (1 : ℝ) < 2 ∧ IsPDQLSPMatrix 2 pdiag ∧ ‖(ket (0 : Qubits 1))‖ = 1 ∧
    ∀ T : ℝ, 0 < T → ∃ U : ℝ → Op (1 + 1),
      IsPropagator T 1 (fun s => Hf pdiag (ket 0) (schedule (3 / 2) 2 s)) U :=
  ⟨by norm_num, pdiag_isPD, norm_ket _, fun T _ => exists_propagator_schedule (by norm_num) _ _ T⟩

/-- **`Compose`'s hypotheses** at `m = 1`, `n = 1`, `α = 1`, `κ = 2`, `ε = 1/2`, `A = diag(1, 1/2)`, `b = |0⟩`,
`U_A = pdEnc`, a preparation `O_B`, and every AQC time `T` (so every `T ≥ Cκ`) with a propagator. -/
theorem compose_hyps :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      IsPDQLSPMatrix 2 pdiag ∧ ‖(ket (0 : Qubits 1))‖ = 1 ∧ IsBlockEncoding 1 1 0 pdiag pdEnc ∧
      (∃ OB : Op 1, IsStatePrep (g := 0) (ket (0 : Qubits 1)) OB) ∧
      ∀ T : ℝ, ∃ U : ℝ → Op (1 + 1),
        IsPropagator T 1 (fun s => Hf pdiag (ket 0) (schedule (3 / 2) 2 s)) U :=
  ⟨one_pos, by norm_num, by norm_num, le_rfl, pdiag_isPD, norm_ket _, pdEnc_isBlockEncoding,
    exists_prep (norm_ket _), fun T => exists_propagator_schedule (by norm_num) _ _ T⟩

end

end QCertBench.LTQLSP.Sanity
