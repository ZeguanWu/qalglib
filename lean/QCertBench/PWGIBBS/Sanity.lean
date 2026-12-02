import QCertBench.PWGIBBS.Main

/-!
# PWGIBBS: sanity checks

**Satisfiability** (written at the freeze, AGENTS.md §3 step 2.3). The hypotheses of every claim
hold together: a one-qubit Hamiltonian with the energies `1/4` and `1/2`, `E_max = 1`, the standard
basis as eigenbasis and as the scratchpad family, and a `5`-qubit energy register whose grid
`8E_max j/2^5 = j/4` holds both energies, so the "ignoring fluctuations" case (R12) is met. The
devices of `QPEMark`, `Ideal` and `Runs` are defined from `U`, so their hypotheses hold by
definition.

**Added after the proof** (step 3; this file is not frozen):
* `two_energies`: the single qubit with two energies through `Ideal`, `|0⟩` branch of squared norm
  `(e^{−β/4} + e^{−β/2})/2`;
* `beta_zero`: at `β = 0` the `|0⟩` branch has norm `1`: nothing to amplify;
* `H_zero`: `H = 0` gives `Z = D`, and the printed `0 < H` excludes it from the statement;
* `gibbs4_refuted` (GIBBS-4): Grover's `q = ⌊√(D/Z)⌋` iterations of `(I − 2|Ψ⟩⟨Ψ|)(I − 2Π₀)` send the
  good amplitude to `0` for `H = ln(4/3)·I`, `β = 1` (`Z/D = 3/4`, `q = 1`);
* `gibbs5_refuted` (GIBBS-5): Eq. (7) with the printed `Δβ_{k+1}` does not give `F_k`;
* `gibbs6_refuted` (GIBBS-6): the printed `|f(E, E_a)|²` exceeds `1` while `|a_x|² ≤ 1`.
-/

namespace QCertBench.PWGIBBS.Sanity

open QCertBench.CIRCUIT QCertBench.QPE Matrix
open scoped InnerProductSpace

noncomputable section

/-- The energies: `1/4` for the label `|0⟩`, `1/2` for `|1⟩`. -/
def E1 : Qubits 1 → ℝ := fun a => if a 0 = 0 then 1 / 4 else 1 / 2

/-- `H = diag(1/4, 1/2)`. -/
def H1 : Op 1 := Matrix.diagonal fun a => (E1 a : ℂ)

/-- The standard basis, an orthonormal eigenbasis of `H1`. -/
def u1 : OrthonormalBasis (Qubits 1) ℂ (State 1) := EuclideanSpace.basisFun (Qubits 1) ℂ

lemma E1_pos (a : Qubits 1) : 0 < E1 a ∧ E1 a < 1 := by
  unfold E1
  split_ifs <;> norm_num

lemma u1_apply (a : Qubits 1) : (u1 a : State 1) = ket a := by
  simp [u1, ket]

lemma act_H1 (a : Qubits 1) : act H1 (u1 a) = (E1 a : ℂ) • u1 a := by
  rw [u1_apply, act_ket]
  ext x
  simp only [H1, Matrix.diagonal_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- **`Spec` holds** for `H1`, `u1`, `E1`, `E_max = 1`. -/
theorem spec1 : Spec 1 H1 u1 E1 1 :=
  ⟨act_H1, E1_pos⟩

/-- The scratchpad family `φ_a = |a⟩` (one scratchpad qubit) is orthonormal. -/
theorem orth1 : Orthonormal ℂ fun a : Qubits 1 => (u1 a : State 1) :=
  u1.orthonormal

/-- Both energies lie on the grid `8E_max j/2^5 = j/4` (R12): `1/4 = 8·1/32`, `1/2 = 8·2/32`. -/
theorem grid1 : ∀ a, ∃ j : ℕ, E1 a = 8 * 1 * j / 2 ^ 5 := by
  intro a
  unfold E1
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩

/-- The devices of `QPEMark` and `Ideal`, defined from `U`. -/
def W1 (m : ℕ) : Fin m → Op (1 + (1 + 1)) :=
  fun j => controlled (DENSITY.kron (evolU H1 1) (1 : Op 1) ^ 2 ^ (j : ℕ))

/-- The devices of `Runs`, defined from `U`. -/
def Wruns (m' : ℕ) : (k : ℕ) → Fin m' → Op (1 + wires m' (1 + 1) k) :=
  fun k j => controlled (liftOp m' (1 + 1) (DENSITY.kron (evolU H1 1) (1 : Op 1)) k ^ 2 ^ (j : ℕ))

/-- **All hypotheses of `Ideal` hold together** (and so those of `QPEMark`, `Rotation`, `Marked`):
`q = s = 1`, `m = 5`, `β = 0`. -/
theorem ideal_hyps :
    Spec 1 H1 u1 E1 1 ∧ Orthonormal ℂ (fun a : Qubits 1 => (u1 a : State 1)) ∧ (0 : ℝ) ≤ 0 ∧
      (∀ a, ∃ j : ℕ, E1 a = 8 * 1 * j / 2 ^ 5) ∧
      ∀ j : Fin 5, W1 5 j = controlled (DENSITY.kron (evolU H1 1) (1 : Op 1) ^ 2 ^ (j : ℕ)) :=
  ⟨spec1, orth1, le_rfl, grid1, fun _ => rfl⟩

/-- **All hypotheses of `Runs` and `BadWeight` hold together**: `m = 2` (registers of `6` qubits),
`η = 1`. -/
theorem runs_hyps :
    Spec 1 H1 u1 E1 1 ∧ Orthonormal ℂ (fun a : Qubits 1 => (u1 a : State 1)) ∧ 2 ≤ 2 ∧ 1 ≤ 1 ∧
      ∀ (k : ℕ) (j : Fin (2 + 4)), Wruns (2 + 4) k j =
        controlled (liftOp (2 + 4) (1 + 1) (DENSITY.kron (evolU H1 1) (1 : Op 1)) k ^ 2 ^ (j : ℕ)) :=
  ⟨spec1, orth1, le_rfl, le_rfl, fun _ _ => rfl⟩

/-- **The hypotheses of `Window` and `MedianTail` hold together**: `0 < E_a = 1/4 < E_max = 1`,
`m = 2`, `η = 1`. -/
theorem window_hyps : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ 2 ≤ 2 ∧ 1 ≤ 1 := by
  norm_num

/-- `Z(0) = Tr e^{0} = 2` for one qubit. -/
lemma partZ_H1_zero : partZ H1 0 = 2 := by
  simp [partZ, boltz, NormedSpace.exp_zero, Matrix.trace_one]

/-- **The hypotheses of `RelErr` hold together**: `ℓ = 1`, `ε = 1`, the schedule `β_k = 0`, the
exact estimate `F̂_0 = 1 = F_0`. (Schedules with `F_k ≥ 1/2` and `β_ℓ > 0` are `Schedule`'s.) -/
theorem relErr_hyps :
    Spec 1 H1 u1 E1 1 ∧ (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (fun _ : ℕ => (0 : ℝ)) 0 = 0 ∧
      (∀ k < 1, 1 / 2 ≤ partZ H1 ((fun _ : ℕ => (0 : ℝ)) (k + 1)) /
        partZ H1 ((fun _ : ℕ => (0 : ℝ)) k)) ∧
      ∀ k < 1, |(fun _ : ℕ => (1 : ℝ)) k - partZ H1 ((fun _ : ℕ => (0 : ℝ)) (k + 1)) /
        partZ H1 ((fun _ : ℕ => (0 : ℝ)) k)| ≤ 1 / (1 : ℕ) := by
  refine ⟨spec1, le_rfl, one_pos, le_rfl, rfl, fun k _ => ?_, fun k _ => ?_⟩
  · simp only [partZ_H1_zero]
    norm_num
  · simp only [partZ_H1_zero]
    norm_num

/-- **The hypothesis of `Schedule` holds**: `β = 1 > 0`. -/
theorem schedule_hyps : Spec 1 H1 u1 E1 1 ∧ (0 : ℝ) < 1 :=
  ⟨spec1, one_pos⟩

/-! ## Added after the proof -/

/-- The scratchpad family `φ_a = |a⟩` on one qubit. -/
def φ1 : Qubits 1 → State 1 := fun a => (u1 a : State 1)

/-- **One qubit, two energies** (`Ideal` with `m = 5`): the `|0⟩` branch of the rotated state has
squared norm `Z(β)/D = (e^{−β/4} + e^{−β/2})/2`. -/
theorem two_energies (β : ℝ) (hβ : 0 ≤ β) :
    ∃ r : Qubits 1 → Qubits 5,
      ‖act (piZero 5 (1 + 1)) (act (rotOp 5 (1 + 1) (enRead 1 5) β)
          (addAnc 5 (1 + 1) ((qpeProgram 5 (1 + 1)).run (W1 5)
            (tensor (ket 0) (maxEnt u1 φ1)))))‖ ^ 2 =
        (Real.exp (-(β / 4)) + Real.exp (-(β / 2))) / 2 ∧
      ∀ a, enRead 1 5 (r a) = E1 a := by
  obtain ⟨r, hr, -, -, hn⟩ := ideal 1 1 5 H1 u1 E1 1 φ1 (W1 5) β spec1 orth1 hβ grid1
    (fun _ => rfl)
  refine ⟨r, ?_, hr⟩
  rw [hn, partZ_eq spec1.1]
  have hsum : ∑ a : Qubits 1, Real.exp (-(β * E1 a)) = Real.exp (-(β / 4)) + Real.exp (-(β / 2)) := by
    have he : ∑ a : Qubits 1, Real.exp (-(β * E1 a)) =
        ∑ b : Fin 2, Real.exp (-(β * (if b = 0 then 1 / 4 else 1 / 2))) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun a => rfl)
    rw [he, Fin.sum_univ_two]
    simp only [ite_true, one_ne_zero, ite_false]
    ring_nf
  rw [hsum]
  norm_num

/-- **`β = 0`: nothing to amplify.** The `|0⟩` branch of the rotated `|β_0⟩` has squared norm
`Z(0)/Z(0) = 1`. -/
theorem beta_zero :
    ‖act (piZero 1 (1 + 1)) (act (rotOp 1 (1 + 1) E1 (0 - 0))
        (addAnc 1 (1 + 1) (marked 1 H1 u1 E1 φ1 id 0)))‖ ^ 2 = 1 := by
  rw [(rotation 1 1 1 H1 u1 E1 1 φ1 id E1 0 0 spec1 orth1 (fun _ => rfl) le_rfl le_rfl).2.2]
  exact div_self (partZ_pos spec1.1 0).ne'

/-- **`H = 0`**: `Z(β) = D` for every `β` (the eigen-equation alone gives `partZ_eq`), and the
printed `0 < H` excludes it from every claim's `Spec`. -/
theorem H_zero (β : ℝ) :
    partZ (0 : Op 1) β = 2 ∧ ¬ Spec 1 0 u1 (fun _ => 0) 1 := by
  refine ⟨?_, fun h => lt_irrefl _ (h.2 0).1⟩
  rw [partZ_eq (u := u1) (E := fun _ => 0) (fun a => by simp [act_zero])]
  simp [Finset.card_univ]

/-! ### GIBBS-4: Grover's `q = ⌊√(D/Z)⌋` -/

lemma inner_act_adj {N : ℕ} (U : Op N) (a b : State N) :
    ⟪a, act Uᴴ b⟫_ℂ = ⟪act U a, b⟫_ℂ := by
  rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma inner_self_of_sq {N : ℕ} {x : State N} {r : ℝ} (h : ‖x‖ ^ 2 = r) : ⟪x, x⟫_ℂ = r := by
  apply Complex.ext
  · have := norm_sq_eq_re_inner (𝕜 := ℂ) x
    rw [h] at this
    rw [Complex.ofReal_re]
    exact this.symm
  · rw [Complex.ofReal_im]
    exact inner_self_im (𝕜 := ℂ) x

/-- One Grover iteration `(I − 2|ψ⟩⟨ψ|)(I − 2P)` kills the good part when `⟨ψ|P|ψ⟩ = 3/4`. -/
lemma grover_kills {N : ℕ} (P : Op N) (hPP : P * P = P) (ψ : State N)
    (h1 : ⟪ψ, ψ⟫_ℂ = 1) (h34 : ⟪ψ, act P ψ⟫_ℂ = 3 / 4) :
    act P (act (1 - (2 : ℂ) • DENSITY.ketbra ψ) (act (1 - (2 : ℂ) • P) ψ)) = 0 := by
  have hPψ : act P (act P ψ) = act P ψ := by
    rw [← KICKBACK.act_mul_apply, hPP]
  have hlin : ∀ M : Op N, act (1 - (2 : ℂ) • M) = 1 - (2 : ℂ) • act M := fun M => by
    simp only [act, map_sub, map_smul, map_one]
  rw [hlin, hlin]
  simp only [_root_.sub_apply, one_apply_eq_self,
    _root_.smul_apply, PWGIBBS.act_ketbra]
  have hin : ⟪ψ, ψ - (2 : ℂ) • act P ψ⟫_ℂ = -1 / 2 := by
    rw [inner_sub_right, inner_smul_right, h1, h34]
    norm_num
  rw [hin]
  simp only [map_sub, map_smul, hPψ]
  module

/-- `H = ln(4/3)·I` on one qubit: `Z(1)/D = 3/4`. -/
def E2 : Qubits 1 → ℝ := fun _ => Real.log (4 / 3)

/-- `H = ln(4/3)·I`. -/
def H2 : Op 1 := ((Real.log (4 / 3) : ℝ) : ℂ) • (1 : Op 1)

lemma spec2 : Spec 1 H2 u1 E2 1 := by
  refine ⟨fun a => ?_, fun a => ⟨Real.log_pos (by norm_num), ?_⟩⟩
  · rw [H2, act_smul, act_one]
    rfl
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    simp only [E2]
    linarith

lemma partZ_H2_one : partZ H2 1 = 3 / 2 := by
  rw [partZ_eq spec2.1]
  simp only [E2, one_mul, Real.exp_neg, Real.exp_log (show (0 : ℝ) < 4 / 3 by norm_num),
    Finset.sum_const, Finset.card_univ, DENSITY.card_qubits]
  norm_num

/-- The rotated state `|Ψ⟩` of Eq. (4) for `H2`, `β = 1`. -/
def Ψ2 : State (1 + (1 + (1 + 1))) :=
  act (rotOp 1 (1 + 1) E2 (1 - 0)) (addAnc 1 (1 + 1) (marked 1 H2 u1 E2 φ1 id 0))

lemma piZero_idem : piZero 1 (1 + 1) * piZero 1 (1 + 1) = piZero 1 (1 + 1) := by
  rw [piZero, DENSITY.kron_mul_kron, DENSITY.kron_mul_kron, one_mul, one_mul, proj,
    Matrix.single_mul_single_same, one_mul]

lemma piZero_herm : (piZero 1 (1 + 1))ᴴ = piZero 1 (1 + 1) := by
  rw [piZero, DENSITY.kron_conjTranspose, DENSITY.kron_conjTranspose, conjTranspose_one,
    conjTranspose_one, proj, Matrix.conjTranspose_single, star_one]

lemma rotOp_mem {m n : ℕ} (en : Qubits m → ℝ) (β : ℝ) :
    rotOp m n en β ∈ unitaryGroup (Qubits (m + (1 + n))) ℂ :=
  KICKBACK.condOp_mem_unitaryGroup fun x =>
    kron_one_mem (op1_mem_unitaryGroup (by rw [ryMat_conjTranspose, ryMat_mul_neg]))

lemma norm_act_unitary {N : ℕ} {U : Op N} (hU : U ∈ unitaryGroup (Qubits N) ℂ) (v : State N) :
    ‖act U v‖ = ‖v‖ := by
  have h : ⟪act U v, act U v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← inner_act_adj, ← KICKBACK.act_mul_apply,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU, act_one]
    rfl
  have h2 : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- **GIBBS-4 refuted.** For `H = ln(4/3)·I` (one qubit, `E_max = 1`) at `β = 1`: the good amplitude
of `|Ψ⟩` is `√(Z/D) = √3/2`, PW09's `q = ⌊√(D/Z)⌋` is `1`, and one iteration of
`(I − 2|Ψ⟩⟨Ψ|)(I − 2Π₀)` leaves no `|0⟩` branch at all: not "nearly 1", not `Ω(1)`. -/
theorem gibbs4_refuted :
    Spec 1 H2 u1 E2 1 ∧
      ‖act (piZero 1 (1 + 1)) Ψ2‖ ^ 2 = 3 / 4 ∧
      ⌊Real.sqrt (2 ^ 1 / partZ H2 1)⌋₊ = 1 ∧
      act (piZero 1 (1 + 1))
        (act (1 - (2 : ℂ) • DENSITY.ketbra Ψ2) (act (1 - (2 : ℂ) • piZero 1 (1 + 1)) Ψ2)) = 0 := by
  have hrot := rotation 1 1 1 H2 u1 E2 1 φ1 id E2 0 1 spec2 orth1 (fun _ => rfl) le_rfl zero_le_one
  have h34 : ‖act (piZero 1 (1 + 1)) Ψ2‖ ^ 2 = 3 / 4 := by
    rw [Ψ2, hrot.2.2, partZ_H2_one, partZ_zero spec2.1]
    norm_num
  refine ⟨spec2, h34, ?_, ?_⟩
  · rw [partZ_H2_one, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
    constructor
    · rw [Nat.cast_one, Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    · rw [Real.sqrt_lt' (by norm_num)]
      norm_num
  · refine grover_kills _ piZero_idem Ψ2 ?_ ?_
    · refine inner_self_of_sq (r := 1) ?_
      rw [Ψ2, norm_act_unitary (rotOp_mem _ _),
        norm_addAnc_marked (φ := φ1) (r := id) spec2.1 orth1, one_pow]
    · have h1 : ⟪Ψ2, act (piZero 1 (1 + 1)) Ψ2⟫_ℂ =
          ⟪act (piZero 1 (1 + 1)) Ψ2, act (piZero 1 (1 + 1)) Ψ2⟫_ℂ := by
        conv_lhs => rw [← piZero_idem, KICKBACK.act_mul_apply]
        rw [← inner_act_adj, piZero_herm]
      rw [h1, inner_self_of_sq h34]
      push_cast
      ring

/-! ### GIBBS-5: Eq. (7)'s `Δβ_{k+1}` -/

/-- **GIBBS-5 refuted.** For `H1` and the schedule `β_0 = 0`, `β_1 = 1`, `β_2 = 3`, rotating `|β_0⟩`
by the printed `θ(E, Δβ_1)` (`Δβ_1 = β_2 − β_1 = 2`) gives a `|0⟩` branch of squared norm
`Z(2)/Z(0)`, not `F_0 = Z(1)/Z(0)`. -/
theorem gibbs5_refuted :
    ‖act (piZero 1 (1 + 1)) (act (rotOp 1 (1 + 1) E1 (3 - 1))
        (addAnc 1 (1 + 1) (marked 1 H1 u1 E1 φ1 id 0)))‖ ^ 2 ≠ partZ H1 1 / partZ H1 0 := by
  have hrot := rotation 1 1 1 H1 u1 E1 1 φ1 id E1 0 2 spec1 orth1 (fun _ => rfl) le_rfl
    zero_le_two
  rw [show (3 : ℝ) - 1 = 2 - 0 by norm_num, hrot.2.2]
  intro h
  have hZ0 := partZ_pos spec1.1 0
  rw [div_left_inj' hZ0.ne'] at h
  have hlt : partZ H1 2 < partZ H1 1 := by
    rw [partZ_eq spec1.1, partZ_eq spec1.1]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ =>
      Real.exp_lt_exp.2 (by have := (E1_pos a).1; nlinarith)
  linarith

/-! ### GIBBS-6: the printed `|f(E, E_a)|²` -/

/-- **GIBBS-6 refuted.** For `m = 2`, `E_max = 1`, `E_a = 1/2` and the outcome `x = 0` (read as
`E = 0`), the printed `|f|² = sin((E − E_a)/E_max · π/4 · 2^m)/sin((E − E_a)/E_max · π/4)` is
`1/sin(π/8) > 1`, while the true `|a_x|²` is at most `1`. -/
theorem gibbs6_refuted :
    ‖amp 2 (phaseOf 1 (1 / 2)) (toNat (0 : Qubits 2))‖ ^ 2 ≤ 1 ∧
      1 < Real.sin ((enRead 1 2 0 - 1 / 2) / 1 * (Real.pi / 4) * 2 ^ 2) /
        Real.sin ((enRead 1 2 0 - 1 / 2) / 1 * (Real.pi / 4)) := by
  have h0 : CIRCUIT.toNat (0 : Qubits 2) = 0 := by
    unfold CIRCUIT.toNat
    simp
  have hread : enRead 1 2 (0 : Qubits 2) = 0 := by
    rw [enRead, h0]
    simp
  constructor
  · calc ‖amp 2 (phaseOf 1 (1 / 2)) (toNat (0 : Qubits 2))‖ ^ 2
        ≤ ∑ y : Qubits 2, ‖amp 2 (phaseOf 1 (1 / 2)) (toNat y)‖ ^ 2 :=
          Finset.single_le_sum (f := fun y : Qubits 2 =>
            ‖amp 2 (phaseOf 1 (1 / 2)) (toNat y)‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ _)
      _ = 1 := sum_norm_amp_sq _
  · rw [hread]
    have h1 : (0 - 1 / 2 : ℝ) / 1 * (Real.pi / 4) * 2 ^ 2 = -(Real.pi / 2) := by ring
    have h2 : (0 - 1 / 2 : ℝ) / 1 * (Real.pi / 4) = -(Real.pi / 8) := by ring
    rw [h1, h2, Real.sin_neg, Real.sin_neg, Real.sin_pi_div_two, neg_div_neg_eq]
    have hs0 : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hs1 : Real.sin (Real.pi / 8) < 1 := by
      have := Real.sin_lt (show 0 < Real.pi / 8 by positivity)
      linarith [Real.pi_lt_d2]
    rw [lt_div_iff₀ hs0]
    linarith

end

end QCertBench.PWGIBBS.Sanity
