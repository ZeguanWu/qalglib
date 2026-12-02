import QCertBench.KITAEVPE.Statement
import QCertBench.KICKBACK.Main

/-!
# KITAEVPE: sanity checks for the statement

* **The hypotheses hold together** for every `l`, `q` and every phase `φ`: `U = exp(2πiφ) I` is
  unitary, `|0⟩` is a unit eigenvector, and the device performs `U^{[0,r]}` (`setup_holds`); the
  same for Lemma 9's `Λ(U)` (`setup9_holds`). At `l = 1`, Lemma 10's device `U^{[0,1]}` is
  Lemma 9's `Λ(U)` (`powerOp_one`).
* **`l = 1`.** The reconciliation is the single localization (`reconcile_one`), the precision is
  `1/8` (`precision_one`), and the device's control position `0` is the round's result wire
  (`devWires_one`).
* **`φ = 0`.** A round of variant `0` leaves `|0⟩` on its result wire, so it reads `0` with
  certainty (`roundAmp_zero_cos`); a round of variant `1` reads `0` and `1` with probability `1/2`
  each (`roundAmp_zero_sin`).
* **The success conditions are not trivial.** For every output `e`, the phase `φ = e + 1/2` is
  more than `2^{-l-2}` (and more than any `δ < 1/2`) away on the circle (`not_trivial`,
  `not_trivial9`).
* **Definition checks.** Kitaev's precision `(1/8) 2^{-(l-1)}` is `2^{-l-2}` (`precision_eq`); the
  control wire `Fin.rev j` has the weight `2^j` (`toNat_update_rev`); the grid for `δ = 1/8` has
  Kitaev's eight points (`grid_eighth`); the localization is a grid point (`locate_lt`).
-/

namespace QCertBench.KITAEVPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT QCertBench.QPE Matrix

noncomputable section

/-! ### The hypotheses hold together -/

lemma norm_exp_two_pi (θ : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * θ)‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma exp_smul_one_mem (q : ℕ) (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * θ) • (1 : Op q) ∈ unitaryGroup (Qubits q) ℂ := by
  rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul]
  have h : Complex.exp (2 * Real.pi * Complex.I * θ) * star (Complex.exp (2 * Real.pi * Complex.I * θ)) =
      1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_two_pi]
    simp
  rw [h, one_smul]

lemma act_exp_smul_one (q : ℕ) (θ : ℝ) (ξ : State q) :
    act (Complex.exp (2 * Real.pi * Complex.I * θ) • (1 : Op q)) ξ =
      Complex.exp (2 * Real.pi * Complex.I * θ) • ξ := by
  rw [act_smul, act_one]
  rfl

/-- The hypotheses of `Product` and `Lemma10` hold together, for every `l`, `q` and phase `φ`. -/
theorem setup_holds (l q : ℕ) (φ : ℝ) :
    ∃ (U : Op q) (W : Unit → Op (l + q)) (ξ : State q), Setup l q U W ξ φ ∧ ‖ξ‖ = 1 :=
  ⟨_, fun _ => powerOp l q (Complex.exp (2 * Real.pi * Complex.I * φ) • (1 : Op q)), ket 0,
    ⟨exp_smul_one_mem q φ, rfl, act_exp_smul_one q φ _⟩, norm_ket 0⟩

/-- The hypotheses of `Lemma9` hold together, for every `q` and phase `φ`. -/
theorem setup9_holds (q : ℕ) (φ : ℝ) :
    ∃ (U : Op q) (W : Unit → Op (1 + q)) (ξ : State q), Setup9 q U W ξ φ ∧ ‖ξ‖ = 1 :=
  ⟨_, fun _ => controlled (Complex.exp (2 * Real.pi * Complex.I * φ) • (1 : Op q)), ket 0,
    ⟨exp_smul_one_mem q φ, rfl, act_exp_smul_one q φ _⟩, norm_ket 0⟩

/-- For `l = 1`, the label of one qubit is its bit. -/
lemma toNat_one (x : Qubits 1) : toNat x = (x 0 : ℕ) := by
  simp [CIRCUIT.toNat]

/-- At `l = 1`, Lemma 10's device `U^{[0,1]}` is Lemma 9's `Λ(U)`. -/
theorem powerOp_one (q : ℕ) (U : Op q) : powerOp 1 q U = controlled U := by
  rw [powerOp]
  simp_rw [toNat_one]
  exact KICKBACK.condOp_pow_eq_controlled U

/-! ### `l = 1` -/

theorem reconcile_one (σ : ℕ → ℝ) : reconcile 1 σ = σ 0 := by
  simp [reconcile]

theorem precision_one : (1 : ℝ) / 2 ^ (1 + 2) = 1 / 8 := by
  norm_num

theorem devWires_one (q N : ℕ) (k : Fin N) :
    devWires 1 q N k 0 (Fin.castAdd q 0) = Fin.castAdd (1 + q) k := by
  simp [devWires]

/-! ### `φ = 0` -/

theorem roundAmp_zero_cos (s N : ℕ) (k : Fin N) (h : roundVar s k = 0) :
    roundAmp s 0 k = ![1, 0] := by
  have hp : roundPhase s k 0 = 0 := by
    simp [roundPhase, h]
  ext b
  fin_cases b <;> simp [roundAmp, hp]

theorem roundAmp_zero_sin (s N : ℕ) (k : Fin N) (h : roundVar s k = 1) (b : Fin 2) :
    ‖roundAmp s 0 k b‖ ^ 2 = 1 / 2 := by
  have hp : roundPhase s k 0 = 1 / 4 := by
    simp [roundPhase, h]
  have he : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = Complex.I := by
    have : (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = (Real.pi / 2 : ℝ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  fin_cases b
  · simp only [roundAmp, hp, he]
    simp [Complex.norm_def, Complex.normSq_apply]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · simp only [roundAmp, hp, he]
    simp [Complex.norm_def, Complex.normSq_apply]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-! ### The success conditions are not trivial -/

lemma circDist_neg_half : circDist (-(1 / 2)) = 1 / 2 := by
  have h : round (-(1 / 2) : ℝ) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    norm_num
  unfold circDist
  rw [h]
  norm_num

/-- Lemma 10's success condition rejects some output: every output `e` is more than `2^{-l-2}` from
the phase `e + 1/2`. -/
theorem not_trivial (l : ℕ) (e : ℝ) : ¬ circDist (e - (e + 1 / 2)) ≤ 1 / 2 ^ (l + 2) := by
  have h : e - (e + 1 / 2) = -(1 / 2) := by ring
  rw [h, circDist_neg_half, not_le]
  have h4 : (4 : ℝ) ≤ 2 ^ (l + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (l + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Lemma 9's success condition rejects some output whenever `δ < 1/2`. -/
theorem not_trivial9 (δ : ℝ) (hδ : δ < 1 / 2) (e : ℝ) : ¬ circDist (e - (e + 1 / 2)) ≤ δ := by
  have h : e - (e + 1 / 2) = -(1 / 2) := by ring
  rw [h, circDist_neg_half, not_le]
  exact hδ

/-! ### Definition checks -/

/-- Kitaev's `(1/8) 2^{-(l-1)} = 2^{-l-2}`, for `l ≥ 1`. -/
theorem precision_eq (l : ℕ) (hl : 1 ≤ l) : (1 : ℝ) / 8 * (1 / 2) ^ (l - 1) = 1 / 2 ^ (l + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel, one_div, inv_pow]
  rw [show m + 1 + 2 = m + 3 by ring, pow_add]
  norm_num

/-- The control wire `Fin.rev j` has the weight `2^j`: the label with bit `b` on it and `0`
elsewhere is the number `b 2^j`. -/
theorem toNat_update_rev (l : ℕ) (j : Fin l) (b : Fin 2) :
    toNat (Function.update (0 : Qubits l) (Fin.rev j) b) = (b : ℕ) * 2 ^ (j : ℕ) := by
  rw [CIRCUIT.toNat, Finset.sum_eq_single (Fin.rev j)]
  · rw [Function.update_self, Fin.val_rev]
    congr 2
    have := j.isLt
    omega
  · intro i _ hi
    rw [Function.update_of_ne hi]
    simp
  · simp

/-- The grid for `δ = 1/8` has Kitaev's eight points. -/
theorem grid_eighth : grid (1 / 8) = 8 := by
  rw [grid]
  norm_num

/-- The localization is a grid point. -/
theorem locate_lt (G : ℕ) (hG : 0 < G) (c d : ℝ) : locate G c d < G := by
  rw [locate]
  cases h : (List.range G).argmax (score G c d) with
  | none =>
    rw [List.argmax_eq_none, List.range_eq_nil] at h
    omega
  | some t =>
    have ht := List.argmax_mem h
    rw [List.mem_range] at ht
    simpa using ht

end

end QCertBench.KITAEVPE
