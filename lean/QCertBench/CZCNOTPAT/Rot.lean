import QCertBench.CZCNOTPAT.Chain

/-!
# CZCNOTPAT: the wire, `P(α)` and the general rotation (proof)

* `chain3 θ` is `X_3^{s_2} Z_3^{s_1} M_2^0 M_1^θ E_23 E_12` on `{1, 2, 3}`: the wire is `chain3 0` and
  the `P(α)` pattern is `chain3 (−α)`, both by unfolding. Its branch maps are
  `(−1)^{s_1 s_2} (1/2) J(0) J(−θ)` (`branchMat_chain3`), so it realizes `J(0) J(−θ)`: the identity for
  `θ = 0` (`J(0) = H`, `H² = I`) and `P(α) = J(0) J(α)` for `θ = −α` (item JGADGET's helper lemma
  `phaseMat_eq_jMat_zero_mul`).
* The rotation pattern's branch maps are `c_𝐬 (1/4) R(α, β, γ)` with
  `c_𝐬 = (−1)^{(s_1 + s_3) s_4 + s_1 s_2} e^{iβ s_1} e^{iα s_2}` (`branchMat_rotation`).

In both, the run on total assignments (`Tot`) is reordered into blocks `M_k E_{k,k+1}` (`tM_tE`),
each block and correction acts on one vector (`block`, `corrZ`, `corrX`), and the product of
`2 × 2` matrices is put in normal form, bit case by bit case, with `J(a) X = e^{ia} Z J(−a)`,
`J(a) Z = X J(a)` and the Pauli relations (`chain3_core`, `rot_core`).
-/

namespace QCertBench.CZCNOTPAT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM
  QCertBench.JGADGET QCertBench.PAULI
open Cmd Signal

noncomputable section

local notation "r" => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma planeAngle_one_zero (θ : ℝ) : planeAngle .XY θ 1 0 = -θ := by
  rw [planeAngle_XY]
  simp [depAngle]

/-! ## The three-qubit chain -/

/-- `X_3^{s_2} Z_3^{s_1} M_2^0 M_1^θ E_23 E_12` on `V = {1, 2, 3}`, `I = {1}`, `O = {3}`; the wire
is `chain3 0` and the `P(α)` pattern is `chain3 (−α)`. -/
abbrev chain3 (θ : ℝ) : Pattern ℕ :=
  ⟨{1, 2, 3}, {1}, {3},
    [X 3 (out 2), Z 3 (out 1), M 2 .XY 0 zero zero, M 1 .XY θ zero zero,
      E 2 3 (by decide), E 1 2 (by decide)].reverse⟩

/-- The sign of a branch of `chain3 θ`: `(−1)^{s_1 s_2}`. -/
def chainSign (b1 b2 : Fin 2) : ℂ :=
  (-1 : ℂ) ^ ((b1 : ℕ) * (b2 : ℕ))

lemma norm_chainSign (b1 b2 : Fin 2) : ‖chainSign b1 b2‖ = 1 := by
  simp [chainSign]

/-- `X^{s_2} Z^{s_1} X^{s_2} J(0) X^{s_1} J(−θ) = (−1)^{s_1 s_2} J(0) J(−θ)`. -/
lemma chain3_core (θ : ℝ) (b1 b2 : Fin 2) :
    pauliXMat ^ (b2 : ℕ) * (pauliZMat ^ (b1 : ℕ) * (pauliXMat ^ (b2 : ℕ) * (jMat 0 *
      (pauliXMat ^ (b1 : ℕ) * jMat (-θ))))) = chainSign b1 b2 • (jMat 0 * jMat (-θ)) := by
  fin_cases b1 <;> fin_cases b2 <;>
    simp only [chainSign, pow_zero, pow_one, mul_zero, zero_mul, mul_one, one_mul, neg_zero, jX,
      xX, zZ, zX, Matrix.mul_neg, Complex.ofReal_zero, Complex.exp_zero, one_smul]
  all_goals
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring1

/-- **The run of `chain3 θ`** on a function of qubit 1's bit. -/
lemma trun_chain3 (θ : ℝ) (σ : ℕ → Fin 2) (F : (ℕ → Fin 2) → ℂ) (K : ℂ) (φ : Fin 2 → ℂ)
    (hF : ∀ z, F z = K * φ (z 1)) (z : ℕ → Fin 2) :
    trun σ (chain3 θ).cmds F z =
      K * ((chainSign (σ 1) (σ 2) • (jMat 0 * jMat (-θ))) *ᵥ φ) (z 3) := by
  show trun σ [E 1 2 (by decide), E 2 3 (by decide), M 1 .XY θ zero zero, M 2 .XY 0 zero zero,
    Z 3 (out 1), X 3 (out 2)] F z = _
  simp only [trun]
  rw [tM_tE (i := 1) (j := 2) (k := 3) σ (by decide) (by decide)]
  rw [corrX σ 3 _ _ K _ (corrZ σ 3 _ _ K _
    (block (i := 2) (j := 3) σ (by decide) _ _ _ _ K _
    (block (i := 1) (j := 2) σ (by decide) θ zero zero F K φ hF)))]
  simp only [Signal.eval_out, Signal.eval_zero, planeAngle_zero_zero, neg_zero,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [chain3_core]

/-- The input basis vector `|x_1⟩` as a function of a bit. -/
lemma tot_vket_single (x : VQubits {a // a ∈ ({1} : Finset ℕ)}) (z : ℕ → Fin 2) :
    tot (vket x) z = (fun c => if c = x ⟨1, Finset.mem_singleton_self 1⟩ then (1 : ℂ) else 0) (z 1) := by
  simp only [tot_vket, single_iff]

/-- **The branch maps of `chain3 θ`**: `(−1)^{s_1 s_2} (1/2) J(0) J(−θ)`. -/
theorem branchMat_chain3 (θ : ℝ) (hP : (chain3 θ).Valid) (s : Outcomes (chain3 θ)) :
    branchMat (chain3 θ) s =
      (chainSign (outcomeMap (chain3 θ) s 1) (outcomeMap (chain3 θ) s 2) * r ^ 2) •
        liftMat 1 3 (jMat 0 * jMat (-θ)) := by
  ext y x
  rw [branchMat_eq _ hP]
  have hprep : (chain3 θ).implicitPrep.card = 2 := of_decide_eq_true (by rfl)
  rw [hprep, trun_chain3 θ (outcomeMap (chain3 θ) s) (fun z => r ^ 2 * tot (vket x) z) (r ^ 2)
    (fun c => if c = x ⟨1, Finset.mem_singleton_self 1⟩ then (1 : ℂ) else 0)
    (fun z => congrArg (r ^ 2 * ·) (tot_vket_single x z)), mulVec_basis,
    ext_of_mem y (Finset.mem_singleton_self 3)]
  simp only [Matrix.smul_apply, smul_eq_mul, liftMat, Matrix.of_apply]
  ring

theorem realize_chain3 (θ : ℝ) (hP : (chain3 θ).Valid) (ρ) :
    realize (chain3 θ) ρ = liftMat 1 3 (jMat 0 * jMat (-θ)) * ρ * (liftMat 1 3 (jMat 0 * jMat (-θ)))ᴴ := by
  refine realize_of_branches (P := chain3 θ) (liftMat 1 3 (jMat 0 * jMat (-θ))) (r ^ 2)
    (fun s => chainSign (outcomeMap (chain3 θ) s 1) (outcomeMap (chain3 θ) s 2))
    (fun s => norm_chainSign _ _) ?_ (branchMat_chain3 θ hP) ρ
  rw [card_outcomes, star_pow, star_r, ← mul_pow, ← sq, r_sq]
  have : ((chain3 θ).V \ (chain3 θ).O).card = 2 := of_decide_eq_true (by rfl)
  rw [this]
  norm_num

theorem wire : Wire := by
  refine ⟨wirePattern_valid, fun ρ => ?_⟩
  have h := realize_chain3 0 wirePattern_valid ρ
  rwa [neg_zero, ← hadamardMat_eq_jMat_zero, CIRCUIT.hadamardMat_mul_self] at h

theorem phase : Phase := by
  intro α
  refine ⟨phasePattern_valid α, fun ρ => ?_⟩
  have h := realize_chain3 (-α) (phasePattern_valid α) ρ
  rwa [neg_neg, ← phaseMat_eq_jMat_zero_mul] at h

/-! ## The general rotation -/

/-- The phase of a branch of the rotation pattern:
`(−1)^{(s_1 + s_3) s_4 + s_1 s_2} e^{iβ s_1} e^{iα s_2}`. -/
def rotPhase (α β : ℝ) (b1 b2 b3 b4 : Fin 2) : ℂ :=
  (-1 : ℂ) ^ (((b1 + b3 : Fin 2) : ℕ) * (b4 : ℕ) + (b1 : ℕ) * (b2 : ℕ)) *
    Complex.exp ((β : ℂ) * Complex.I) ^ (b1 : ℕ) * Complex.exp ((α : ℂ) * Complex.I) ^ (b2 : ℕ)

lemma norm_rotPhase (α β : ℝ) (b1 b2 b3 b4 : Fin 2) : ‖rotPhase α β b1 b2 b3 b4‖ = 1 := by
  simp [rotPhase, Complex.norm_exp_ofReal_mul_I]

/-- `X^{s_2 + s_4} Z^{s_1 + s_3} X^{s_4} J(0) X^{s_3} J(−θ_3) X^{s_2} J(−θ_2) X^{s_1} J(−γ) =
c_𝐬 R(α, β, γ)` with `θ_2 = (−1)^{s_1} β`, `θ_3 = (−1)^{s_2} α`. -/
lemma rot_core (α β γ : ℝ) (b1 b2 b3 b4 : Fin 2) :
    pauliXMat ^ ((b2 + b4 : Fin 2) : ℕ) * (pauliZMat ^ ((b1 + b3 : Fin 2) : ℕ) *
      (pauliXMat ^ (b4 : ℕ) * (jMat 0 *
      (pauliXMat ^ (b3 : ℕ) * (jMat (-planeAngle .XY α b2 0) *
      (pauliXMat ^ (b2 : ℕ) * (jMat (-planeAngle .XY β b1 0) *
      (pauliXMat ^ (b1 : ℕ) * jMat (-γ))))))))) =
    rotPhase α β b1 b2 b3 b4 • rotMat α β γ := by
  fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4 <;>
    simp only [rotPhase, rotMat, Fin.isValue, Fin.reduceAdd, Fin.val_zero, Fin.val_one,
      Fin.zero_eta, Fin.mk_one, pow_zero, pow_one, mul_zero, zero_mul, mul_one, one_mul, add_zero,
      zero_add, Matrix.mul_assoc, neg_neg, neg_zero, planeAngle_zero_zero, planeAngle_one_zero, jX,
      jZ, xX, zZ, zX, Matrix.mul_smul, Matrix.mul_neg, smul_smul, smul_neg, Complex.ofReal_zero,
      Complex.exp_zero, one_smul]
  all_goals
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring1

/-- **The run of the rotation pattern** on a function of qubit 1's bit. -/
lemma trun_rotation (α β γ : ℝ) (σ : ℕ → Fin 2) (F : (ℕ → Fin 2) → ℂ) (K : ℂ) (φ : Fin 2 → ℂ)
    (hF : ∀ z, F z = K * φ (z 1)) (z : ℕ → Fin 2) :
    trun σ (rotationPattern α β γ).cmds F z =
      K * ((rotPhase α β (σ 1) (σ 2) (σ 3) (σ 4) • rotMat α β γ) *ᵥ φ) (z 5) := by
  show trun σ [E 1 2 (by decide), E 2 3 (by decide), E 3 4 (by decide), E 4 5 (by decide),
    M 1 .XY γ zero zero, M 2 .XY β (out 1) zero, M 3 .XY α (out 2) zero, M 4 .XY 0 zero zero,
    Z 5 (out 1 + out 3), X 5 (out 2 + out 4)] F z = _
  simp only [trun]
  rw [tM_tE (i := 1) (j := 4) (k := 5) σ (by decide) (by decide),
    tM_tE (i := 1) (j := 3) (k := 4) σ (by decide) (by decide),
    tM_tE (i := 1) (j := 2) (k := 3) σ (by decide) (by decide),
    tM_tE (i := 2) (j := 4) (k := 5) σ (by decide) (by decide),
    tM_tE (i := 2) (j := 3) (k := 4) σ (by decide) (by decide),
    tM_tE (i := 3) (j := 4) (k := 5) σ (by decide) (by decide)]
  rw [corrX σ 5 _ _ K _ (corrZ σ 5 _ _ K _
    (block (i := 4) (j := 5) σ (by decide) _ _ _ _ K _
    (block (i := 3) (j := 4) σ (by decide) _ _ _ _ K _
    (block (i := 2) (j := 3) σ (by decide) _ _ _ _ K _
    (block (i := 1) (j := 2) σ (by decide) γ zero zero F K φ hF)))))]
  simp only [Signal.eval_add, Signal.eval_out, Signal.eval_zero, planeAngle_zero_zero, neg_zero,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [rot_core]

/-- **The branch maps of the rotation pattern**: `c_𝐬 (1/4) R(α, β, γ)`. -/
theorem branchMat_rotation (α β γ : ℝ) (s : Outcomes (rotationPattern α β γ)) :
    branchMat (rotationPattern α β γ) s =
      (rotPhase α β (outcomeMap (rotationPattern α β γ) s 1) (outcomeMap (rotationPattern α β γ) s 2)
        (outcomeMap (rotationPattern α β γ) s 3) (outcomeMap (rotationPattern α β γ) s 4) * r ^ 4) •
        liftMat 1 5 (rotMat α β γ) := by
  ext y x
  rw [branchMat_eq _ (rotationPattern_valid α β γ)]
  have hprep : (rotationPattern α β γ).implicitPrep.card = 4 := of_decide_eq_true (by rfl)
  rw [hprep, trun_rotation α β γ (outcomeMap (rotationPattern α β γ) s)
    (fun z => r ^ 4 * tot (vket x) z) (r ^ 4)
    (fun c => if c = x ⟨1, Finset.mem_singleton_self 1⟩ then (1 : ℂ) else 0)
    (fun z => congrArg (r ^ 4 * ·) (tot_vket_single x z)), mulVec_basis,
    ext_of_mem y (Finset.mem_singleton_self 5)]
  simp only [Matrix.smul_apply, smul_eq_mul, liftMat, Matrix.of_apply]
  ring

theorem rotation : Rotation := by
  intro α β γ
  refine ⟨rotationPattern_valid α β γ, fun ρ => realize_of_branches (P := rotationPattern α β γ)
    (liftMat 1 5 (rotMat α β γ)) (r ^ 4)
    (fun s => rotPhase α β (outcomeMap (rotationPattern α β γ) s 1)
      (outcomeMap (rotationPattern α β γ) s 2) (outcomeMap (rotationPattern α β γ) s 3)
      (outcomeMap (rotationPattern α β γ) s 4))
    (fun s => norm_rotPhase _ _ _ _ _ _) ?_ (branchMat_rotation α β γ) ρ⟩
  rw [card_outcomes, star_pow, star_r, ← mul_pow, ← sq, r_sq]
  have : ((rotationPattern α β γ).V \ (rotationPattern α β γ).O).card = 4 :=
    of_decide_eq_true (by rfl)
  rw [this]
  norm_num

end

end QCertBench.CZCNOTPAT
