import QCertBench.ANGLEERROR.Statement
import QCertBench.KITAEVMBQC.Statement
import QCertBench.JORDANWIGNER.Reduce

/-!
# ANGLEERROR: the error-prone Euler legs, (S100)–(S102)

The errors of (S98)–(S99) shift the Euler angles of each leg. With `−α = β = γ = π/2`, the shifts move
out of the legs (`leg1`, `leg2`):

* first leg: `R_x(ζ + a) R_z(β + b) R_x(α + c) = R_x(ζ) R_z(β) R_x(α) · R_z(−a) R_y(−b) R_x(c)`;
* second leg: `R_x(−(α + a)) R_z(−(β + b)) R_x(−(γ + c)) = (R_z(−c) R_y(−b) R_x(a))† · R_x(−α) R_z(−β) R_x(−γ)`,

because `R_x(π/2) R_z(b) R_x(π/2)† = R_y(−b)` and `W σ_x W† = −σ_z` for `W = R_x(π/2) R_z(−π/2)`. On the
two wires, the error-prone legs around `R_zz` are `Ũ_ε† · (S32) · U_ε` (`errLegs`): the error unitaries
(S101)–(S102).
-/

namespace QCertBench.ANGLEERROR

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.ZZPATTERN
open QCertBench.KITAEVMBQC (αE βE γE phiM gMu MBQCForm)
open QCertBench.LOCALCOMP (expPauli expPauli_pi_div_two expPauli_neg_pi_div_two)

noncomputable section

/-! ## One-qubit rotations (EXACTUNIV's `rzMat_add`, `rzMat_conjTranspose`; CIRCUIT's
`ryMat_conjTranspose`) -/

lemma rzMat_mul_conjTranspose (θ : ℝ) : rzMat θ * (rzMat θ)ᴴ = 1 := by
  rw [rzMat_conjTranspose, rzMat_add, add_neg_cancel, rzMat_zero]

lemma rzMat_conjTranspose_mul (θ : ℝ) : (rzMat θ)ᴴ * rzMat θ = 1 := by
  rw [rzMat_conjTranspose, rzMat_add, neg_add_cancel, rzMat_zero]

/-- `R_x(π/2) R_z(b) R_x(π/2)† = R_y(−b)`. -/
lemma rx_conj_rz (b : ℝ) :
    rxMat (Real.pi / 2) * rzMat b * (rxMat (Real.pi / 2))ᴴ = ryMat (-b) := by
  rw [rzMat_expPauli, conj_rot2 _ (rxMat_mul_conjTranspose _) b (a := 3) (by decide), rx_conj_Z,
    ryMat_expPauli, expPauli_half (-b) (a := 2) (by decide)]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul, smul_neg,
    sub_neg_eq_add]

/-- `R_z(b) R_x(α) = R_x(α) R_y(−b)`. -/
lemma rz_mul_rxα (b : ℝ) : rzMat b * rxMat αE = rxMat αE * ryMat (-b) := by
  have hα : rxMat αE = (rxMat (Real.pi / 2))ᴴ := by
    rw [rxMat_conjTranspose]
    rfl
  rw [hα, ← rx_conj_rz b]
  simp only [← Matrix.mul_assoc, rxMat_conjTranspose_mul, Matrix.one_mul]

/-- `W σ_x W† = −σ_z` for `W = R_x(π/2) R_z(−π/2)`. -/
lemma conjX :
    (rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2))) * pauliMat 1 *
      (rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)))ᴴ = -pauliMat 3 := by
  obtain ⟨-, -, -, hXY, -, hZX, -, -, -⟩ := pauliMatrices
  have h1 : rzMat (-(Real.pi / 2)) * pauliMat 1 * (rzMat (-(Real.pi / 2)))ᴴ = -pauliMat 2 := by
    rw [rzMat_expPauli, conj_half (a := 3) (b := 1) (by decide) (by decide), neg_neg,
      expPauli_pi_div_two (j := 3) (by decide), pauliMat_three, pauliMat_one, pauliMat_two,
      Matrix.smul_mul, hZX, smul_smul, Complex.I_mul_I, neg_one_smul]
  have h2 : rxMat (Real.pi / 2) * pauliMat 2 * (rxMat (Real.pi / 2))ᴴ = pauliMat 3 := by
    rw [rxMat_expPauli, conj_half (a := 1) (b := 2) (by decide) (by decide),
      expPauli_neg_pi_div_two (j := 1) (by decide), pauliMat_one, pauliMat_two, pauliMat_three,
      Matrix.smul_mul, hXY, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [conjTranspose_mul]
  calc rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)) * pauliMat 1 *
        ((rzMat (-(Real.pi / 2)))ᴴ * (rxMat (Real.pi / 2))ᴴ)
      = rxMat (Real.pi / 2) * (rzMat (-(Real.pi / 2)) * pauliMat 1 * (rzMat (-(Real.pi / 2)))ᴴ) *
          (rxMat (Real.pi / 2))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = -(rxMat (Real.pi / 2) * pauliMat 2 * (rxMat (Real.pi / 2))ᴴ) := by
        rw [h1, Matrix.mul_neg, Matrix.neg_mul]
    _ = -pauliMat 3 := by
        rw [h2]

/-- `W R_x(a) W† = R_z(−a)` for `W = R_x(π/2) R_z(−π/2)`. -/
lemma conj_rx (a : ℝ) :
    (rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2))) * rxMat a *
      (rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)))ᴴ = rzMat (-a) := by
  have hW : (rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2))) *
      (rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)))ᴴ = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rzMat _),
      rzMat_mul_conjTranspose, Matrix.one_mul, rxMat_mul_conjTranspose]
  rw [rxMat_expPauli a, conj_rot2 _ hW a (a := 1) (by decide), conjX, rzMat_expPauli (-a),
    expPauli_half (-a) (a := 3) (by decide)]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul, smul_neg,
    sub_neg_eq_add]

/-- `R_x(a) · R_z(β) R_x(α) = R_z(β) R_x(α) · R_z(−a)`. -/
lemma rx_mul_V (a : ℝ) :
    rxMat a * (rzMat βE * rxMat αE) = (rzMat βE * rxMat αE) * rzMat (-a) := by
  have hV : (rzMat βE * rxMat αE)ᴴ = rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)) := by
    rw [conjTranspose_mul, rxMat_conjTranspose, rzMat_conjTranspose]
    simp only [αE, βE, neg_neg]
  have hVV : (rzMat βE * rxMat αE) * (rzMat βE * rxMat αE)ᴴ = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rxMat αE), rxMat_mul_conjTranspose,
      Matrix.one_mul, rzMat_mul_conjTranspose]
  have h := conj_rx a
  rw [← hV, conjTranspose_conjTranspose] at h
  calc rxMat a * (rzMat βE * rxMat αE)
      = ((rzMat βE * rxMat αE) * (rzMat βE * rxMat αE)ᴴ) * (rxMat a * (rzMat βE * rxMat αE)) := by
        rw [hVV, Matrix.one_mul]
    _ = (rzMat βE * rxMat αE) * ((rzMat βE * rxMat αE)ᴴ * rxMat a * (rzMat βE * rxMat αE)) := by
        simp only [Matrix.mul_assoc]
    _ = (rzMat βE * rxMat αE) * rzMat (-a) := by
        rw [h]

/-! ## The two legs -/

/-- **The first leg with errors**: `R_x(ζ + a) R_z(β + b) R_x(α + c) = R_x(ζ) R_z(β) R_x(α) · R_z(−a) R_y(−b) R_x(c)`. -/
theorem leg1 (ζ a b c : ℝ) :
    rxMat (ζ + a) * rzMat (βE + b) * rxMat (αE + c) =
      (rxMat ζ * rzMat βE * rxMat αE) * (rzMat (-a) * ryMat (-b) * rxMat c) := by
  rw [← rxMat_add ζ a, ← rzMat_add βE b, ← rxMat_add αE c]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rzMat b), rz_mul_rxα, Matrix.mul_assoc, ← Matrix.mul_assoc (rzMat βE),
    ← Matrix.mul_assoc (rxMat a), rx_mul_V]
  simp only [Matrix.mul_assoc]

/-- **The second leg with errors**:
`R_x(−(α + a)) R_z(−(β + b)) R_x(−(γ + c)) = (R_z(−c) R_y(−b) R_x(a))† · R_x(−α) R_z(−β) R_x(−γ)`. -/
theorem leg2 (a b c : ℝ) :
    rxMat (-(αE + a)) * rzMat (-(βE + b)) * rxMat (-(γE + c)) =
      (rzMat (-c) * ryMat (-b) * rxMat a)ᴴ * (rxMat (-αE) * rzMat (-βE) * rxMat (-γE)) := by
  have h := congrArg conjTranspose (leg1 γE c b a)
  rw [conjTranspose_mul (rxMat γE * rzMat βE * rxMat αE),
    show (rxMat γE * rzMat βE * rxMat αE)ᴴ = rxMat (-αE) * rzMat (-βE) * rxMat (-γE) by
      simp only [conjTranspose_mul, rxMat_conjTranspose, rzMat_conjTranspose, Matrix.mul_assoc]] at h
  rw [← h]
  simp only [conjTranspose_mul, rxMat_conjTranspose, rzMat_conjTranspose, Matrix.mul_assoc]

/-! ## Two wires -/

lemma onWire_mul' {n : ℕ} (j : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onWire j (A * B) = onWire j A * onWire j B := by
  simp only [onWire, op1_mul, embed_mul]

lemma onWire_conjTranspose {n : ℕ} (j : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onWire j Aᴴ = (onWire j A)ᴴ := by
  simp only [onWire, op1_conjTranspose, embed_conjTranspose]

lemma onWire_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onWire (0 : Fin 2) A * onWire 1 B = onWire 1 B * onWire 0 A := by
  rw [onWire_mul_onWire (by decide), onWire_mul_onWire (by decide),
    Function.update_comm (by decide : (0 : Fin 2) ≠ 1)]

/-- The exact first leg of (S32) on one wire: `R_x(2gφ + γ) R_z(β) R_x(α)`. -/
def legA (g φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rxMat (2 * g * φ + γE) * rzMat βE * rxMat αE

/-- The exact second leg of (S32) on one wire: `R_x(−α) R_z(−β) R_x(−γ)`. -/
def legB : Matrix (Fin 2) (Fin 2) ℂ :=
  rxMat (-αE) * rzMat (-βE) * rxMat (-γE)

/-- The factor of `U_ε` on qubit `q + 1`: `R_z(−ε_{φ̄}) R_y(−ε_{ψ̄^{−2}}) R_x(ε_{ψ̄^{−1}})`. -/
def errA (ε : Errs) (q : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  rzMat (-ε.phi q) * ryMat (-ε.psiM2 q) * rxMat (ε.psiM1 q)

/-- The factor of `Ũ_ε` on qubit `q + 1`: `R_z(−ε_{ψ̄^3}) R_y(−ε_{ψ̄^2}) R_x(ε_{ψ̄^1})`. -/
def errB (ε : Errs) (q : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  rzMat (-ε.psi3 q) * ryMat (-ε.psi2 q) * rxMat (ε.psi1 q)

lemma uEps_eq (ε : Errs) : uEps ε = onWire 0 (errA ε 0) * onWire 1 (errA ε 1) := by
  simp only [uEps, errA, onWire_mul', Matrix.mul_assoc]

lemma uTilde_eq (ε : Errs) : uTilde ε = onWire 0 (errB ε 0) * onWire 1 (errB ε 1) := by
  simp only [uTilde, errB, onWire_mul', Matrix.mul_assoc]

/-- The first leg of qubit `q + 1` with its errors (the Euler angles of (S98)). -/
def legAε (g φ : ℝ) (ε : Errs) (q : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat (αE + ε.psiM1 q) (βE + ε.psiM2 q) (2 * g * φ + γE + ε.phi q)

/-- The second leg of qubit `q + 1` with its errors (the Euler angles of (S99)). -/
def legBε (ε : Errs) (q : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat (-(γE + ε.psi3 q)) (-(βE + ε.psi2 q)) (-(αE + ε.psi1 q))

lemma legAε_eq (g φ : ℝ) (ε : Errs) (q : Fin 2) : legAε g φ ε q = legA g φ * errA ε q := by
  rw [legAε, eulerMat, leg1, legA, errA]

lemma legBε_eq (ε : Errs) (q : Fin 2) : legBε ε q = (errB ε q)ᴴ * legB := by
  rw [legBε, eulerMat, leg2, legB, errB]

/-- **(S100)–(S102) on the two wires**: the error-prone legs around `R_zz(θ)` are `Ũ_ε† · (S32) · U_ε`,
with (S32)'s exact legs. -/
theorem errLegs (g φ θ : ℝ) (ε : Errs) :
    onWire 0 (legBε ε 0) * onWire 1 (legBε ε 1) * rzz θ * onWire 0 (legAε g φ ε 0) *
        onWire 1 (legAε g φ ε 1) =
      (uTilde ε)ᴴ * (onWire 0 legB * onWire 1 legB * rzz θ * onWire 0 (legA g φ) *
        onWire 1 (legA g φ)) * uEps ε := by
  rw [legAε_eq, legAε_eq, legBε_eq, legBε_eq, uEps_eq, uTilde_eq]
  simp only [onWire_mul', conjTranspose_mul, ← onWire_conjTranspose, Matrix.mul_assoc]
  -- move the wire-1 error factor of `Ũ_ε†` to the front, and `U_ε`'s wire-0 factor past the
  -- wire-1 leg
  rw [← Matrix.mul_assoc (onWire (0 : Fin 2) legB) (onWire (1 : Fin 2) (errB ε 1)ᴴ),
    onWire_comm legB (errB ε 1)ᴴ, Matrix.mul_assoc (onWire (1 : Fin 2) (errB ε 1)ᴴ),
    ← Matrix.mul_assoc (onWire (0 : Fin 2) (errB ε 0)ᴴ) (onWire (1 : Fin 2) (errB ε 1)ᴴ),
    onWire_comm (errB ε 0)ᴴ (errB ε 1)ᴴ, Matrix.mul_assoc (onWire (1 : Fin 2) (errB ε 1)ᴴ),
    ← Matrix.mul_assoc (onWire (0 : Fin 2) (errA ε 0)) (onWire (1 : Fin 2) (legA g φ)),
    onWire_comm (errA ε 0) (legA g φ), Matrix.mul_assoc (onWire (1 : Fin 2) (legA g φ))]

/-- The exact legs around `R_zz(−2φ_M)` are the right side of (S32). -/
lemma s32_legs (w μ t : ℝ) (M : ℕ) :
    onWire 0 (rxMat (-αE)) * onWire 0 (rzMat (-βE)) * onWire 0 (rxMat (-γE)) *
        onWire 1 (rxMat (-αE)) * onWire 1 (rzMat (-βE)) * onWire 1 (rxMat (-γE)) *
        rzz (-2 * phiM w t M) *
        onWire 0 (rxMat (2 * gMu w μ * phiM w t M + γE)) * onWire 0 (rzMat βE) *
          onWire 0 (rxMat αE) *
        onWire 1 (rxMat (2 * gMu w μ * phiM w t M + γE)) * onWire 1 (rzMat βE) *
          onWire 1 (rxMat αE) =
      onWire 0 legB * onWire 1 legB * rzz (-2 * phiM w t M) *
        onWire 0 (legA (gMu w μ) (phiM w t M)) * onWire 1 (legA (gMu w μ) (phiM w t M)) := by
  simp only [legA, legB, onWire_mul', Matrix.mul_assoc]

/-- **The realized error-prone step** (S100): given (S32) (item KITAEVMBQC's `MBQCForm`), `Ũ_ε† U_g U_ε`
is the product of the error-prone legs around `R_zz(−2φ_M)`. -/
theorem errStep_eq_legs (hS32 : MBQCForm) (w μ t : ℝ) (M : ℕ) (ε : Errs) :
    errStep w μ t M ε =
      onWire 0 (legBε ε 0) * onWire 1 (legBε ε 1) * rzz (-2 * phiM w t M) *
        onWire 0 (legAε (gMu w μ) (phiM w t M) ε 0) * onWire 1 (legAε (gMu w μ) (phiM w t M) ε 1) := by
  rw [errLegs, errStep, hS32 w μ t M, s32_legs]

end

end QCertBench.ANGLEERROR
