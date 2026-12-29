import QAlgLib.CTMODEL.Compose

/-!
# CTMODEL: the exact pieces of block (b) (proof)

* `cliffordWords_claim`: `S† = S³`, `T† = S³T`, `Z = S²`, `X = HS²H`, `CZ`, `SWAP`, `ω = (SH)³`.
* `permutations_claim`: every permutation of wires is a `T`-free program (transpositions by
  `ctSwap`).
* `toffoliExact_claim`: `ctToffoli` has the operator of item `MCGATE`'s `ncToffoli` (claim
  `MCGATE.Toffoli`), with 7 `T` letters.
* `controlledH_claim`: `A = SHTHS† = e^{iπ/8} R_y(π/4)`, `A Z A† = H`, so
  `(I ⊗ A) CZ (I ⊗ A†) = CH` (issue USYN-12).
* `controlledT_claim`: Toffoli, `T` on the ancilla, Toffoli (issue USYN-12).
-/

namespace QAlgLib.CTMODEL

open Matrix QAlgLib.CIRCUIT
open scoped Kronecker

noncomputable section

/-! ## Letters -/

@[simp] lemma toGate_H : (CTGate.H).toGate = Gate.H := rfl
@[simp] lemma toGate_S : (CTGate.S).toGate = MBU.S := rfl
@[simp] lemma toGate_T : (CTGate.T).toGate = MBU.T := rfl
@[simp] lemma toGate_CNOT : (CTGate.CNOT).toGate = Gate.CNOT := rfl

lemma progOp_ct1 {N : ℕ} (g : CTGate 1) (a : Fin N) :
    progOp (ct1 g a) = embed (AA.wire a) (ctMat 1 g) := by
  show Circuit.eval ctMat [_] = _
  rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

lemma progOp_ct1_gateOp {N : ℕ} (g : CTGate 1) (a : Fin N) :
    progOp (ct1 g a) = MBU.gateOp (MBU.oneC g.toGate a) :=
  rfl

lemma progOp_ctCNOT_gateOp {N : ℕ} (s t : Fin N) :
    progOp (ctCNOT s t) = MBU.gateOp (ARITH.cnotC s t) := by
  unfold ctCNOT ARITH.cnotC
  split_ifs <;> rfl

lemma progOp_ctCNOT {N : ℕ} {s t : Fin N} (h : s ≠ t) :
    progOp (ctCNOT s t) = embed ⟨![s, t], ARITH.injective_vec2 h⟩ Gate.CNOT.mat := by
  rw [ctCNOT, dif_neg h]
  show Circuit.eval ctMat [_] = _
  rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

lemma tCount_ct1 {N : ℕ} (g : CTGate 1) (a : Fin N) :
    tCount (ct1 g a) = if isT g = true then 1 else 0 := by
  simp [tCount, ct1, Circuit.count, List.countP_cons]

lemma tCount_ctCNOT {N : ℕ} (s t : Fin N) : tCount (ctCNOT s t) = 0 := by
  unfold ctCNOT
  split_ifs
  · rfl
  · simp [tCount, Circuit.count, isT]

lemma progOp_H {N : ℕ} (a : Fin N) : progOp (ct1 .H a) = embed (AA.wire a) (op1 hadamardMat) :=
  progOp_ct1 _ _

lemma progOp_S {N : ℕ} (a : Fin N) :
    progOp (ct1 .S a) = embed (AA.wire a) (op1 (phaseMat (Real.pi / 2))) :=
  progOp_ct1 _ _

lemma progOp_T {N : ℕ} (a : Fin N) :
    progOp (ct1 .T a) = embed (AA.wire a) (op1 (phaseMat (Real.pi / 4))) :=
  progOp_ct1 _ _

lemma wire_mul {N : ℕ} (a : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed (AA.wire a) (op1 A) * embed (AA.wire a) (op1 B) = embed (AA.wire a) (op1 (A * B)) := by
  rw [← embed_mul, ← op1_mul]

lemma embed_op1_congr {N : ℕ} (a : Fin N) {A B : Matrix (Fin 2) (Fin 2) ℂ} (h : A = B) :
    embed (AA.wire a) (op1 A) = embed (AA.wire a) (op1 B) := by
  rw [h]

/-! ## Two-by-two matrices -/

lemma phaseMat_mul (a b : ℝ) : phaseMat a * phaseMat b = phaseMat (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phaseMat_add_two_pi (a : ℝ) : phaseMat (a + 2 * Real.pi) = phaseMat a := by
  have h : Complex.exp (((a + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) := by
    have : ((a + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (a : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [phaseMat, h]

lemma phaseMat_congr {a b : ℝ} (h : a = b) : phaseMat a = phaseMat b := by
  rw [h]

lemma phaseMat_periodic {a b : ℝ} (h : a = b + 2 * Real.pi) : phaseMat a = phaseMat b := by
  rw [h, phaseMat_add_two_pi]

/-- `√2` in `ℂ`. -/
local notation "s₂" => ((Real.sqrt 2 : ℝ) : ℂ)

lemma s₂_mul_self : s₂ * s₂ = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma s₂_ne : s₂ ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by norm_num)]
  norm_num

lemma s₂_inv : s₂⁻¹ = s₂ / 2 := by
  field_simp
  rw [sq, s₂_mul_self]

lemma hs2 : s₂ ^ 2 = 2 := by rw [sq, s₂_mul_self]
lemma hs3 : s₂ ^ 3 = 2 * s₂ := by rw [pow_succ, hs2]
lemma hs4 : s₂ ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
lemma hs5 : s₂ ^ 5 = 4 * s₂ := by rw [pow_succ, hs4]
lemma hs6 : s₂ ^ 6 = 8 := by rw [pow_succ, hs5, mul_assoc, s₂_mul_self]; norm_num
lemma I_pow_five : Complex.I ^ 5 = Complex.I := by rw [pow_succ, Complex.I_pow_four, one_mul]
lemma I_pow_six : Complex.I ^ 6 = -1 := by rw [pow_succ, I_pow_five, Complex.I_mul_I]

/-- Normal form for polynomial identities in `√2` and `i`. -/
local macro "close2" : tactic => `(tactic| (ring_nf; simp only [hs2, hs3, hs4, hs5, hs6,
  Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, I_pow_five, I_pow_six]; ring_nf))

lemma exp_half_pi : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  push_cast
  exact Complex.exp_pi_div_two_mul_I

lemma exp_neg_half_pi : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have : (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -((Real.pi / 2 : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

lemma exp_pi' : Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I) = -1 :=
  Complex.exp_pi_mul_I

lemma cos_pi_four : ((Real.cos (Real.pi / 4) : ℝ) : ℂ) = s₂ / 2 := by
  rw [Real.cos_pi_div_four]
  push_cast
  ring

lemma sin_pi_four : ((Real.sin (Real.pi / 4) : ℝ) : ℂ) = s₂ / 2 := by
  rw [Real.sin_pi_div_four]
  push_cast
  ring

lemma exp_quarter_pi :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = s₂ / 2 + s₂ / 2 * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_four, sin_pi_four]

lemma exp_neg_quarter_pi :
    Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = s₂ / 2 - s₂ / 2 * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    cos_pi_four, Complex.ofReal_neg, sin_pi_four]
  ring

lemma ω_eq : ω = s₂ / 2 + s₂ / 2 * Complex.I :=
  exp_quarter_pi

lemma pS : phaseMat (Real.pi / 2) = !![1, 0; 0, Complex.I] := by
  unfold phaseMat; rw [exp_half_pi]

lemma pSdg : phaseMat (-(Real.pi / 2)) = !![1, 0; 0, -Complex.I] := by
  unfold phaseMat; rw [exp_neg_half_pi]

lemma pT : phaseMat (Real.pi / 4) = !![1, 0; 0, s₂ / 2 + s₂ / 2 * Complex.I] := by
  unfold phaseMat; rw [exp_quarter_pi]

lemma pTdg : phaseMat (-(Real.pi / 4)) = !![1, 0; 0, s₂ / 2 - s₂ / 2 * Complex.I] := by
  unfold phaseMat; rw [exp_neg_quarter_pi]

lemma pZ : phaseMat Real.pi = !![1, 0; 0, -1] := by
  unfold phaseMat; rw [exp_pi']

lemma hH : hadamardMat = !![s₂ / 2, s₂ / 2; s₂ / 2, -(s₂ / 2)] := by
  unfold hadamardMat; simp only [s₂_inv]

/-- `H X H = Z`. -/
lemma hXh : hadamardMat * pauliXMat * hadamardMat = phaseMat Real.pi := by
  rw [pZ, hH]
  unfold pauliXMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals close2

/-- `H Z H = X`. -/
lemma hZh : hadamardMat * (phaseMat Real.pi * hadamardMat) = pauliXMat := by
  rw [pZ, hH]
  unfold pauliXMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals close2

/-- `(SH)³ = ω I`. -/
lemma shCubed :
    phaseMat (Real.pi / 2) * hadamardMat * (phaseMat (Real.pi / 2) * hadamardMat *
        (phaseMat (Real.pi / 2) * hadamardMat)) = ω • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pS, hH, ω_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals close2

/-- `e^{iπ/8}`. -/
local notation "E₈" => Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)

lemma E8_sq : E₈ * E₈ = ω := by
  rw [← Complex.exp_add, ω]
  congr 1
  push_cast
  ring

lemma E8_mul_neg : E₈ * Complex.exp (-((Real.pi / 8 : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  ring

lemma E8_cos : E₈ * ((Real.cos (Real.pi / 4 / 2) : ℝ) : ℂ) = (ω + 1) / 2 := by
  rw [show Real.pi / 4 / 2 = Real.pi / 8 by ring, Complex.ofReal_cos, Complex.cos,
    mul_div_assoc', mul_add, E8_sq, E8_mul_neg]

lemma E8_sin : E₈ * ((Real.sin (Real.pi / 4 / 2) : ℝ) : ℂ) = (1 - ω) * Complex.I / 2 := by
  rw [show Real.pi / 4 / 2 = Real.pi / 8 by ring, Complex.ofReal_sin, Complex.sin]
  rw [show E₈ * ((Complex.exp (-((Real.pi / 8 : ℝ) : ℂ) * Complex.I) - E₈) * Complex.I / 2) =
    (E₈ * Complex.exp (-((Real.pi / 8 : ℝ) : ℂ) * Complex.I) - E₈ * E₈) * Complex.I / 2 by ring,
    E8_sq, E8_mul_neg]

lemma ryForm : E₈ • ryMat (Real.pi / 4) =
    !![(ω + 1) / 2, -((1 - ω) * Complex.I / 2); (1 - ω) * Complex.I / 2, (ω + 1) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  · show E₈ * ((Real.cos (Real.pi / 4 / 2) : ℝ) : ℂ) = (ω + 1) / 2
    exact E8_cos
  · show E₈ * -((Real.sin (Real.pi / 4 / 2) : ℝ) : ℂ) = -((1 - ω) * Complex.I / 2)
    rw [mul_neg, E8_sin]
  · show E₈ * ((Real.sin (Real.pi / 4 / 2) : ℝ) : ℂ) = (1 - ω) * Complex.I / 2
    exact E8_sin
  · show E₈ * ((Real.cos (Real.pi / 4 / 2) : ℝ) : ℂ) = (ω + 1) / 2
    exact E8_cos

/-- `A = S H T H S†`. -/
def aMat : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMat (Real.pi / 2) * (hadamardMat * (phaseMat (Real.pi / 4) *
    (hadamardMat * phaseMat (-(Real.pi / 2)))))

/-- `A† = S H T† H S†`. -/
def aDagMat : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMat (Real.pi / 2) * (hadamardMat * (phaseMat (-(Real.pi / 4)) *
    (hadamardMat * phaseMat (-(Real.pi / 2)))))

lemma aMat_eq : aMat = E₈ • ryMat (Real.pi / 4) := by
  rw [ryForm, aMat, pS, pSdg, pT, hH, ω_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals close2

lemma aZa : aMat * phaseMat Real.pi * aDagMat = hadamardMat := by
  rw [aMat, aDagMat, pS, pSdg, pT, pTdg, pZ, hH]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals close2

lemma aMat_mul_aDagMat : aMat * aDagMat = 1 := by
  rw [aMat, aDagMat, pS, pSdg, pT, pTdg, hH]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals close2

lemma aMat_conjTranspose : aMatᴴ = aDagMat := by
  simp only [aMat, aDagMat, conjTranspose_mul, phaseMat_conjTranspose, hadamardMat_conjTranspose,
    neg_neg, Matrix.mul_assoc]

/-! ## One-wire words -/

lemma progOp_ctSdg {N : ℕ} (a : Fin N) :
    progOp (ctSdg a) = embed (AA.wire a) (op1 (phaseMat (-(Real.pi / 2)))) := by
  simp only [ctSdg, progOp_append, progOp_S, wire_mul]
  apply embed_op1_congr
  rw [phaseMat_mul, phaseMat_mul]
  exact phaseMat_periodic (by ring)

lemma progOp_ctTdg {N : ℕ} (a : Fin N) :
    progOp (ctTdg a) = embed (AA.wire a) (op1 (phaseMat (-(Real.pi / 4)))) := by
  simp only [ctTdg, progOp_append, progOp_T, progOp_ctSdg, wire_mul]
  apply embed_op1_congr
  rw [phaseMat_mul]
  exact phaseMat_congr (by ring)

lemma progOp_ctTdg_gateOp {N : ℕ} (a : Fin N) :
    progOp (ctTdg a) = MBU.gateOp (MBU.oneC MBU.Tdg a) := by
  rw [progOp_ctTdg]
  show _ = Circuit.eval (fun k (g : Gate k) => g.mat) [⟨MBU.Tdg, AA.wire a⟩]
  rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

lemma progOp_ctZ {N : ℕ} (a : Fin N) :
    progOp (ctZ a) = embed (AA.wire a) (op1 (phaseMat Real.pi)) := by
  simp only [ctZ, progOp_append, progOp_S, wire_mul]
  apply embed_op1_congr
  rw [phaseMat_mul]
  exact phaseMat_congr (by ring)

lemma progOp_ctX {N : ℕ} (a : Fin N) :
    progOp (ctX a) = embed (AA.wire a) (op1 pauliXMat) := by
  simp only [ctX, progOp_append, progOp_H, progOp_ctZ, wire_mul]
  exact embed_op1_congr a hZh

lemma progOp_ctOmega {N : ℕ} (a : Fin N) : progOp (ctOmega a) = ω • (1 : Op N) := by
  simp only [ctOmega, progOp_append, progOp_H, progOp_S, wire_mul]
  rw [shCubed, AA.op1_smul, op1_one, embed_smul, embed_one]

lemma progOp_ctA {N : ℕ} (t : Fin N) : progOp (ctA t) = embed (AA.wire t) (op1 aMat) := by
  simp only [ctA, progOp_append, progOp_H, progOp_S, progOp_T, progOp_ctSdg, wire_mul]
  apply embed_op1_congr
  simp only [aMat, Matrix.mul_assoc]

lemma progOp_ctAdg {N : ℕ} (t : Fin N) : progOp (ctAdg t) = embed (AA.wire t) (op1 aDagMat) := by
  simp only [ctAdg, progOp_append, progOp_H, progOp_S, progOp_ctTdg, progOp_ctSdg, wire_mul]
  apply embed_op1_congr
  simp only [aDagMat, Matrix.mul_assoc]

/-! ## Two-wire words -/

lemma cnot_mat : (Gate.CNOT.mat : Op 2) = controlled (op1 pauliXMat) :=
  rfl

lemma cz_mat : (MBU.CZ.mat : Op 2) = controlled (op1 (phaseMat Real.pi)) :=
  rfl

lemma ctrlH_mat : ((Gate.ctrl Gate.H).mat : Op 2) = controlled (op1 hadamardMat) :=
  rfl

/-- The second wire of a pair. -/
lemma wire_two {N : ℕ} {c t : Fin N} (h : c ≠ t) (M : Op 1) :
    embed (AA.wire t) M = embed ⟨![c, t], ARITH.injective_vec2 h⟩ (embed (Fin.natAddEmb 1) M) := by
  rw [← AE.embed_trans]
  congr 1
  ext i
  fin_cases i
  rfl

/-- `(I ⊗ A) ctrl(B) (I ⊗ C) = ctrl(ABC)` when `AC = I`. -/
lemma conj_controlled (A B C : Matrix (Fin 2) (Fin 2) ℂ) (hAC : A * C = 1) :
    embed (Fin.natAddEmb 1) (op1 A) * (controlled (op1 B) * embed (Fin.natAddEmb 1) (op1 C)) =
      controlled (op1 (A * B * C)) := by
  rw [(tensor_claim 1 1 1 (op1 A)).2.1, (tensor_claim 1 1 1 (op1 C)).2.1, controlled_eq,
    controlled_eq, reindex_mul_reindex, reindex_mul_reindex]
  congr 1
  simp only [add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← op1_mul, ← op1_mul, ← op1_mul, hAC, op1_one, Matrix.mul_assoc]

lemma progOp_ctCZ {N : ℕ} {c t : Fin N} (h : c ≠ t) :
    progOp (ctCZ c t) = embed ⟨![c, t], ARITH.injective_vec2 h⟩ MBU.CZ.mat := by
  rw [ctCZ, progOp_append, progOp_append, progOp_ctCNOT h, progOp_H, wire_two h, ← embed_mul,
    ← embed_mul, cnot_mat, conj_controlled _ _ _ hadamardMat_mul_self, hXh]
  rfl

lemma progOp_ctCH {N : ℕ} {c t : Fin N} (h : c ≠ t) :
    progOp (ctCH c t) = embed ⟨![c, t], ARITH.injective_vec2 h⟩ (Gate.ctrl Gate.H).mat := by
  rw [ctCH, progOp_append, progOp_append, progOp_ctCZ h, progOp_ctA, progOp_ctAdg, wire_two h,
    wire_two h, ← embed_mul, ← embed_mul, cz_mat, conj_controlled _ _ _ aMat_mul_aDagMat, aZa]
  rfl

/-! ## Permutations of wires -/

lemma op_ext_of_ket {n : ℕ} {A B : Op n} (h : ∀ y, act A (ket y) = act B (ket y)) : A = B := by
  ext x y
  have := congrArg (fun v => v x) (h y)
  simpa [act_ket] using this

lemma act_permOp {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Qubits n) :
    act (permOp σ) (ket y) = ket (y ∘ σ.symm) := by
  ext x
  rw [act_ket, ket_apply]
  rfl

lemma permOp_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : permOp σ * permOp τ = permOp (σ * τ) := by
  apply op_ext_of_ket
  intro y
  rw [act_mul, ContinuousLinearMap.mul_apply, act_permOp, act_permOp, act_permOp]
  rfl

lemma permOp_one {n : ℕ} : permOp (1 : Equiv.Perm (Fin n)) = 1 := by
  apply op_ext_of_ket
  intro y
  rw [act_permOp, act_one]
  rfl

lemma act_ctCNOT {N : ℕ} {s t : Fin N} (h : s ≠ t) (y : Qubits N) :
    act (progOp (ctCNOT s t)) (ket y) = ket (Function.update y t (y t + y s)) := by
  rw [progOp_ctCNOT_gateOp]
  exact ARITH.act_cnotC h y

lemma swap_bits {N : ℕ} {i j : Fin N} (h : i ≠ j) (y : Qubits N) :
    Function.update (Function.update (Function.update y j (y j + y i)) i
        (Function.update y j (y j + y i) i + Function.update y j (y j + y i) j)) j
      (Function.update (Function.update y j (y j + y i)) i
          (Function.update y j (y j + y i) i + Function.update y j (y j + y i) j) j +
        Function.update (Function.update y j (y j + y i)) i
          (Function.update y j (y j + y i) i + Function.update y j (y j + y i) j) i) =
      y ∘ Equiv.swap i j := by
  have hp : ∀ p q : Fin 2, p + (q + p) = q := by decide
  have hq : ∀ p q : Fin 2, q + p + q = p := by decide
  have hr : ∀ p q : Fin 2, q + p + (p + (q + p)) = p := by decide
  funext k
  simp only [Function.update_apply, Function.comp_apply, Equiv.swap_apply_def, if_neg h,
    if_neg (Ne.symm h), if_true]
  by_cases hkj : k = j
  · subst hkj
    simp [Ne.symm h, hq, hr]
  · by_cases hki : k = i
    · subst hki
      simp [h, hp]
    · simp [hkj, hki]

lemma progOp_ctSwap {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    progOp (ctSwap i j) = permOp (Equiv.swap i j) := by
  apply op_ext_of_ket
  intro y
  rw [ctSwap, progOp_append, progOp_append, act_mul, act_mul, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, act_ctCNOT h, act_ctCNOT (Ne.symm h), act_ctCNOT h, act_permOp,
    Equiv.symm_swap, swap_bits h y]

lemma tCount_ctSwap {N : ℕ} (i j : Fin N) : tCount (ctSwap i j) = 0 := by
  simp [ctSwap, tCount_append, tCount_ctCNOT]

/-! ## The claims on Clifford words and permutations -/

theorem cliffordWords_claim : CliffordWords := by
  intro N a
  refine ⟨progOp_ctSdg a, ?_, progOp_ctTdg a, ?_, progOp_ctZ a, ?_, progOp_ctX a, ?_,
    progOp_ctOmega a, ?_, fun b hab => ⟨progOp_ctCZ hab, ?_, progOp_ctSwap hab, tCount_ctSwap a b⟩⟩
  all_goals simp [ctSdg, ctTdg, ctZ, ctX, ctOmega, ctCZ, tCount_append, tCount_ct1, tCount_ctCNOT,
    isT]

theorem permutations_claim : Permutations := by
  intro n σ
  refine ⟨act_permOp σ, ?_⟩
  refine Equiv.Perm.swap_induction_on σ ⟨[], rfl, permOp_one.symm⟩ ?_
  intro f x y hxy ih
  obtain ⟨C, hC, hCf⟩ := ih
  refine ⟨C ++ ctSwap x y, ?_, ?_⟩
  · rw [tCount_append, hC, tCount_ctSwap]
  · rw [progOp_append, hCf, progOp_ctSwap hxy, permOp_mul]

/-! ## Toffoli -/

lemma gateOp_append {N : ℕ} (A B : Circuit Gate N) :
    MBU.gateOp (A ++ B) = MBU.gateOp B * MBU.gateOp A :=
  Circuit.eval_append _ A B

lemma progOp_ctToffoli {N : ℕ} (a b t : Fin N) :
    progOp (ctToffoli a b t) = MBU.gateOp (MCGATE.ncToffoli a b t) := by
  simp only [ctToffoli, MCGATE.ncToffoli, progOp_append, gateOp_append, progOp_ct1_gateOp,
    progOp_ctCNOT_gateOp, progOp_ctTdg_gateOp, toGate_H, toGate_T, toGate_S]

lemma tCount_ctToffoli {N : ℕ} (a b t : Fin N) : tCount (ctToffoli a b t) = 7 := by
  simp [ctToffoli, ctTdg, ctSdg, tCount_append, tCount_ct1, tCount_ctCNOT, isT]

theorem toffoliExact_claim : ToffoliExact := by
  intro N a b t hab hat hbt
  exact ⟨(progOp_ctToffoli a b t).trans (MCGATE.toffoli_claim N a b t hab hat hbt).1,
    tCount_ctToffoli a b t⟩

/-! ## Controlled-`H` -/

theorem controlledH_claim : ControlledH := by
  intro N c t hct
  refine ⟨by rw [progOp_ctA, aMat_eq], ?_, ?_, ?_, progOp_ctCH hct, ?_⟩
  · rw [progOp_ctAdg, progOp_ctA, ← embed_conjTranspose, ← op1_conjTranspose, aMat_conjTranspose]
  all_goals simp [ctA, ctAdg, ctCH, ctCZ, ctTdg, ctSdg, tCount_append, tCount_ct1, tCount_ctCNOT,
    isT]

/-! ## Controlled-`T` -/

lemma act_ctrlT_ket (b c : Fin 2) :
    act (Gate.ctrl MBU.T).mat (ket (Fin.append ![b] ![c])) =
      MBU.pv (Real.pi / 4) (b * c) • ket (Fin.append ![b] ![c]) := by
  rw [← tensor_ket]
  show act (controlled (op1 (phaseMat (Real.pi / 4)))) _ = _
  rw [act_controlled_tensor]
  fin_cases b <;> fin_cases c <;>
    simp [act_one, act_op1_ket, phaseMat, MBU.pv, tensor_smul_right]

lemma act_ctCT_ket (y : Qubits (2 + 1)) :
    act (progOp ctCT) (ket y) = MBU.pv (Real.pi / 4) (y 2 + y 0 * y 1) • ket y := by
  have h01 : (0 : Fin (2 + 1)) ≠ 1 := by decide
  have h02 : (0 : Fin (2 + 1)) ≠ 2 := by decide
  have h12 : (1 : Fin (2 + 1)) ≠ 2 := by decide
  have hp : ∀ p q : Fin 2, p + q + q = p := by decide
  rw [ctCT, progOp_append, progOp_append, act_mul, act_mul, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, progOp_ctToffoli, MCGATE.act_ncToffoli_ket h01 h02 h12,
    progOp_ct1_gateOp, toGate_T, MBU.act_T_wire, map_smul, MCGATE.act_ncToffoli_ket h01 h02 h12]
  simp only [Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12,
    Function.update_idem, hp, Function.update_eq_self]

theorem controlledT_claim : ControlledT := by
  refine ⟨?_, ?_⟩
  · rw [ExactImpl, MCGATE.cleanImpl_iff_J]
    ext z x
    rw [MCGATE.mul_J_apply, MCGATE.J_mul_apply]
    have hx : x = Fin.append ![x 0] ![x 1] := by
      funext i
      fin_cases i <;> rfl
    have h2 : Fin.append x (0 : Qubits 1) 2 = 0 := Fin.append_right x 0 0
    have h0 : Fin.append x (0 : Qubits 1) 0 = x 0 := Fin.append_left x 0 0
    have h1 : Fin.append x (0 : Qubits 1) 1 = x 1 := Fin.append_left x 0 1
    have hP : progOp ctCT z (Fin.append x 0) =
        MBU.pv (Real.pi / 4) (x 0 * x 1) * (if z = Fin.append x 0 then 1 else 0) := by
      have := congrArg (fun v => v z) (act_ctCT_ket (Fin.append x 0))
      simp only [act_ket, PiLp.smul_apply, smul_eq_mul, ket_apply, h0, h1, h2, zero_add] at this
      exact this
    have hU : (Gate.ctrl MBU.T).mat (EXACTUNIV.dataOf z) x =
        MBU.pv (Real.pi / 4) (x 0 * x 1) * (if EXACTUNIV.dataOf z = x then 1 else 0) := by
      have := congrArg (fun v => v (EXACTUNIV.dataOf z)) (act_ctrlT_ket (x 0) (x 1))
      rw [← hx] at this
      simp only [act_ket, PiLp.smul_apply, smul_eq_mul, ket_apply] at this
      exact this
    show progOp ctCT z (Fin.append x 0) = _
    rw [hP, hU]
    by_cases hz : z = Fin.append x 0
    · have := (EXACTUNIV.append_ext_iff z x).1 hz
      rw [if_pos hz, if_pos this.2, if_pos this.1]
    · rw [if_neg hz, mul_zero]
      split_ifs with h3 h4
      · exact absurd ((EXACTUNIV.append_ext_iff z x).2 ⟨h4, h3⟩) hz
      · rw [mul_zero]
      · rfl
  · simp [ctCT, tCount_append, tCount_ctToffoli, tCount_ct1, isT]

end

end QAlgLib.CTMODEL
