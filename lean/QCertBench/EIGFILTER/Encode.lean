import QCertBench.EIGFILTER.Subst
import QCertBench.QEVT.Program

/-!
# EIGFILTER: Figure A1, the encoding of `H̃ = (H − λI)/(α + |λ|)` (LT20 App. A, p. 26)

Figure A1 for `c = −λ`: `Q = R_y(θ)` with `cos(θ/2) = √(|λ|/(α + |λ|))`, `sin(θ/2) = √(α/(α + |λ|))` (the
source's `Q = (α + |c|)^{−1/2} [[√|c|, −√α], [√α, √|c|]]`), the phase gate `R_{−arg c}`, controlled `U_H`,
and `Q† = R_y(−θ)`. On `|0⟩ ⊗ w` it gives `⟨0| ⊗ ⟨w'|·|0⟩ ⊗ w = cos²(θ/2)⟨w'|w⟩ + sin²(θ/2)e^{iφ}⟨w'|U_H|w⟩`
(`inner_figA1`), so its block over the `1 + m` ancillas is
`|λ|/(α + |λ|)·I + σα/(α + |λ|)·H/α = σH̃`, `σ = e^{−i arg(−λ)} = ±1` (`encV_isBlockEncoding`): the source's
`e^{−iθ}(A + cI)/(α + |c|)` (issue EIGFILTER-1 on the sign). `figA1inv` is the same circuit reversed with
adjoint gates and controlled `U_H†`; its operator is the adjoint (`eval_figA1inv`).
-/

namespace QCertBench.EIGFILTER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QEVT (ketZ inner_ket_act)
open scoped InnerProductSpace Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {m s : ℕ}

/-- Figure A1's ancilla wire `0` of `1 + (m + s)` qubits. -/
def wq (m s : ℕ) : Fin 1 ↪ Fin (1 + (m + s)) :=
  Fin.castAddEmb (m + s)

/-- **Figure A1**: `Q = R_y(θ)`, the phase gate `R_φ`, controlled `U_H`, `Q† = R_y(−θ)`, in time order. -/
def figA1 (θ φ : ℝ) : Circuit (Sym m s) (1 + (m + s)) :=
  [⟨Sym.gate (Gate.Ry θ), wq m s⟩, ⟨Sym.gate (Gate.phase φ), wq m s⟩,
    ⟨Sym.cU, Function.Embedding.refl _⟩, ⟨Sym.gate (Gate.Ry (-θ)), wq m s⟩]

/-- Figure A1 reversed, with adjoint gates and controlled `U_H†`. -/
def figA1inv (θ φ : ℝ) : Circuit (Sym m s) (1 + (m + s)) :=
  [⟨Sym.gate (Gate.Ry θ), wq m s⟩, ⟨Sym.cUdag, Function.Embedding.refl _⟩,
    ⟨Sym.gate (Gate.phase (-φ)), wq m s⟩, ⟨Sym.gate (Gate.Ry (-θ)), wq m s⟩]

theorem eval_figA1 (U : Op (m + s)) (θ φ : ℝ) :
    Circuit.eval (Sym.mat U) (figA1 θ φ) =
      embed (wq m s) (Gate.Ry (-θ)).mat * controlled U * embed (wq m s) (Gate.phase φ).mat *
        embed (wq m s) (Gate.Ry θ).mat := by
  simp only [figA1, Circuit.eval_cons, Circuit.eval_nil, Instr.eval, Sym.mat, embed_refl, one_mul]

theorem eval_figA1inv' (U : Op (m + s)) (θ φ : ℝ) :
    Circuit.eval (Sym.mat U) (figA1inv θ φ) =
      embed (wq m s) (Gate.Ry (-θ)).mat * embed (wq m s) (Gate.phase (-φ)).mat * controlled Uᴴ *
        embed (wq m s) (Gate.Ry θ).mat := by
  simp only [figA1inv, Circuit.eval_cons, Circuit.eval_nil, Instr.eval, Sym.mat, embed_refl, one_mul]

theorem gate_conjTranspose {k : ℕ} (g : Gate k) : g.matᴴ = g.adjoint.mat :=
  ((gates_unitary k g).2).symm

/-- The reversed circuit computes the adjoint. -/
theorem eval_figA1inv (U : Op (m + s)) (θ φ : ℝ) :
    Circuit.eval (Sym.mat U) (figA1inv θ φ) = (Circuit.eval (Sym.mat U) (figA1 θ φ))ᴴ := by
  have h1 : (Gate.Ry θ).matᴴ = (Gate.Ry (-θ)).mat := gate_conjTranspose _
  have h2 : (Gate.Ry (-θ)).matᴴ = (Gate.Ry θ).mat := by
    rw [gate_conjTranspose]
    show (Gate.Ry (- -θ)).mat = _
    rw [neg_neg]
  have h3 : (Gate.phase φ).matᴴ = (Gate.phase (-φ)).mat := gate_conjTranspose _
  rw [eval_figA1inv', eval_figA1, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    ← embed_conjTranspose, ← embed_conjTranspose, ← embed_conjTranspose, controlled_conjTranspose, h1, h2, h3]
  simp only [mul_assoc]

/-- The symbols are unitary when the oracle is. -/
theorem sym_unitary {U : Op (m + s)} (hU : U ∈ unitaryGroup (Qubits (m + s)) ℂ) :
    ∀ (k : ℕ) (g : Sym m s k), Sym.mat U k g ∈ unitaryGroup (Qubits k) ℂ
  | _, .U => hU
  | _, .Udag => by
    show Uᴴ ∈ _
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  | _, .cU => controlled_mem_unitaryGroup hU
  | _, .cUdag => by
    refine controlled_mem_unitaryGroup ?_
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  | _, .cPi => QSVT.cNot_mem_unitaryGroup QEVT.isProjOp_zeroProj
  | _, .gate g => (gates_unitary 1 g).1
  | _, .rz φ => QEVT.rzM_mem_unitaryGroup φ

/-! ### The action of Figure A1 -/

/-- A one-qubit matrix on wire `0`, on `|c⟩ ⊗ w`. -/
theorem act_wq_op1 (M : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2) (w : State (m + s)) :
    act (embed (wq m s) (op1 M)) (tensor (ket ![c]) w) =
      M 0 c • tensor (ket ![0]) w + M 1 c • tensor (ket ![1]) w := by
  rw [wq, act_first, act_op1_ket, tensor_add_left, tensor_smul_left, tensor_smul_left]

theorem inner_ket_ket {n : ℕ} (z z' : Qubits n) : ⟪(ket z : State n), ket z'⟫_ℂ = (1 : Op n) z z' := by
  have h := inner_ket_act (1 : Op n) z z'
  simpa [act_one] using h

theorem inner_ket_ket1 (a b : Fin 2) :
    ⟪(ket ![a] : State 1), ket ![b]⟫_ℂ = if a = b then 1 else 0 := by
  rw [inner_ket_ket, one_apply]
  by_cases h : a = b
  · subst h
    simp
  · have : ¬ (![a] = ![b]) := fun e => h (by simpa using e)
    simp [h, this]

theorem act_mul_apply {n : ℕ} (A B : Op n) (v : State n) : act (A * B) v = act A (act B v) := by
  rw [act_mul]
  rfl

/-- **Figure A1 on `|0⟩ ⊗ w`.** -/
theorem inner_figA1 (U : Op (m + s)) (θ φ : ℝ) (w w' : State (m + s)) :
    ⟪tensor (ket ![0]) w', act (Circuit.eval (Sym.mat U) (figA1 θ φ)) (tensor (ket ![0]) w)⟫_ℂ =
      ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) * ⟪w', w⟫_ℂ +
        ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * ⟪w', act U w⟫_ℂ := by
  rw [eval_figA1]
  simp only [act_mul_apply, Gate.mat, act_wq_op1, map_add, map_smul,
    act_controlled_tensor, pow_zero, act_one, Fin.val_zero, Fin.val_one, pow_one, inner_add_right,
    inner_smul_right, QUBITIZATION.inner_tensor, inner_ket_ket1]
  simp [ryMat, phaseMat, neg_div, Real.cos_neg, Real.sin_neg]
  ring

/-! ### The encoding -/

/-- Figure A1's operator on `(1 + m) + s` qubits. -/
def encV (U : Op (m + s)) (θ φ : ℝ) : Op (1 + m + s) :=
  embed (assocEmb 1 m s) (Circuit.eval (Sym.mat U) (figA1 θ φ))

theorem inner_ketZ (y y' : Qubits s) :
    ⟪(ketZ y : State (m + s)), ketZ y'⟫_ℂ = (1 : Op s) y y' := by
  rw [ketZ, ketZ, inner_ket_ket, one_apply, one_apply]
  simp only [append_zero_inj]

theorem block_encV (U : Op (m + s)) (θ φ : ℝ) :
    block (encV U θ φ) = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • (1 : Op s) +
      (((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (φ * Complex.I)) • block U := by
  ext y y'
  rw [encV, block_embed_assoc, zero_qubits_one, inner_figA1, inner_ketZ, ketZ, ketZ, inner_ket_act,
    ← block_apply U y y']
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-! ### The angles -/

/-- `θ` with `cos(θ/2) = √(|λ|/(α + |λ|))`. -/
def thetaA (α lam : ℝ) : ℝ :=
  2 * Real.arccos (√(|lam| / (α + |lam|)))

/-- `−arg(c)` for `c = −λ`: the angle of Figure A1's `R_{−θ}`. -/
def phiA (lam : ℝ) : ℝ :=
  -Complex.arg ((-lam : ℝ) : ℂ)

/-- `σ = e^{−i arg(−λ)}`: `−1` for `λ > 0`, `1` otherwise. -/
def sgn (lam : ℝ) : ℝ :=
  if 0 < lam then -1 else 1

theorem cos_sq_thetaA {α lam : ℝ} (hα : 0 < α) :
    Real.cos (thetaA α lam / 2) ^ 2 = |lam| / (α + |lam|) := by
  have hpos : 0 < α + |lam| := by positivity
  have h0 : 0 ≤ |lam| / (α + |lam|) := by positivity
  have h1 : |lam| / (α + |lam|) ≤ 1 := by rw [div_le_one hpos]; linarith
  have ht1 : √(|lam| / (α + |lam|)) ≤ 1 := Real.sqrt_le_one.mpr h1
  rw [thetaA, mul_div_cancel_left₀ _ two_ne_zero,
    Real.cos_arccos (by linarith [Real.sqrt_nonneg (|lam| / (α + |lam|))]) ht1, Real.sq_sqrt h0]

theorem sin_sq_thetaA {α lam : ℝ} (hα : 0 < α) :
    Real.sin (thetaA α lam / 2) ^ 2 = α / (α + |lam|) := by
  have hpos : 0 < α + |lam| := by positivity
  have hs := Real.sin_sq_add_cos_sq (thetaA α lam / 2)
  rw [cos_sq_thetaA hα] at hs
  have : α / (α + |lam|) = 1 - |lam| / (α + |lam|) := by field_simp; ring
  rw [this]
  linarith

theorem exp_phiA (lam : ℝ) : Complex.exp (phiA lam * Complex.I) = (sgn lam : ℂ) := by
  unfold phiA sgn
  split_ifs with h
  · rw [Complex.arg_ofReal_of_neg (by linarith)]
    rw [show ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  · rw [Complex.arg_ofReal_of_nonneg (by linarith)]
    simp

/-- **Figure A1 is a `(1, 1 + m, 0)`-block-encoding of `σH̃`**, `σ = ±1`. -/
theorem encV_isBlockEncoding {α lam : ℝ} {H : Op s} {U : Op (m + s)} (hα : 0 < α)
    (hBE : IsBlockEncoding α m 0 H U) :
    IsBlockEncoding 1 (1 + m) 0 (((sgn lam : ℝ) : ℂ) • shifted H α lam)
      (encV U (thetaA α lam) (phiA lam)) := by
  obtain ⟨hU, -, -, hn⟩ := hBE
  have hH : H = (α : ℂ) • block U := sub_eq_zero.1 (norm_le_zero_iff.1 hn)
  refine ⟨embed_mem_unitaryGroup _ (Circuit.eval_mem_unitaryGroup _ (sym_unitary hU) _), one_pos, le_rfl, ?_⟩
  rw [block_encV, cos_sq_thetaA hα, sin_sq_thetaA hα, exp_phiA, shifted, hH, Complex.ofReal_one, one_smul]
  set B := block U
  have hpos : 0 < α + |lam| := by positivity
  have key : ((sgn lam : ℝ) : ℂ) • ((((α + |lam|)⁻¹ : ℝ) : ℂ) • ((α : ℂ) • B - (lam : ℂ) • (1 : Op s))) =
      ((|lam| / (α + |lam|) : ℝ) : ℂ) • (1 : Op s) +
        (((α / (α + |lam|) : ℝ) : ℂ) * ((sgn lam : ℝ) : ℂ)) • B := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    unfold sgn
    split_ifs with h
    · have hne : (α : ℂ) + lam ≠ 0 := by exact_mod_cast (show α + lam ≠ 0 by linarith)
      rw [abs_of_pos h]
      push_cast
      field_simp
      ring
    · have hne : (α : ℂ) - lam ≠ 0 := by exact_mod_cast (show α - lam ≠ 0 by linarith)
      rw [abs_of_nonpos (not_lt.1 h)]
      push_cast
      rw [← sub_eq_add_neg]
      field_simp
      ring
  rw [key, sub_self, norm_zero]

end

end QCertBench.EIGFILTER
