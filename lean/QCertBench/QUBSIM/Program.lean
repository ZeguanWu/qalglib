import QCertBench.QUBSIM.Statement
import QCertBench.QUBITIZATION.Construction
import QCertBench.QSP.Block
import QCertBench.AE.Program

/-!
# QUBSIM: the program (`ITEM.md`, D2)

* `controlled_embed`, `controlled_conj`: a control passes to the wires of a gate, and past `P X Q`
  with `P Q = I` only `X` needs it.
* `cA`, `cR`: controlled-`(ŜÛ')` and controlled-`(2|G'⟩⟨G'| − I)`. With `ŜÛ' = (c-Û) X (c-Û†)` and
  `2|G'⟩⟨G'| − I = Ĝ' Z₀ Ĝ'†`, these call `Ĝ`, `Ĝ†`, controlled-`Û`, controlled-`Û†` once each, with no
  doubly controlled `Û` and no controlled-`Ĝ`.
* `stepF`, `stepI`: item `QSP`'s steps for the box `iŴ`; `eval_coreProg` matches them with
  `QSP.qspProgram`.
* `simProg`: state preparation, the steps, and the inverse of the state preparation.
* `calls_simProg`, `queries_simProg`: the counts, from the program.
-/

namespace QCertBench.QUBSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query QCertBench.QUBITIZATION
open scoped Kronecker InnerProductSpace

noncomputable section

variable {a s : ℕ}

/-! ## A control on the wires of a gate -/

/-- The wires of a gate on `n` qubits, with a control added on wire `0` in front. -/
def liftW {j n : ℕ} (w : Fin j ↪ Fin n) : Fin (1 + j) ↪ Fin (1 + n) where
  toFun := Fin.append (fun _ : Fin 1 => Fin.castAdd n 0) (fun i => Fin.natAdd 1 (w i))
  inj' := by
    intro x y
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) y <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro h
    · rw [Subsingleton.elim i i']
    · exact absurd (congrArg Fin.val h) (by simp; omega)
    · exact absurd (congrArg Fin.val h) (by simp)
    · have h2 : (w i : ℕ) = w i' := by simpa [Nat.add_left_cancel_iff] using congrArg Fin.val h
      rw [w.injective (Fin.ext h2)]

lemma liftW_left {j n : ℕ} (w : Fin j ↪ Fin n) (i : Fin 1) :
    liftW w (Fin.castAdd j i) = Fin.castAdd n 0 :=
  by
  show (Fin.append (fun _ : Fin 1 => Fin.castAdd n 0) (fun i => Fin.natAdd 1 (w i)))
    (Fin.castAdd j i) = _
  rw [Fin.append_left]

lemma liftW_right {j n : ℕ} (w : Fin j ↪ Fin n) (i : Fin j) :
    liftW w (Fin.natAdd 1 i) = Fin.natAdd 1 (w i) :=
  by
  show (Fin.append (fun _ : Fin 1 => Fin.castAdd n 0) (fun i => Fin.natAdd 1 (w i)))
    (Fin.natAdd 1 i) = _
  rw [Fin.append_right]

/-- The entries of a controlled operator. -/
lemma controlled_apply {n : ℕ} (W : Op n) (x y : Qubits (1 + n)) :
    controlled W x y =
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) (x (Fin.castAdd n 0)) (y (Fin.castAdd n 0)) *
          (1 : Op n) (fun j => x (Fin.natAdd 1 j)) (fun j => y (Fin.natAdd 1 j)) +
        (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) (x (Fin.castAdd n 0)) (y (Fin.castAdd n 0)) *
          W (fun j => x (Fin.natAdd 1 j)) (fun j => y (Fin.natAdd 1 j)) := by
  rw [QSP.controlled_eq_anc, Matrix.add_apply, QSP.anc_apply, QSP.anc_apply]
  rfl

/-- **A control passes to the wires of a gate.** -/
theorem controlled_embed {j n : ℕ} (w : Fin j ↪ Fin n) (U : Op j) :
    controlled (embed w U) = embed (liftW w) (controlled U) := by
  ext x y
  set x' : Qubits n := fun i => x (Fin.natAdd 1 i) with hx'
  set y' : Qubits n := fun i => y (Fin.natAdd 1 i) with hy'
  have hA : Agree (liftW w) x y ↔ Agree w x' y' := by
    constructor
    · intro h i hi
      refine h (Fin.natAdd 1 i) fun i' => ?_
      refine Fin.addCases (fun c => ?_) (fun c => ?_) i'
      · rw [liftW_left]
        intro h'
        exact absurd (congrArg Fin.val h') (by simp; omega)
      · rw [liftW_right]
        intro h'
        have h2 : (w c : ℕ) = i := by simpa using congrArg Fin.val h'
        exact hi c (Fin.ext h2)
    · intro h i hi
      refine Fin.addCases (fun c => ?_) (fun c => ?_) i (motive := fun i =>
        (∀ i', liftW w i' ≠ i) → x i = y i) hi
      · intro hi'
        refine absurd ?_ (hi' (Fin.castAdd j 0))
        rw [liftW_left, Subsingleton.elim c 0]
      · intro hi'
        refine h c fun c' h' => hi' (Fin.natAdd 1 c') ?_
        rw [liftW_right, h']
  have hL : ∀ z : Qubits (1 + n), (z ∘ liftW w) (Fin.castAdd j 0) = z (Fin.castAdd n 0) := by
    intro z
    simp only [Function.comp_apply, liftW_left]
  have hR : ∀ z : Qubits (1 + n), (fun i => (z ∘ liftW w) (Fin.natAdd 1 i)) =
      (fun i => z (Fin.natAdd 1 i)) ∘ w := by
    intro z
    funext i
    simp only [Function.comp_apply, liftW_right]
  rw [controlled_apply, embed_apply (liftW w)]
  by_cases h : Agree (liftW w) x y
  · have h' := hA.1 h
    rw [ite_eq_left h, controlled_apply, hL, hL, hR, hR, embed_apply, ite_eq_left h']
    congr 2
    show (1 : Op n) x' y' = (1 : Op j) (x' ∘ w) (y' ∘ w)
    by_cases he : x' = y'
    · rw [he, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne he, Matrix.one_apply_ne fun hc => he (eq_of_agree_of_comp_eq h' hc)]
  · have h' : ¬ Agree w x' y' := fun hc => h (hA.2 hc)
    rw [ite_eq_right h, embed_apply, ite_eq_right h', mul_zero, add_zero]
    have hne : x' ≠ y' := by
      rintro he
      exact h' (he ▸ Agree.refl w x')
    rw [Matrix.one_apply_ne hne, mul_zero]

/-- `I ⊗ B` as `QSP.anc`. -/
lemma embed_natAdd_eq_anc {k : ℕ} (B : Op k) : embed (Fin.natAddEmb 1) B = QSP.anc 1 B := by
  rw [embed_natAddEmb, QSP.anc, op1_one]

/-- **Only the middle factor needs the control**, when the outer factors multiply to `I`. -/
theorem controlled_conj {k : ℕ} {P Q : Op k} (h : P * Q = 1) (X : Op k) :
    controlled (P * X * Q) =
      embed (Fin.natAddEmb 1) P * controlled X * embed (Fin.natAddEmb 1) Q := by
  rw [embed_natAdd_eq_anc, embed_natAdd_eq_anc, QSP.controlled_eq_anc, QSP.controlled_eq_anc]
  simp only [Matrix.mul_add, Matrix.add_mul, QSP.anc_mul, Matrix.one_mul, Matrix.mul_one, h]

/-- A scalar `e^{iφ}` on `W` is a phase gate on the control. -/
theorem controlled_phase_smul {k : ℕ} (φ : ℝ) (W : Op k) :
    controlled (Complex.exp ((φ : ℂ) * Complex.I) • W) =
      QSP.anc (phaseMat φ) 1 * controlled W := by
  have h0 : phaseMat φ * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseMat, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : phaseMat φ * !![0, 0; 0, 1] =
      Complex.exp ((φ : ℂ) * Complex.I) • (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseMat, Matrix.mul_apply, Fin.sum_univ_two]
  rw [QSP.controlled_eq_anc, QSP.controlled_eq_anc, Matrix.mul_add, QSP.anc_mul, QSP.anc_mul, h0, h1,
    Matrix.one_mul, Matrix.one_mul, QSP.anc_smul_left, QSP.anc_smul_right]

/-! ## The operators -/

section Ops

variable (G : Op a) (U : Op (a + s))

/-- `ŜÛ'`. -/
def opA : Op (1 + a + s) :=
  onAnc s (sPrime a) * uPrime U

/-- `2|G'⟩⟨G'| − I`, for `|G'⟩ = |+⟩Ĝ|0⟩`. -/
def opR : Op (1 + a + s) :=
  onAnc s (reflG (gPrime (act G (ket 0))))

/-- `Ŵ = (2|G'⟩⟨G'| − I)ŜÛ'`. -/
lemma iterate_eq : iterate (gPrime (act G (ket 0))) (sPrime a) (uPrime U) = opR (s := s) G * opA U := by
  rw [iterate, opR, opA, Matrix.mul_assoc]

/-- `ŜÛ' = (c-Û) X (c-Û†)` before the regrouping. -/
lemma X_uCore {k : ℕ} (W : Op k) :
    onAnc k Gate.X.mat * uCore W = controlled W * onAnc k Gate.X.mat * controlled Wᴴ := by
  refine op_ext_flag fun b v => ?_
  rw [AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, act_uCore, act_flagX,
    act_controlled_tensor, act_flagX, act_controlled_tensor]
  fin_cases b <;> simp [act_one_apply]

lemma opA_eq : opA U = embed (regroup a s) (controlled U) * embed (flagW a s) Gate.X.mat *
    embed (regroup a s) (controlled Uᴴ) := by
  rw [opA, onAnc_sPrime, uPrime_eq, embed_flagW', ← embed_mul, ← embed_mul, ← embed_mul, X_uCore]

lemma ctrl_mul_ctrl (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    embed (regroup a s) (controlled U) * embed (regroup a s) (controlled Uᴴ) = 1 := by
  have h : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hU
  rw [← embed_mul, controlled_mul, h, controlled_one, embed_one]

lemma X_conjTranspose : (Gate.X.mat : Op 1)ᴴ = Gate.X.mat := by
  show (op1 pauliXMat)ᴴ = op1 pauliXMat
  rw [← op1_conjTranspose, pauliXMat_conjTranspose]

lemma opA_conjTranspose : (opA U)ᴴ = opA U := by
  rw [opA_eq, conjTranspose_mul, conjTranspose_mul, ← embed_conjTranspose, ← embed_conjTranspose,
    ← embed_conjTranspose, controlled_conjTranspose, controlled_conjTranspose,
    conjTranspose_conjTranspose, X_conjTranspose, Matrix.mul_assoc]

lemma opR_conjTranspose : (opR (s := s) G)ᴴ = opR G :=
  onAnc_reflG_conjTranspose _

/-- `Ĝ' = H ⊗ Ĝ` on the `1 + a` ancilla qubits. -/
def gPrep (G : Op a) : Op (1 + a) :=
  embed (Fin.natAddEmb 1) G * onAnc a Gate.H.mat

lemma gPrep_mem (hG : G ∈ unitaryGroup (Qubits a) ℂ) : gPrep G ∈ unitaryGroup (Qubits (1 + a)) ℂ :=
  mul_mem (embed_mem_unitaryGroup _ hG) (embed_mem_unitaryGroup _ hadamard_mem)

lemma opR_eq (hG : G ∈ unitaryGroup (Qubits a) ℂ) :
    opR (s := s) G = onAnc s (gPrep G) * onAnc s ((2 : ℂ) • proj 0 - 1) * onAnc s (gPrep G)ᴴ := by
  rw [opR, ← act_gPrep_ket_zero, ← gPrep, ← conj_refl0 (gPrep_mem G hG), onAnc_mul, onAnc_mul]

lemma gPrep_mul_conjTranspose (hG : G ∈ unitaryGroup (Qubits a) ℂ) :
    onAnc s (gPrep G) * onAnc s (gPrep G)ᴴ = 1 := by
  have h : gPrep G * (gPrep G)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 (gPrep_mem G hG)
  rw [← onAnc_mul, h, onAnc_one]

end Ops

/-! ## Wires and instructions -/

/-- The program on the ancilla `b` (wire `0`) and the `1 + a + s` wires of `Ŵ`. -/
abbrev SimProg (a s : ℕ) : Type :=
  Program Box (size a s) access (1 + (1 + a + s))

/-- The wires of `Ŵ`, behind `b`. -/
abbrev inW (a s : ℕ) : Fin (1 + a + s) ↪ Fin (1 + (1 + a + s)) :=
  Fin.natAddEmb 1

/-- **Controlled-`(ŜÛ')`**, in time order: controlled-`Û†` (control on the flag), a CNOT from `b` to
the flag, controlled-`Û` (control on the flag). -/
def cA (a s : ℕ) : SimProg a s :=
  [⟨Sum.inr ⟨.U, BoxSym.ctrlInv rfl rfl⟩, (regroup a s).trans (inW a s)⟩,
    ⟨Sum.inl (Gate.ctrl Gate.X), liftW (flagW a s)⟩,
    ⟨Sum.inr ⟨.U, BoxSym.ctrl rfl⟩, (regroup a s).trans (inW a s)⟩]

/-- **Controlled-`(2|G'⟩⟨G'| − I)`**, in time order: `Ĝ†`, `H` on the flag, item `AE`'s controlled
`2|0⟩⟨0| − I` from `b` to the `1 + a` ancilla wires, `H` on the flag, `Ĝ`. -/
def cR (a s : ℕ) : SimProg a s :=
  [⟨Sum.inr ⟨.G, BoxSym.inv rfl⟩, (ancW a s).trans (inW a s)⟩,
    ⟨Sum.inl Gate.H, (flagW a s).trans (inW a s)⟩] ++
  Program.ofCircuit (Circuit.mapWires (liftW (Fin.castAddEmb s)) (AE.ctrlZeroRefl (1 + a))) ++
  [⟨Sum.inl Gate.H, (flagW a s).trans (inW a s)⟩,
    ⟨Sum.inr ⟨.G, BoxSym.fwd⟩, (ancW a s).trans (inW a s)⟩]

lemma eval_cA (G : Op a) {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    Program.eval (boxes G U) (cA a s) = controlled (opA U) := by
  have e : Program.eval (boxes G U) (cA a s) =
      1 * embed ((regroup a s).trans (inW a s)) (controlled U) *
        embed (liftW (flagW a s)) (controlled Gate.X.mat) *
        embed ((regroup a s).trans (inW a s)) (controlled Uᴴ) := rfl
  have hU' : embed (regroup a s) (controlled U) * embed (regroup a s) (controlled Uᴴ) = 1 :=
    ctrl_mul_ctrl U hU
  rw [e, Matrix.one_mul, embed_trans, embed_trans, ← controlled_embed, opA_eq, controlled_conj hU']

lemma eval_cR {G : Op a} (hG : G ∈ unitaryGroup (Qubits a) ℂ) (U : Op (a + s)) :
    Program.eval (boxes G U) (cR a s) = controlled (opR (s := s) G) := by
  have hC : Program.eval (boxes G U) (Program.ofCircuit (Circuit.mapWires (liftW (Fin.castAddEmb s))
      (AE.ctrlZeroRefl (1 + a))) : SimProg a s) =
      controlled (onAnc s ((2 : ℂ) • proj 0 - 1)) := by
    rw [AA.Program.eval_ofCircuit, AE.eval_mapWires, AE.eval_ctrlZeroRefl, ← controlled_embed]
    rfl
  have e1 : Program.eval (boxes G U) ([⟨Sum.inl Gate.H, (flagW a s).trans (inW a s)⟩,
      ⟨Sum.inr ⟨.G, BoxSym.fwd⟩, (ancW a s).trans (inW a s)⟩] : SimProg a s) =
      1 * embed ((ancW a s).trans (inW a s)) G * embed ((flagW a s).trans (inW a s)) Gate.H.mat := rfl
  have e2 : Program.eval (boxes G U) ([⟨Sum.inr ⟨.G, BoxSym.inv rfl⟩, (ancW a s).trans (inW a s)⟩,
      ⟨Sum.inl Gate.H, (flagW a s).trans (inW a s)⟩] : SimProg a s) =
      1 * embed ((flagW a s).trans (inW a s)) Gate.H.mat *
        embed ((ancW a s).trans (inW a s)) Gᴴ := rfl
  have hP : embed ((ancW a s).trans (inW a s)) G * embed ((flagW a s).trans (inW a s)) Gate.H.mat =
      embed (inW a s) (onAnc s (gPrep G)) := by
    rw [embed_trans, embed_trans, embed_ancW, embed_flagW, ← embed_mul, ← onAnc_mul]
    rfl
  have hQ : embed ((flagW a s).trans (inW a s)) Gate.H.mat * embed ((ancW a s).trans (inW a s)) Gᴴ =
      embed (inW a s) (onAnc s (gPrep G)ᴴ) := by
    rw [embed_trans, embed_trans, embed_ancW, embed_flagW, ← embed_mul, ← onAnc_mul, gPrep,
      conjTranspose_mul, hadamard_onAnc_conjTranspose, embed_conjTranspose]
  rw [cR, AA.Program.eval_append, AA.Program.eval_append, hC, e1, e2, Matrix.one_mul, Matrix.one_mul,
    hP, hQ, opR_eq G hG, controlled_conj (gPrep_mul_conjTranspose G hG), Matrix.mul_assoc]

/-! ## The steps of `QSP` for the box `iŴ` -/

/-- A gate on `b`. -/
def onB (g : Gate 1) : Instr (QSym Box (size a s) access) (1 + (1 + a + s)) :=
  ⟨Sum.inl g, QSP.ancWire (1 + a + s)⟩

/-- `QSP.stepFwd` for `iŴ`: `R_{−φ}`, `H`, controlled-`(iŴ)`, `H`, `R_φ`. -/
def stepF (a s : ℕ) (φ : ℝ) : SimProg a s :=
  [onB (Gate.phase (-φ)), onB Gate.H] ++ cA a s ++ cR a s ++
    [onB (Gate.phase (Real.pi / 2)), onB Gate.H, onB (Gate.phase φ)]

/-- `QSP.stepInv` for `iŴ`: `R_{−φ−π}`, `H`, controlled-`(iŴ)†`, `H`, `R_{φ+π}`. -/
def stepI (a s : ℕ) (φ : ℝ) : SimProg a s :=
  [onB (Gate.phase (-(φ + Real.pi))), onB Gate.H] ++ cR a s ++ cA a s ++
    [onB (Gate.phase (-(Real.pi / 2))), onB Gate.H, onB (Gate.phase (φ + Real.pi))]

/-- The program of `QSP.qspProgram` for the box `iŴ`. -/
def coreProg (a s : ℕ) {N : ℕ} (φ : Fin N → ℝ) : SimProg a s :=
  (List.finRange N).flatMap fun j : Fin N =>
    if Even (j : ℕ) then stepF a s (φ j) else stepI a s (φ j)

section Eval

variable {G : Op a} {U : Op (a + s)}

/-- `iŴ`, with `Ŵ = (2|G'⟩⟨G'| − I)ŜÛ'`. -/
def opV (G : Op a) (U : Op (a + s)) : Op (1 + a + s) :=
  Complex.I • (opR (s := s) G * opA U)

lemma exp_pi_div_two : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma exp_neg_pi_div_two : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma opV_conjTranspose : (opV G U)ᴴ = (-Complex.I) • (opA U * opR (s := s) G) := by
  rw [opV, conjTranspose_smul, conjTranspose_mul, opA_conjTranspose, opR_conjTranspose]
  simp

lemma controlled_opV : controlled (opV G U) =
    QSP.anc (phaseMat (Real.pi / 2)) 1 * (controlled (opR (s := s) G) * controlled (opA U)) := by
  rw [opV, ← exp_pi_div_two, controlled_phase_smul, controlled_mul]

lemma controlled_opV_conjTranspose : controlled (opV G U)ᴴ =
    QSP.anc (phaseMat (-(Real.pi / 2))) 1 * (controlled (opA U) * controlled (opR (s := s) G)) := by
  rw [opV_conjTranspose, ← exp_neg_pi_div_two, controlled_phase_smul, controlled_mul]

lemma eval_first (B : ∀ i, Op (size a s i)) (x : ℝ) :
    Program.eval B ([onB (Gate.phase x), onB Gate.H] : SimProg a s) =
      QSP.anc hadamardMat 1 * QSP.anc (phaseMat x) 1 := by
  show 1 * embed (QSP.ancWire (1 + a + s)) (op1 hadamardMat) *
    embed (QSP.ancWire (1 + a + s)) (op1 (phaseMat x)) = _
  rw [Matrix.one_mul, QSP.embed_op1_eq, QSP.embed_op1_eq]

lemma eval_last (B : ∀ i, Op (size a s i)) (x y : ℝ) :
    Program.eval B ([onB (Gate.phase x), onB Gate.H, onB (Gate.phase y)] : SimProg a s) =
      QSP.anc (phaseMat y) 1 * QSP.anc hadamardMat 1 * QSP.anc (phaseMat x) 1 := by
  show 1 * embed (QSP.ancWire (1 + a + s)) (op1 (phaseMat y)) *
    embed (QSP.ancWire (1 + a + s)) (op1 hadamardMat) *
    embed (QSP.ancWire (1 + a + s)) (op1 (phaseMat x)) = _
  rw [Matrix.one_mul, QSP.embed_op1_eq, QSP.embed_op1_eq, QSP.embed_op1_eq]

/-- The step `stepF` is `QSP.stepFwd` for the box `iŴ`. -/
theorem eval_stepF (hG : G ∈ unitaryGroup (Qubits a) ℂ) (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ)
    (φ : ℝ) :
    Program.eval (boxes G U) (stepF a s φ) = QSP.evalAt (opV G U) (QSP.stepFwd (1 + a + s) φ) := by
  rw [stepF, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append, eval_last,
    eval_cR hG, eval_cA G hU, eval_first, QSP.stepFwd, QSP.evalAt_stepWith]
  show _ = _ * _ * controlled (opV G U) * _ * _
  rw [controlled_opV]
  simp only [Matrix.mul_assoc]

/-- The step `stepI` is `QSP.stepInv` for the box `iŴ`. -/
theorem eval_stepI (hG : G ∈ unitaryGroup (Qubits a) ℂ) (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ)
    (φ : ℝ) :
    Program.eval (boxes G U) (stepI a s φ) = QSP.evalAt (opV G U) (QSP.stepInv (1 + a + s) φ) := by
  rw [stepI, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append, eval_last,
    eval_cA G hU, eval_cR hG, eval_first, QSP.stepInv, QSP.evalAt_stepWith]
  show _ = _ * _ * controlled (opV G U)ᴴ * _ * _
  rw [controlled_opV_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- `coreProg` is `QSP.qspProgram` for the box `iŴ`. -/
theorem eval_coreProg (hG : G ∈ unitaryGroup (Qubits a) ℂ)
    (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) {N : ℕ} (φ : Fin N → ℝ) :
    Program.eval (boxes G U) (coreProg a s φ) =
      QSP.evalAt (opV G U) (QSP.qspProgram (1 + a + s) φ) := by
  have hstep : ∀ j : Fin N, Program.eval (boxes G U)
      (if Even (j : ℕ) then stepF a s (φ j) else stepI a s (φ j)) =
      QSP.evalAt (opV G U)
        (if Even (j : ℕ) then QSP.stepFwd (1 + a + s) (φ j) else QSP.stepInv (1 + a + s) (φ j)) := by
    intro j
    split_ifs
    · exact eval_stepF hG hU _
    · exact eval_stepI hG hU _
  rw [coreProg, QSP.qspProgram, QSP.evalAt, Program.eval, Program.eval, QSP.eval_flatMap,
    QSP.eval_flatMap]
  congr 2
  funext j
  exact hstep j

end Eval

/-! ## The whole program -/

/-- `H` on `b`, `H` on the flag, and `Ĝ`: it prepares `|+⟩|+⟩Ĝ|0⟩`. -/
def prepP (a s : ℕ) : Program Box (size a s) access (1 + (1 + a) + s) :=
  [⟨Sum.inl Gate.H, flagW (1 + a) s⟩,
    ⟨Sum.inl Gate.H, (Fin.castAddEmb a).trans (ancW (1 + a) s)⟩,
    ⟨Sum.inr ⟨.G, BoxSym.fwd⟩, (Fin.natAddEmb 1).trans (ancW (1 + a) s)⟩]

/-- The inverse of `prepP`. -/
def unprepP (a s : ℕ) : Program Box (size a s) access (1 + (1 + a) + s) :=
  [⟨Sum.inr ⟨.G, BoxSym.inv rfl⟩, (Fin.natAddEmb 1).trans (ancW (1 + a) s)⟩,
    ⟨Sum.inl Gate.H, (Fin.castAddEmb a).trans (ancW (1 + a) s)⟩,
    ⟨Sum.inl Gate.H, flagW (1 + a) s⟩]

/-- **The program of Theorem 1**: prepare, run `coreProg` on the regrouped wires, unprepare. -/
def simProg (a s : ℕ) {N : ℕ} (φ : Fin N → ℝ) : Program Box (size a s) access (1 + (1 + a) + s) :=
  prepP a s ++ Circuit.mapWires (regroup (1 + a) s) (coreProg a s φ) ++ unprepP a s

lemma eval_prepP (G : Op a) (U : Op (a + s)) :
    Program.eval (boxes G U) (prepP a s) = onAnc s (gPrep (gPrep G)) := by
  have e : Program.eval (boxes G U) (prepP a s) =
      1 * embed ((Fin.natAddEmb 1).trans (ancW (1 + a) s)) G *
        embed ((Fin.castAddEmb a).trans (ancW (1 + a) s)) Gate.H.mat *
        embed (flagW (1 + a) s) Gate.H.mat := rfl
  rw [e, Matrix.one_mul, embed_trans, embed_trans, embed_ancW, embed_ancW, embed_flagW, ← onAnc_mul,
    ← onAnc_mul, ← embed_mul]
  rfl

lemma eval_unprepP (G : Op a) (U : Op (a + s)) :
    Program.eval (boxes G U) (unprepP a s) = onAnc s (gPrep (gPrep G))ᴴ := by
  have e : Program.eval (boxes G U) (unprepP a s) =
      1 * embed (flagW (1 + a) s) Gate.H.mat *
        embed ((Fin.castAddEmb a).trans (ancW (1 + a) s)) Gate.H.mat *
        embed ((Fin.natAddEmb 1).trans (ancW (1 + a) s)) Gᴴ := rfl
  have h1 : (gPrep (gPrep G))ᴴ = onAnc (1 + a) Gate.H.mat *
      embed (Fin.natAddEmb 1) (onAnc a Gate.H.mat * embed (Fin.natAddEmb 1) Gᴴ) := by
    rw [gPrep, conjTranspose_mul, hadamard_onAnc_conjTranspose, ← embed_conjTranspose, gPrep,
      conjTranspose_mul, hadamard_onAnc_conjTranspose, ← embed_conjTranspose]
  rw [e, Matrix.one_mul, embed_trans, embed_trans, embed_ancW, embed_ancW, embed_flagW, h1,
    embed_mul, onAnc_mul, onAnc_mul, Matrix.mul_assoc]
  rfl

theorem eval_simProg (G : Op a) (U : Op (a + s)) {N : ℕ} (φ : Fin N → ℝ) :
    Program.eval (boxes G U) (simProg a s φ) =
      onAnc s (gPrep (gPrep G))ᴴ *
        embed (regroup (1 + a) s) (Program.eval (boxes G U) (coreProg a s φ)) *
        onAnc s (gPrep (gPrep G)) := by
  have h : Program.eval (boxes G U) (Circuit.mapWires (regroup (1 + a) s) (coreProg a s φ)) =
      embed (regroup (1 + a) s) (Program.eval (boxes G U) (coreProg a s φ)) :=
    AE.eval_mapWires _ _ _
  rw [simProg, AA.Program.eval_append, AA.Program.eval_append, eval_prepP, eval_unprepP, h,
    Matrix.mul_assoc]

/-! ## The counts -/

lemma calls_stepF (φ : ℝ) (i : Box) (c : Call) : (stepF a s φ).calls i c = allowance i c := by
  rw [stepF, calls_append', calls_append', calls_append', cR, calls_append', calls_append',
    calls_ofCircuit']
  cases i <;> cases c <;> rfl

lemma calls_stepI (φ : ℝ) (i : Box) (c : Call) : (stepI a s φ).calls i c = allowance i c := by
  rw [stepI, calls_append', calls_append', calls_append', cR, calls_append', calls_append',
    calls_ofCircuit']
  cases i <;> cases c <;> rfl

lemma queries_stepF (φ : ℝ) : (stepF a s φ).queries = 4 := by
  rw [stepF, queries_append', queries_append', queries_append', cR, queries_append',
    queries_append', queries_ofCircuit']
  rfl

lemma queries_stepI (φ : ℝ) : (stepI a s φ).queries = 4 := by
  rw [stepI, queries_append', queries_append', queries_append', cR, queries_append',
    queries_append', queries_ofCircuit']
  rfl

lemma calls_coreProg {N : ℕ} (φ : Fin N → ℝ) (i : Box) (c : Call) :
    (coreProg a s φ).calls i c = N * allowance i c := by
  rw [Program.calls, Circuit.count, coreProg, QSP.countP_flatMap_finRange]
  have h : ∀ j : Fin N, List.countP
      (fun x : Instr (QSym Box (size a s) access) (1 + (1 + a + s)) =>
        Sum.elim (fun _ => false) (fun b => decide (b.1 = i ∧ b.2.call = c)) x.gate)
      (if Even (j : ℕ) then stepF a s (φ j) else stepI a s (φ j)) = allowance i c := by
    intro j
    split_ifs
    · exact calls_stepF _ i c
    · exact calls_stepI _ i c
  simp only [h]
  simp

lemma queries_coreProg {N : ℕ} (φ : Fin N → ℝ) : (coreProg a s φ).queries = 4 * N := by
  rw [Program.queries, Circuit.count, coreProg, QSP.countP_flatMap_finRange]
  have h : ∀ j : Fin N, List.countP
      (fun x : Instr (QSym Box (size a s) access) (1 + (1 + a + s)) => x.gate.isRight)
      (if Even (j : ℕ) then stepF a s (φ j) else stepI a s (φ j)) = 4 := by
    intro j
    split_ifs
    · exact queries_stepF _
    · exact queries_stepI _
  simp only [h]
  simp
  ring

/-- **The counts of Theorem 1**, from the program. -/
theorem calls_simProg {Q : ℕ} (φ : Fin (2 * Q) → ℝ) (i : Box) (c : Call) :
    (simProg a s φ).calls i c = simCalls Q i c := by
  have hm : Program.calls i c (Circuit.mapWires (regroup (1 + a) s) (coreProg a s φ)) =
      (coreProg a s φ).calls i c :=
    AE.count_mapWires _ _ _
  rw [simProg, calls_append', calls_append', hm, calls_coreProg]
  cases i <;> cases c
  · show 1 + 2 * Q * 1 + 0 = 2 * Q + 1
    ring
  · show 0 + 2 * Q * 1 + 1 = 2 * Q + 1
    ring
  · show 0 + 2 * Q * 0 + 0 = 0
    ring
  · show 0 + 2 * Q * 0 + 0 = 0
    ring
  · show 0 + 2 * Q * 0 + 0 = 0
    ring
  · show 0 + 2 * Q * 0 + 0 = 0
    ring
  · show 0 + 2 * Q * 1 + 0 = 2 * Q
    ring
  · show 0 + 2 * Q * 1 + 0 = 2 * Q
    ring

theorem queries_simProg {Q : ℕ} (φ : Fin (2 * Q) → ℝ) :
    (simProg a s φ).queries = 8 * Q + 2 := by
  have hm : Program.queries (Circuit.mapWires (regroup (1 + a) s) (coreProg a s φ)) =
      (coreProg a s φ).queries :=
    AE.count_mapWires _ _ _
  rw [simProg, queries_append', queries_append', hm, queries_coreProg]
  show 1 + 4 * (2 * Q) + 1 = 8 * Q + 2
  ring

end

end QCertBench.QUBSIM
