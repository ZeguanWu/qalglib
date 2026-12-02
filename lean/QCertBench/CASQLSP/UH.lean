import QCertBench.CASQLSP.Gates
import QCertBench.CASQLSP.Concrete

/-!
# CASQLSP: the circuit of `U_H(s)` (CAS22 App. E) from elementary gates and the oracles

`uhC φ` is a program of item `AA`'s query model on the working register `a₃, a₄, a₂, a₁, anc, sys`
that calls `U_b` (box `prep`, `n + 0` qubits) and `U_A` (box `aBox`, `s + n` qubits). In time order:
* `H` on `a₃` (step 1);
* `CU¹` (step 2): `U_b†` on `sys`, `X` on every `sys` wire, `R_π` with controls `a₃, a₄, a₁` and the
  `sys` wires (item `AA`'s `mcz`), `X` on every `sys` wire, `U_b` on `sys`;
* `CR⁰(s)` (step 3): `R(s) = R_y(2φ)·Z` on `a₂` controlled on `a₄ = 0` (an `X` on `a₄` around the
  controlled gates), then a controlled `H`;
* `SEL` (step 4, with CASQLSP-1): controlled `U_A†` (control `a₁`), `CNOT` from `a₂` to `a₁`,
  controlled `U_A`, then `Z` on `a₁` controlled on `a₂ = 0`;
* `CR¹(s)` and `CU⁰` (steps 5–6): `CR⁰(s)` and `CU¹` between two `X` gates on `a₄`;
* `H` on `a₃`, `X` on `a₄` (steps 7–8).

`eval_uhC`: its operator is `Unest U_A (I ⊗ |b'⟩⟨b'|) φ` with `|b'⟩ = U_b|0⟩`, for all unitaries `U_b`
and `U_A` (`prep_proj`: `|b'⟩⟨b'| = |b⟩⟨b|` when `U_b` prepares the unit `|b⟩`). `queries_uhC`: it calls the oracles `6` times (`U_b`, `U_b†` twice each, controlled
`U_A` and controlled `U_A†` once each), the controlled and inverse uses CAS22's proof grants.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.QLSP QCertBench.StatePrep
open QCertBench.QSP (anc anc_mul anc_one anc_add_right)
open QCertBench.QUBSIM (liftW controlled_embed)

noncomputable section

variable {s n : ℕ}

/-- The programs of a round: item `AA`'s query programs calling `U_b` and `U_A`. -/
abbrev Prog (s n K : ℕ) : Type := Program ABox (boxSizes n s) boxAccess K

/-- The instructions of these programs. -/
abbrev PInstr (s n K : ℕ) : Type := Instr (QSym ABox (boxSizes n s) boxAccess) K

/-- An elementary gate on the wires `w`. -/
def gI {K k : ℕ} (g : Gate k) (w : Fin k ↪ Fin K) : PInstr s n K := ⟨Sum.inl g, w⟩

/-- `U_b` on the wires `w`. -/
def bFwd {K : ℕ} (w : Fin (n + 0) ↪ Fin K) : PInstr s n K := ⟨Sum.inr ⟨QLSP.prep, BoxSym.fwd⟩, w⟩

/-- `U_b†` on the wires `w`. -/
def bInv {K : ℕ} (w : Fin (n + 0) ↪ Fin K) : PInstr s n K := ⟨Sum.inr ⟨QLSP.prep, BoxSym.inv rfl⟩, w⟩

/-- Controlled `U_A` on the wires `w` (control first). -/
def aCtrl {K : ℕ} (w : Fin (1 + (s + n)) ↪ Fin K) : PInstr s n K :=
  ⟨Sum.inr ⟨aBox, BoxSym.ctrl rfl⟩, w⟩

/-- Controlled `U_A†` on the wires `w` (control first). -/
def aCtrlInv {K : ℕ} (w : Fin (1 + (s + n)) ↪ Fin K) : PInstr s n K :=
  ⟨Sum.inr ⟨aBox, BoxSym.ctrlInv rfl rfl⟩, w⟩

/-- The boxes: `U_b` and `U_A`. -/
abbrev bx (B : Op n) (UA : Unit → Op (s + n)) : ∀ i : ABox, Op (boxSizes n s i) :=
  QLSP.boxes (n := n) (g := 0) B UA

section Ev

variable {K : ℕ} (B : Op n) (UA : Unit → Op (s + n))

lemma ev_gI {k : ℕ} (g : Gate k) (w : Fin k ↪ Fin K) :
    (gI (s := s) (n := n) g w).eval (interp (bx B UA)) = embed w g.mat := rfl
lemma ev_bFwd (w : Fin n ↪ Fin K) : (bFwd (s := s) w).eval (interp (bx B UA)) = embed w B := rfl
lemma ev_bInv (w : Fin n ↪ Fin K) : (bInv (s := s) w).eval (interp (bx B UA)) = embed w Bᴴ := rfl
lemma ev_aCtrl (w : Fin (1 + (s + n)) ↪ Fin K) :
    (aCtrl w).eval (interp (bx B UA)) = embed w (controlled (UA ())) := rfl
lemma ev_aCtrlInv (w : Fin (1 + (s + n)) ↪ Fin K) :
    (aCtrlInv w).eval (interp (bx B UA)) = embed w (controlled (UA ())ᴴ) := rfl

end Ev

/-! ## Wires of the working register -/

variable (s n)

/-- `a₃`. -/
def w3 : Fin 1 ↪ Fin (Kw s n) := Fin.castAddEmb _
/-- `a₄`. -/
def w4 : Fin 1 ↪ Fin (Kw s n) := (Fin.castAddEmb _).trans (Fin.natAddEmb 1)
/-- `a₂`. -/
def w2 : Fin 1 ↪ Fin (Kw s n) := (Fin.castAddEmb _).trans ((Fin.natAddEmb 1).trans (Fin.natAddEmb 1))
/-- `a₄, a₂`. -/
def w42 : Fin (1 + 1) ↪ Fin (Kw s n) := (liftW (Fin.castAddEmb (1 + (s + n)))).trans (Fin.natAddEmb 1)
/-- `a₂, a₁`. -/
def w21 : Fin (1 + 1) ↪ Fin (Kw s n) :=
  (liftW (Fin.castAddEmb (s + n))).trans ((Fin.natAddEmb 1).trans (Fin.natAddEmb 1))
/-- `a₁` and the register of `U_A`. -/
def wreg : Fin (1 + (s + n)) ↪ Fin (Kw s n) :=
  (Fin.natAddEmb 1).trans ((Fin.natAddEmb 1).trans (Fin.natAddEmb 1))
/-- The system wires. -/
def wsys : Fin n ↪ Fin (Kw s n) :=
  (Fin.natAddEmb s).trans ((Fin.natAddEmb 1).trans ((Fin.natAddEmb 1).trans
    ((Fin.natAddEmb 1).trans (Fin.natAddEmb 1))))
/-- `a₁` and the system wires, inside `a₂, a₁, reg`. -/
def wmcz0 : Fin (AA.mcz n).1 ↪ Fin (1 + (1 + (s + n))) :=
  (finCongr (AE.mcz_arity' n)).toEmbedding.trans ((liftW (Fin.natAddEmb s)).trans (Fin.natAddEmb 1))
/-- `a₃, a₄, a₁` and the system wires. -/
def wmcz : Fin (1 + (1 + (AA.mcz n).1)) ↪ Fin (Kw s n) := liftW (liftW (wmcz0 s n))

variable {s n}

/-! ## Instructions as `nest` -/

lemma embed_subW {k N : ℕ} (w : Fin k ↪ Fin N) (A B : Op k) : embed w (A - B) = embed w A - embed w B := by
  rw [sub_eq_add_neg, embed_add, ← neg_one_smul ℂ B, embed_smul, neg_one_smul, ← sub_eq_add_neg]

lemma Xm_P0_Xm' : Xm * (P0 * Xm) = P1 := by m2
lemma Xm_P1_Xm' : Xm * (P1 * Xm) = P0 := by m2
lemma P0_Xm_P0' : P0 * (Xm * P0) = 0 := by m2
lemma P0_Xm_P1' : P0 * (Xm * P1) = E01 := by m2
lemma P1_Xm_P0' : P1 * (Xm * P0) = E10 := by m2
lemma P1_Xm_P1' : P1 * (Xm * P1) = 0 := by m2

lemma slot3 (M : M2) : embed (w3 s n) (op1 M) = nest M 1 1 1 1 := by
  rw [w3, embed_castAdd_op1]; simp only [nest, anc_one]

lemma slot4 (M : M2) : embed (w4 s n) (op1 M) = nest 1 M 1 1 1 := by
  rw [w4, QUBITIZATION.embed_trans, embed_castAdd_op1, embed_natAdd1]; simp only [nest, anc_one]

lemma slot2 (M : M2) : embed (w2 s n) (op1 M) = nest 1 1 M 1 1 := by
  rw [w2, QUBITIZATION.embed_trans, QUBITIZATION.embed_trans, embed_castAdd_op1, embed_natAdd1,
    embed_natAdd1]
  simp only [nest, anc_one]

lemma slot42 (M : M2) :
    embed (w42 s n) (controlled (op1 M)) = nest 1 P0 1 1 1 + nest 1 P1 M 1 1 := by
  rw [w42, QUBITIZATION.embed_trans, ← controlled_embed, embed_castAdd_op1, controlled_eq',
    embed_natAdd1, anc_add_right]
  simp only [nest, anc_one]

lemma slot21 (M : M2) :
    embed (w21 s n) (controlled (op1 M)) = nest 1 1 P0 1 1 + nest 1 1 P1 M 1 := by
  rw [w21, QUBITIZATION.embed_trans, QUBITIZATION.embed_trans, ← controlled_embed, embed_castAdd_op1,
    controlled_eq', embed_natAdd1, embed_natAdd1, anc_add_right, anc_add_right]
  simp only [nest, anc_one]

lemma slotreg (U : Op (s + n)) :
    embed (wreg s n) (controlled U) = nest 1 1 1 P0 1 + nest 1 1 1 P1 U := by
  rw [wreg, QUBITIZATION.embed_trans, QUBITIZATION.embed_trans, embed_natAdd1, embed_natAdd1,
    embed_natAdd1, controlled_eq', anc_add_right, anc_add_right, anc_add_right]
  simp only [nest]

lemma slotsys (V : Op n) : embed (wsys s n) V = nest 1 1 1 1 (embed (Fin.natAddEmb s) V) := by
  rw [wsys, QUBITIZATION.embed_trans, QUBITIZATION.embed_trans, QUBITIZATION.embed_trans,
    QUBITIZATION.embed_trans, embed_natAdd1, embed_natAdd1, embed_natAdd1, embed_natAdd1]
  rfl

/-- The `R_π` with controls `a₃, a₄, a₁, sys` is `I − 2|1⟩⟨1| ⊗ |1⟩⟨1| ⊗ I ⊗ |1⟩⟨1| ⊗ (I ⊗ |1⋯1⟩⟨1⋯1|)`. -/
lemma slotmcz :
    embed (wmcz s n) (AA.mcz (n + 2)).2.mat =
      1 - (2 : ℂ) • nest P1 P1 1 P1 (embed (Fin.natAddEmb s) (proj (fun _ : Fin n => (1 : Fin 2)))) := by
  show embed (liftW (liftW (wmcz0 s n))) (controlled (controlled (AA.mcz n).2.mat)) = _
  rw [← controlled_embed, ← controlled_embed, wmcz0, QUBITIZATION.embed_trans, mcz_op,
    embed_subW, embed_one, embed_smul, proj_ones_succ, QUBITIZATION.embed_trans,
    embed_liftW_anc, embed_natAdd1, controlled_one_sub, controlled_one_sub]
  rfl

lemma gate_H : (Gate.H.mat : Op 1) = op1 Hm := rfl
lemma gate_X : (Gate.X.mat : Op 1) = op1 Xm := rfl

lemma phaseMat_pi : phaseMat Real.pi = Zm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phaseMat, Zm, Complex.exp_pi_mul_I]

lemma gate_Z : ((Gate.phase Real.pi).mat : Op 1) = op1 Zm := by
  show op1 (phaseMat Real.pi) = _; rw [phaseMat_pi]

lemma ryMat_mul_Zm (φ : ℝ) : ryMat (2 * φ) * Zm = Rm φ := by
  have h : 2 * φ / 2 = φ := by ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [ryMat, Zm, Rm, h, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## The factors -/

variable (s n)

/-- `H` on `a₃`. -/
def h3C : Prog s n (Kw s n) := [gI Gate.H (w3 s n)]
/-- `X` on `a₄`. -/
def x4C : Prog s n (Kw s n) := [gI Gate.X (w4 s n)]
/-- `X` on every system wire. -/
def xsC : Prog s n (Kw s n) := Circuit.mapWires (wsys s n) (Program.ofCircuit (AA.xLayer n))
/-- The multi-controlled `R_π` on `a₃, a₄, a₁, sys`. -/
def mczI : PInstr s n (Kw s n) := gI (AA.mcz (n + 2)).2 (wmcz s n)
/-- `CU¹`. -/
def cubC : Prog s n (Kw s n) :=
  [bInv (wsys s n)] ++ xsC s n ++ [mczI s n] ++ xsC s n ++ [bFwd (wsys s n)]
/-- `CU⁰`. -/
def cuaC : Prog s n (Kw s n) := x4C s n ++ cubC s n ++ x4C s n
/-- `CR⁰(s)`. -/
def crbC (φ : ℝ) : Prog s n (Kw s n) :=
  [gI Gate.X (w4 s n), gI (Gate.ctrl (Gate.phase Real.pi)) (w42 s n),
    gI (Gate.ctrl (Gate.Ry (2 * φ))) (w42 s n), gI Gate.X (w4 s n), gI (Gate.ctrl Gate.H) (w42 s n)]
/-- `CR¹(s)`. -/
def craC (φ : ℝ) : Prog s n (Kw s n) := x4C s n ++ crbC s n φ ++ x4C s n
/-- `SEL`. -/
def selC : Prog s n (Kw s n) :=
  [aCtrlInv (wreg s n), gI Gate.CNOT (w21 s n), aCtrl (wreg s n), gI Gate.X (w2 s n),
    gI (Gate.ctrl (Gate.phase Real.pi)) (w21 s n), gI Gate.X (w2 s n)]
/-- **The circuit of `U_H(s)`.** -/
def uhC (φ : ℝ) : Prog s n (Kw s n) :=
  h3C s n ++ cubC s n ++ crbC s n φ ++ selC s n ++ craC s n φ ++ cuaC s n ++ h3C s n ++ x4C s n

variable {s n}

section Eval

variable (B : Op n) (UA : Unit → Op (s + n))

lemma ev_mczI : (mczI s n).eval (interp (bx B UA)) =
    1 - (2 : ℂ) • nest P1 P1 1 P1 (embed (Fin.natAddEmb s) (proj (fun _ : Fin n => (1 : Fin 2)))) := by
  show embed (wmcz s n) (AA.mcz (n + 2)).2.mat = _
  exact slotmcz

lemma gate_cH : ((Gate.ctrl Gate.H).mat : Op (1 + 1)) = controlled (op1 Hm) := rfl
lemma gate_CNOT : ((Gate.CNOT).mat : Op (1 + 1)) = controlled (op1 Xm) := rfl
lemma gate_cZ : ((Gate.ctrl (Gate.phase Real.pi)).mat : Op (1 + 1)) = controlled (op1 Zm) := by
  show controlled (op1 (phaseMat Real.pi)) = _; rw [phaseMat_pi]
lemma gate_cRy (θ : ℝ) : ((Gate.ctrl (Gate.Ry θ)).mat : Op (1 + 1)) = controlled (op1 (ryMat θ)) := rfl

lemma ev_h3C : (h3C s n).eval (bx B UA) = H3 := by
  show Circuit.eval _ [_] = _
  rw [Circuit.eval_cons, Circuit.eval_nil, one_mul, ev_gI, gate_H, slot3]; rfl

lemma ev_x4C : (x4C s n).eval (bx B UA) = X4 := by
  show Circuit.eval _ [_] = _
  rw [Circuit.eval_cons, Circuit.eval_nil, one_mul, ev_gI, gate_X, slot4]; rfl

lemma ev_xsC : (xsC s n).eval (bx B UA) = nest 1 1 1 1 (embed (Fin.natAddEmb s) (XL n)) := by
  rw [xsC, Program.eval, AE.eval_mapWires, ← Program.eval, AA.Program.eval_ofCircuit, slotsys]

lemma nest1_mul_nest1 (X Y : Op (s + n)) : nest 1 1 1 1 X * nest 1 1 1 1 Y = nest 1 1 1 1 (X * Y) := by
  rw [nest_mul]; simp only [mul_one]

lemma nest1_conj (A3 A4 A2 A1 : M2) (X Y Z : Op (s + n)) :
    nest 1 1 1 1 X * nest A3 A4 A2 A1 Y * nest 1 1 1 1 Z = nest A3 A4 A2 A1 (X * Y * Z) := by
  rw [nest_mul, nest_mul]; simp only [one_mul, mul_one]

/-- `B|0⟩⟨0|B† = |b⟩⟨b|` for a `B` that prepares the unit `|b⟩` with no garbage. -/
lemma prep_proj {b : State n} (hB : IsStatePrep (g := 0) b B) (hb : ‖b‖ = 1) : B * proj 0 * Bᴴ = Pb b := by
  rw [QUBITIZATION.mul_proj_zero_mul]
  obtain ⟨γ, hγ0⟩ := hB.2
  have hγ : act B (ket 0) = (tensor b γ : State n) := hγ0
  have hγ1 : ‖γ‖ = 1 := by
    have h1 : ‖act B (ket 0)‖ = 1 := AA.norm_act_ket_zero hB.1
    rw [hγ, norm_tensor, hb, one_mul] at h1
    exact h1
  set e0 : Qubits 0 := fun i => i.elim0 with he0
  have hall : ∀ z : Qubits 0, z = e0 := fun z => Subsingleton.elim _ _
  have hsq : γ e0 * star (γ e0) = 1 := by
    have h2 : ‖γ‖ ^ 2 = ‖γ e0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique]
      exact congrArg (fun z => ‖γ.ofLp z‖ ^ 2) (hall _)
    rw [hγ1, one_pow] at h2
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← h2]; norm_num
  rw [hγ]
  ext x y
  simp only [SVD.outer, Pb, Matrix.of_apply, tensor_apply]
  rw [hall (fun j : Fin 0 => x (Fin.natAdd n j)), hall (fun j : Fin 0 => y (Fin.natAdd n j)), star_mul']
  show b x * γ e0 * (star (b y) * star (γ e0)) = b x * star (b y)
  calc b x * γ e0 * (star (b y) * star (γ e0)) = b x * star (b y) * (γ e0 * star (γ e0)) := by ring
    _ = b x * star (b y) := by rw [hsq, mul_one]

lemma ev_cubC (hBu : B ∈ unitaryGroup (Qubits n) ℂ) :
    (cubC s n).eval (bx B UA) = CUb (Bp s (act B (ket 0))) := by
  have hBB : B * Bᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 hBu
  rw [cubC, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, ev_xsC]
  simp only [Program.eval, Circuit.eval_cons, Circuit.eval_nil, one_mul, ev_bFwd, ev_bInv, ev_mczI]
  rw [slotsys, slotsys]
  simp only [← mul_assoc]
  rw [show nest 1 1 1 1 (embed (Fin.natAddEmb s) B) * nest 1 1 1 1 (embed (Fin.natAddEmb s) (XL n)) *
      (1 - (2 : ℂ) • nest P1 P1 1 P1 (embed (Fin.natAddEmb s) (proj fun _ => 1))) *
      nest 1 1 1 1 (embed (Fin.natAddEmb s) (XL n)) * nest 1 1 1 1 (embed (Fin.natAddEmb s) Bᴴ) =
      nest 1 1 1 1 (embed (Fin.natAddEmb s) B * embed (Fin.natAddEmb s) (XL n)) *
      (1 - (2 : ℂ) • nest P1 P1 1 P1 (embed (Fin.natAddEmb s) (proj fun _ => 1))) *
      nest 1 1 1 1 (embed (Fin.natAddEmb s) (XL n) * embed (Fin.natAddEmb s) Bᴴ) by
    rw [← nest1_mul_nest1, ← nest1_mul_nest1]; simp only [mul_assoc]]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, nest1_mul_nest1, Matrix.mul_smul,
    Matrix.smul_mul, nest1_conj]
  simp only [← embed_mul]
  have e1 : B * XL n * (XL n * Bᴴ) = 1 := by
    rw [show B * XL n * (XL n * Bᴴ) = B * (XL n * XL n) * Bᴴ by simp only [mul_assoc], xLayer_sq,
      mul_one, hBB]
  have e2 : B * XL n * proj (fun _ => 1) * (XL n * Bᴴ) = Pb (act B (ket 0)) := by
    rw [show B * XL n * proj (fun _ => 1) * (XL n * Bᴴ) = B * (XL n * proj (fun _ => 1) * XL n) * Bᴴ by
      simp only [mul_assoc], xLayer_proj_ones, QUBITIZATION.mul_proj_zero_mul]; rfl
  rw [e1, e2, embed_one, nest_one]
  rfl

lemma ev_cuaC (hBu : B ∈ unitaryGroup (Qubits n) ℂ) :
    (cuaC s n).eval (bx B UA) = CUa (Bp s (act B (ket 0))) := by
  rw [cuaC, AA.Program.eval_append, AA.Program.eval_append, ev_x4C, ev_cubC B UA hBu, CUb, CUa, X4]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, nest_mul, one_mul, mul_one, Xm_mul_Xm, Xm_P1_Xm, Xm_P1_Xm', nest_one]

lemma ev_crbC (φ : ℝ) : (crbC s n φ).eval (bx B UA) = CRb φ := by
  simp only [crbC, Program.eval, Circuit.eval_cons, Circuit.eval_nil, one_mul, ev_gI]
  rw [gate_cH, gate_X, gate_cRy, gate_cZ, slot42, slot42, slot42, slot4]
  have h1 : (nest 1 P0 1 1 1 + nest 1 P1 (ryMat (2 * φ)) 1 1) * (nest 1 P0 1 1 1 + nest 1 P1 Zm 1 1) =
      (nest 1 P0 1 1 1 + nest 1 P1 (Rm φ) 1 1 : Op (Kw s n)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, nest_mul, one_mul, mul_one, P0_mul_P0, P0_mul_P1,
      P1_mul_P0, P1_mul_P1, nest_zero4, add_zero, zero_add, ryMat_mul_Zm]
  have h2 : nest 1 Xm 1 1 1 * (nest 1 P0 1 1 1 + nest 1 P1 (Rm φ) 1 1) * nest 1 Xm 1 1 1 =
      (nest 1 P1 1 1 1 + nest 1 P0 (Rm φ) 1 1 : Op (Kw s n)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, nest_mul, one_mul, mul_one, Xm_P0_Xm, Xm_P1_Xm]
  rw [show (nest 1 P0 1 1 1 + nest 1 P1 Hm 1 1) * nest 1 Xm 1 1 1 *
      (nest 1 P0 1 1 1 + nest 1 P1 (ryMat (2 * φ)) 1 1) * (nest 1 P0 1 1 1 + nest 1 P1 Zm 1 1) *
      nest 1 Xm 1 1 1 = (nest 1 P0 1 1 1 + nest 1 P1 Hm 1 1) * (nest 1 Xm 1 1 1 *
      ((nest 1 P0 1 1 1 + nest 1 P1 (ryMat (2 * φ)) 1 1) * (nest 1 P0 1 1 1 + nest 1 P1 Zm 1 1)) *
      nest 1 Xm 1 1 1) by simp only [mul_assoc], h1, h2, CRb]
  simp only [Matrix.mul_add, Matrix.add_mul, nest_mul, one_mul, mul_one, P0_mul_P0, P0_mul_P1,
    P1_mul_P0, P1_mul_P1, nest_zero4, add_zero, zero_add]
  abel

lemma ev_craC (φ : ℝ) : (craC s n φ).eval (bx B UA) = CRa φ := by
  rw [craC, AA.Program.eval_append, AA.Program.eval_append, ev_x4C, ev_crbC, CRb, CRa, X4]
  simp only [Matrix.mul_add, Matrix.add_mul, nest_mul, one_mul, mul_one, Xm_P0_Xm, Xm_P1_Xm,
    Xm_P0_Xm', Xm_P1_Xm']

lemma ev_selC (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) :
    (selC s n).eval (bx B UA) = SEL (UA ()) := by
  have hUU : UA () * (UA ())ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 hUA
  simp only [selC, Program.eval, Circuit.eval_cons, Circuit.eval_nil, one_mul, ev_gI, ev_aCtrl,
    ev_aCtrlInv]
  rw [gate_X, gate_cZ, gate_CNOT, slot2, slot21, slot21, slotreg, slotreg]
  have hA : (nest 1 1 1 P0 1 + nest 1 1 1 P1 (UA ())) * (nest 1 1 P0 1 1 + nest 1 1 P1 Xm 1) *
      (nest 1 1 1 P0 1 + nest 1 1 1 P1 (UA ())ᴴ) =
      (nest 1 1 P0 1 1 + nest 1 1 P1 E01 (UA ())ᴴ + nest 1 1 P1 E10 (UA ()) : Op (Kw s n)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, nest_mul, one_mul, mul_one, P0_mul_P0, P0_mul_P1,
      P1_mul_P0, P1_mul_P1, nest_zero1, add_zero, zero_add, hUU, P0_Xm_P0, P0_Xm_P1, P1_Xm_P0,
      P1_Xm_P1, P0_Xm_P0', P0_Xm_P1', P1_Xm_P0', P1_Xm_P1']
    rw [← show nest 1 1 P0 P0 (1 : Op (s + n)) + nest 1 1 P0 P1 1 = nest 1 1 P0 1 1 by
      rw [← nest_add1, P0_add_P1]]
    abel
  have hB : nest 1 1 Xm 1 1 * (nest 1 1 P0 1 1 + nest 1 1 P1 Zm 1) * nest 1 1 Xm 1 1 =
      (nest 1 1 P1 1 1 + nest 1 1 P0 Zm 1 : Op (Kw s n)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, nest_mul, one_mul, mul_one, Xm_P0_Xm, Xm_P1_Xm]
  rw [show nest 1 1 Xm 1 1 * (nest 1 1 P0 1 1 + nest 1 1 P1 Zm 1) * nest 1 1 Xm 1 1 *
      (nest 1 1 1 P0 1 + nest 1 1 1 P1 (UA ())) * (nest 1 1 P0 1 1 + nest 1 1 P1 Xm 1) *
      (nest 1 1 1 P0 1 + nest 1 1 1 P1 (UA ())ᴴ) =
      (nest 1 1 Xm 1 1 * (nest 1 1 P0 1 1 + nest 1 1 P1 Zm 1) * nest 1 1 Xm 1 1) *
      ((nest 1 1 1 P0 1 + nest 1 1 1 P1 (UA ())) * (nest 1 1 P0 1 1 + nest 1 1 P1 Xm 1) *
      (nest 1 1 1 P0 1 + nest 1 1 1 P1 (UA ())ᴴ)) by simp only [mul_assoc], hA, hB, SEL]
  simp only [Matrix.mul_add, Matrix.add_mul, nest_mul, one_mul, mul_one, P0_mul_P0, P0_mul_P1,
    P1_mul_P0, P1_mul_P1, nest_zero2, add_zero, zero_add]

/-- **The circuit computes App. E's `U_H(s)`.** -/
theorem eval_uhC (hBu : B ∈ unitaryGroup (Qubits n) ℂ)
    (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) (φ : ℝ) :
    (uhC s n φ).eval (bx B UA) = Unest (UA ()) (Bp s (act B (ket 0))) φ := by
  simp only [uhC, AA.Program.eval_append]
  rw [ev_h3C, ev_cubC B UA hBu, ev_crbC, ev_selC B UA hUA, ev_craC, ev_cuaC B UA hBu, ev_x4C]
  simp only [Unest, mul_assoc]

end Eval

/-! ## Queries -/

lemma queries_xsC : (xsC s n).queries = 0 := by
  rw [xsC, Program.queries, AE.count_mapWires, ← Program.queries, QUBITIZATION.queries_ofCircuit']

lemma queries_uhC (φ : ℝ) : (uhC s n φ).queries = 6 := by
  simp only [uhC, cuaC, craC, cubC, QUBITIZATION.queries_append', queries_xsC]
  simp [Program.queries, Circuit.count, h3C, x4C, crbC, selC, mczI, gI, bFwd, bInv, aCtrl, aCtrlInv,
    List.countP_cons, List.countP_nil]

end

end QCertBench.CASQLSP
