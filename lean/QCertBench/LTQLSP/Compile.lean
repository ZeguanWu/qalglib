import QCertBench.LTQLSP.Encode
import QCertBench.EIGFILTER.Main

/-!
# LTQLSP: item `EIGFILTER`'s circuit as a program over `U_A` and `O_B`

Item `EIGFILTER`'s Theorem 3 gives a circuit over the symbols `U_H`, `U_H†`, controlled `U_H`, controlled `U_H†`,
`C_ΠNOT`, one-qubit gates and `e^{−iφσ_z}`. With `U_H = U_{H₁}` (`h1Prog`), each symbol becomes a program of this
item (`fsym`), with the same operator (`eval_fsym`):
* `U_{H₁}†`: the reversed program of inverse symbols (`dagger`);
* controlled `U_{H₁}`: controlled gates and controlled `U_A`; the calls of `O_B` stay uncontrolled, because they
  come in pairs `V … V†` around a controlled part (`QUBSIM.controlled_conj`) (`cH1Prog`);
* `C_ΠNOT = X_t H_t C_t(2Π − I) H_t`, with item `AE`'s controlled `2|0⟩⟨0| − I` (`cPiProg`);
* `e^{−iφσ_z} = X R_{−φ} X R_φ` (`rzProg`).
-/

namespace QCertBench.LTQLSP

open Matrix Set QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC QCertBench.StatePrep
open QCertBench.DENSITY (kron ketbra kron_apply kron_mul_kron kron_conjTranspose kron_one_one)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {m n : ℕ} {UA : Op (m + n)} {OB : Op n}

/-! ### Inverse programs -/

theorem instr_eval_gI {N k : ℕ} (g : Gate k) (w : Fin k ↪ Fin N) (U : ∀ j, Op (size m n j)) :
    Instr.eval (interp U) (gI (m := m) (n := n) g w) = embed w g.mat :=
  rfl


/-- The inverse call. -/
def boxAdj {k : ℕ} {acc : Access} (hi : acc.inverse = true) : {j : ℕ} → BoxSym k acc j → BoxSym k acc j
  | _, .fwd => .inv hi
  | _, .inv _ => .fwd
  | _, .ctrl hc => .ctrlInv hi hc
  | _, .ctrlInv _ hc => .ctrl hc

theorem access_inverse (i : Box) : (access i).inverse = true := by
  cases i <;> rfl

/-- The inverse symbol. -/
def symAdj (m n : ℕ) : ∀ k, QSym Box (size m n) access k → QSym Box (size m n) access k
  | _, .inl g => .inl g.adjoint
  | _, .inr ⟨i, b⟩ => .inr ⟨i, boxAdj (access_inverse i) b⟩

theorem interp_symAdj (U : ∀ j, Op (size m n j)) (k : ℕ) (g : QSym Box (size m n) access k) :
    interp U k (symAdj m n k g) = (interp U k g)ᴴ := by
  rcases g with g | ⟨i, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).2
  · cases b with
    | fwd => rfl
    | inv _ => exact (conjTranspose_conjTranspose _).symm
    | ctrl _ => exact (controlled_conjTranspose _).symm
    | ctrlInv _ _ =>
      show controlled _ = (controlled _)ᴴ
      rw [controlled_conjTranspose, conjTranspose_conjTranspose]

/-- The inverse program: the reversed list of inverse symbols. -/
def dagger {N : ℕ} (P : Prog m n N) : Prog m n N :=
  Circuit.inverse (symAdj m n) P

theorem eval_dagger {N : ℕ} (U : ∀ j, Op (size m n j)) (P : Prog m n N) :
    Program.eval U (dagger P) = (Program.eval U P)ᴴ :=
  Circuit.eval_inverse _ _ (interp_symAdj U) P

theorem queries_dagger {N : ℕ} (P : Prog m n N) : Program.queries (dagger P) = Program.queries P := by
  simp only [Program.queries, Circuit.count, dagger, Circuit.inverse, List.countP_reverse, List.countP_map]
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨j, b⟩ <;> rfl

theorem queries_append {N : ℕ} (P Q : Prog m n N) :
    Program.queries (P ++ Q) = Program.queries P + Program.queries Q := by
  unfold Program.queries Circuit.count
  rw [List.countP_append]

theorem queries_mapWires {N N' : ℕ} (f : Fin N ↪ Fin N') (P : Prog m n N) :
    Program.queries (Circuit.mapWires f P) = Program.queries P := by
  unfold Program.queries
  exact AE.count_mapWires _ f P

theorem queries_ofCircuit {N : ℕ} (C : Circuit Gate N) :
    Program.queries (Program.ofCircuit C : Prog m n N) = 0 := by
  unfold Program.queries Program.ofCircuit Circuit.count
  rw [List.countP_eq_zero]
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simp

theorem queries_dProg : Program.queries (dProg m n) = 2 := by
  unfold dProg reflProg
  simp only [queries_append, queries_mapWires, queries_ofCircuit]
  rfl

theorem queries_h1Prog : Program.queries (h1Prog m n) = 5 := by
  unfold h1Prog h1Raw prodProg
  simp only [queries_append, queries_mapWires, queries_dProg]
  rfl

/-! ### Controlled programs -/

/-- The controlled version of a gate circuit: `ctrl` on every gate, the control on wire `0`. -/
def ctrlCirc {N : ℕ} (C : Circuit Gate N) : Circuit Gate (1 + N) :=
  C.map fun i => ⟨Gate.ctrl i.gate, QUBSIM.liftW i.wires⟩

theorem eval_ctrlCirc {N : ℕ} (C : Circuit Gate N) :
    Circuit.eval (fun _ g => g.mat) (ctrlCirc C) = controlled (Circuit.eval (fun _ g => g.mat) C) := by
  induction C with
  | nil => exact controlled_one.symm
  | cons i C ih =>
    simp only [ctrlCirc, List.map_cons, Circuit.eval_cons] at ih ⊢
    rw [ih, ← controlled_mul]
    congr 1
    exact (QUBSIM.controlled_embed _ _).symm

/-- Controlled `reflOp`: controlled `H` and `Z` on the ancilla, `V` and `V†` uncontrolled. -/
def cReflProg {N : ℕ} (P Pi : Prog m n N) : Prog m n (1 + (1 + N)) :=
  [gI (Gate.ctrl Gate.H) (QUBSIM.liftW (Fin.castAddEmb N))] ++
    Circuit.mapWires (Fin.natAddEmb 1) (Circuit.mapWires (Fin.natAddEmb 1) Pi) ++
    Program.ofCircuit (ctrlCirc (AE.ctrlZeroRefl N)) ++
    [gI (Gate.ctrl (Gate.phase Real.pi)) (QUBSIM.liftW (Fin.castAddEmb N))] ++
    Circuit.mapWires (Fin.natAddEmb 1) (Circuit.mapWires (Fin.natAddEmb 1) P) ++
    [gI (Gate.ctrl Gate.H) (QUBSIM.liftW (Fin.castAddEmb N))]

theorem controlled_kron1 {N : ℕ} (G : Gate 1) :
    controlled (kron G.mat (1 : Op N)) = embed (QUBSIM.liftW (Fin.castAddEmb N)) (Gate.ctrl G).mat := by
  rw [← DENSITY.embed_castAddEmb_eq_kron, QUBSIM.controlled_embed]
  rfl

theorem eval_cReflProg {N : ℕ} (P Pi : Prog m n N) (U : ∀ j, Op (size m n j))
    (hPi : Program.eval U Pi = (Program.eval U P)ᴴ)
    (hP : Program.eval U P * (Program.eval U P)ᴴ = 1) :
    Program.eval U (cReflProg P Pi) = controlled (reflOp (Program.eval U P)) := by
  set V := Program.eval U P
  have hkk : kron (1 : Op 1) V * kron (1 : Op 1) Vᴴ = 1 := by
    rw [kron_mul_kron, Matrix.mul_one, hP, kron_one_one]
  have e : reflOp V = kron (op1 hadamardMat) 1 *
      (kron 1 V * (kron (op1 (phaseMat Real.pi)) 1 * controlled ((2 : ℂ) • proj 0 - 1)) * kron 1 Vᴴ) *
      kron (op1 hadamardMat) 1 := by
    simp only [reflOp, Matrix.mul_assoc]
  rw [e, ← controlled_mul, ← controlled_mul, QUBSIM.controlled_conj hkk, ← controlled_mul,
    ← AE.eval_ctrlZeroRefl, ← eval_ctrlCirc]
  have hH : controlled (kron (op1 hadamardMat) (1 : Op N)) =
      embed (QUBSIM.liftW (Fin.castAddEmb N)) (Gate.ctrl Gate.H).mat := controlled_kron1 Gate.H
  have hZ : controlled (kron (op1 (phaseMat Real.pi)) (1 : Op N)) =
      embed (QUBSIM.liftW (Fin.castAddEmb N)) (Gate.ctrl (Gate.phase Real.pi)).mat :=
    controlled_kron1 (Gate.phase Real.pi)
  rw [hH, hZ, ← DENSITY.embed_natAddEmb_eq_kron, ← DENSITY.embed_natAddEmb_eq_kron, ← hPi]
  simp only [cReflProg, AA.Program.eval_append, eval_gI, eval_mapWires', AA.Program.eval_ofCircuit]
  simp only [Matrix.mul_assoc]
  rfl

/-- Controlled `σ_x ⊗ A`. -/
def cXaProg (m n : ℕ) : Prog m n (1 + (m + (1 + n))) :=
  [⟨Sum.inr ⟨Box.UA, BoxSym.ctrl rfl⟩, QUBSIM.liftW (wiresA m n)⟩, gI (Gate.ctrl Gate.X) (QUBSIM.liftW (qWire m n))]

theorem eval_cXaProg :
    Program.eval (boxes UA OB) (cXaProg m n) = controlled (Program.eval (boxes UA OB) (xaProg m n)) := by
  rw [eval_xaProg, ← controlled_mul, QUBSIM.controlled_embed, QUBSIM.controlled_embed, cXaProg,
    AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, Matrix.one_mul]
  rfl

/-- Controlled `BEPROD.prodOp`. -/
def cProdProg {a b s : ℕ} (cPU : Prog m n (1 + (a + s))) (cPV : Prog m n (1 + (b + s))) :
    Prog m n (1 + (a + b + s)) :=
  Circuit.mapWires (QUBSIM.liftW (BEPROD.wiresV a b s)) cPV ++
    Circuit.mapWires (QUBSIM.liftW (BEPROD.wiresU a b s)) cPU

theorem eval_cProdProg {a b s : ℕ} (cPU : Prog m n (1 + (a + s))) (cPV : Prog m n (1 + (b + s)))
    (U : ∀ j, Op (size m n j)) {X : Op (a + s)} {Y : Op (b + s)}
    (hX : Program.eval U cPU = controlled X) (hY : Program.eval U cPV = controlled Y) :
    Program.eval U (cProdProg cPU cPV) = controlled (BEPROD.prodOp X Y) := by
  rw [cProdProg, AA.Program.eval_append, eval_mapWires', eval_mapWires', hX, hY,
    ← QUBSIM.controlled_embed, ← QUBSIM.controlled_embed, controlled_mul]
  rfl

/-- The controlled `D` program. -/
def cdProg (m n : ℕ) : Prog m n (1 + (1 + (1 + n))) :=
  cReflProg [gI Gate.X (Fin.castAddEmb n), obI (Fin.natAddEmb 1)]
    [obInvI (Fin.natAddEmb 1), gI Gate.X (Fin.castAddEmb n)]

theorem eval_cdProg {b : State n} (hOB : IsStatePrep (g := 0) b OB) :
    Program.eval (boxes UA OB) (cdProg m n) = controlled (Program.eval (boxes UA OB) (dProg m n)) := by
  have hP : Program.eval (boxes UA OB)
      ([obInvI (Fin.natAddEmb 1), gI Gate.X (Fin.castAddEmb n)] : Prog m n (1 + n)) =
      (Program.eval (boxes UA OB) ([gI Gate.X (Fin.castAddEmb n), obI (Fin.natAddEmb 1)] : Prog m n (1 + n)))ᴴ := by
    rw [eval_dPrep, eval_dPrepInv, kron_conjTranspose, pauliX_herm]
  have hU : Program.eval (boxes UA OB)
      ([gI Gate.X (Fin.castAddEmb n), obI (Fin.natAddEmb 1)] : Prog m n (1 + n)) *
      (Program.eval (boxes UA OB) ([gI Gate.X (Fin.castAddEmb n), obI (Fin.natAddEmb 1)] : Prog m n (1 + n)))ᴴ
      = 1 := by
    rw [eval_dPrep, kron_conjTranspose, kron_mul_kron, pauliX_herm, ← op1_mul, pauliXMat_mul_self, op1_one,
      unitary_mul_conj hOB.1, kron_one_one]
  rw [cdProg, eval_cReflProg _ _ _ hP hU, dProg, eval_reflProg _ _ _ hP]

/-- **Controlled `U_{H₁}`**. -/
def cH1Prog (m n : ℕ) : Prog m n (1 + ((m + 2) + (1 + n))) :=
  Circuit.mapWires (QUBSIM.liftW (castEmb (1 + m + 1) (m + 2) (1 + n) (by omega)))
    (cProdProg (cProdProg (cdProg m n) (cXaProg m n)) (cdProg m n))

theorem eval_cH1Prog {b : State n} (hOB : IsStatePrep (g := 0) b OB) :
    Program.eval (boxes UA OB) (cH1Prog m n) = controlled (Program.eval (boxes UA OB) (h1Prog m n)) := by
  rw [cH1Prog, eval_mapWires', eval_cProdProg _ _ _ (eval_cProdProg _ _ _ (eval_cdProg hOB) eval_cXaProg)
    (eval_cdProg hOB), h1Prog, eval_mapWires', QUBSIM.controlled_embed, h1Raw, eval_prodProg, eval_prodProg]

theorem queries_cH1Prog : Program.queries (cH1Prog m n) = 5 := by
  unfold cH1Prog cProdProg cdProg cReflProg cXaProg
  simp only [queries_append, queries_mapWires, queries_ofCircuit]
  rfl

/-! ### `C_ΠNOT` and `e^{−iφσ_z}` -/

/-- `C_ΠNOT` for `Π = |0^k⟩⟨0^k| ⊗ I`, target first: `H`, controlled `2|0⟩⟨0| − I` on the target and the `k`
ancillas, `H`, `X`. -/
def cPiProg (k s : ℕ) : Prog m n (1 + (k + s)) :=
  [gI Gate.H (Fin.castAddEmb (k + s))] ++
    Program.ofCircuit (Circuit.mapWires (QUBSIM.liftW (Fin.castAddEmb s)) (AE.ctrlZeroRefl k)) ++
    [gI Gate.H (Fin.castAddEmb (k + s)), gI Gate.X (Fin.castAddEmb (k + s))]

theorem zeroProj_eq_kron (a s : ℕ) : zeroProj a s = kron (proj (0 : Qubits a)) (1 : Op s) := by
  ext x y
  obtain ⟨t, z, rfl⟩ : ∃ t z, x = Fin.append t z := ⟨_, _, (Fin.append_castAdd_natAdd (f := x)).symm⟩
  obtain ⟨t', z', rfl⟩ : ∃ t z, y = Fin.append t z := ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
  rw [zeroProj, Matrix.mul_apply, kron_apply]
  simp only [zeroIn_apply, zeroIn_conjTranspose_apply, DENSITY.append_inj, proj, Matrix.single_apply,
    Matrix.one_apply]
  by_cases ht : t = 0 <;> by_cases ht' : t' = 0 <;> by_cases hz : z = z' <;>
    simp [ht, ht', hz, Finset.sum_ite_eq, eq_comm]

theorem kron_smul_left {k : ℕ} (c : ℂ) (A : Op k) (B : Op n) : kron (c • A) B = c • kron A B := by
  ext i j
  simp [kron, Matrix.kroneckerMap_apply]
  ring

theorem kron_sub_left {k : ℕ} (A B : Op k) (C : Op n) : kron (A - B) C = kron A C - kron B C := by
  ext i j
  simp [kron, Matrix.kroneckerMap_apply, sub_mul]

theorem op1_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : op1 (A + B) = op1 A + op1 B := by
  ext x y
  simp [op1]

theorem op1_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : op1 (c • A) = c • op1 A := by
  ext x y
  simp [op1]

theorem xhph0 : op1 pauliXMat * op1 hadamardMat * proj ![0] * op1 hadamardMat =
    (1 / 2 : ℂ) • (op1 pauliXMat + 1) := by
  rw [proj0_eq, ← op1_mul, ← op1_mul, ← op1_mul, ← op1_one, ← op1_add, ← op1_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat, pauliXMat, hadamard_sq]

theorem xhph1 : op1 pauliXMat * op1 hadamardMat * proj ![1] * op1 hadamardMat =
    (1 / 2 : ℂ) • (op1 pauliXMat - 1) := by
  rw [proj1_eq, ← op1_mul, ← op1_mul, ← op1_mul, ← op1_one, sub_eq_add_neg, ← neg_one_smul ℂ (op1 1),
    ← op1_smul, ← op1_add, ← op1_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat, pauliXMat, hadamard_sq]

theorem eval_cPiProg (k s : ℕ) (U : ∀ j, Op (size m n j)) :
    Program.eval U (cPiProg (m := m) (n := n) k s) = QSVT.cNot (zeroProj k s) := by
  have hc : Circuit.eval (fun _ g => g.mat) (Circuit.mapWires (QUBSIM.liftW (Fin.castAddEmb s)) (AE.ctrlZeroRefl k)) =
      controlled (kron ((2 : ℂ) • proj (0 : Qubits k) - 1) (1 : Op s)) := by
    rw [AE.eval_mapWires, AE.eval_ctrlZeroRefl, ← QUBSIM.controlled_embed, DENSITY.embed_castAddEmb_eq_kron]
  have hcnot : QSVT.cNot (zeroProj k s) = kron (op1 pauliXMat) (zeroProj k s) + kron 1 (1 - zeroProj k s) := by
    ext x y
    simp [QSVT.cNot, kron]
  simp only [cPiProg, AA.Program.eval_append, AA.Program.eval_cons, AA.Program.eval_nil, Matrix.one_mul,
    AA.Program.eval_ofCircuit, hc, hcnot]
  simp only [instr_eval_gI, Gate.mat, DENSITY.embed_castAddEmb_eq_kron, ← Matrix.mul_assoc]
  rw [controlled_eq_kron, zeroProj_eq_kron]
  simp only [Matrix.mul_add, Matrix.add_mul, kron_mul_kron, Matrix.mul_one, Matrix.one_mul]
  rw [xhph0, xhph1, kron_smul_left, kron_smul_left, kron_add_left, kron_sub_left]
  simp only [kron_sub_left, kron_smul_left, kron_sub_right', kron_smul_right, kron_one_one]
  module
where
  kron_sub_right' {k : ℕ} (A : Op 1) (B C : Op k) : kron A (B - C) = kron A B - kron A C := by
    ext i j
    simp [kron, Matrix.kroneckerMap_apply, mul_sub]

/-- `e^{−iφσ_z} = X R_{−φ} X R_φ`, in time order `R_φ`, `X`, `R_{−φ}`, `X`. -/
def rzProg (φ : ℝ) : Prog m n 1 :=
  [gI (Gate.phase φ) (Function.Embedding.refl _), gI Gate.X (Function.Embedding.refl _),
    gI (Gate.phase (-φ)) (Function.Embedding.refl _), gI Gate.X (Function.Embedding.refl _)]

theorem eval_rzProg (φ : ℝ) (U : ∀ j, Op (size m n j)) :
    Program.eval U (rzProg (m := m) (n := n) φ) = op1 (QSPCHAR.phase (-φ)) := by
  simp only [rzProg, AA.Program.eval_cons, AA.Program.eval_nil, Matrix.one_mul, instr_eval_gI, embed_refl]
  change op1 pauliXMat * op1 (phaseMat (-φ)) * op1 pauliXMat * op1 (phaseMat φ) = _
  rw [← op1_mul, ← op1_mul, ← op1_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliXMat, phaseMat, QSPCHAR.phase, neg_mul]

/-! ### The substitution -/

/-- Each symbol of item `EIGFILTER`'s circuit with `U_H = U_{H₁}`, as a program. -/
def fsym (m n : ℕ) : ∀ k, EIGFILTER.Sym (m + 2) (1 + n) k → Prog m n k
  | _, .U => h1Prog m n
  | _, .Udag => dagger (h1Prog m n)
  | _, .cU => cH1Prog m n
  | _, .cUdag => dagger (cH1Prog m n)
  | _, .cPi => cPiProg (1 + (m + 2)) (1 + n)
  | _, .gate g => [gI g (Function.Embedding.refl _)]
  | _, .rz φ => rzProg φ

theorem eval_fsym {b : State n} (hOB : IsStatePrep (g := 0) b OB) :
    (fun k g => Program.eval (boxes UA OB) (fsym m n k g)) =
      EIGFILTER.Sym.mat (Program.eval (boxes UA OB) (h1Prog m n)) := by
  funext k g
  cases g with
  | U => rfl
  | Udag => exact eval_dagger _ _
  | cU => exact eval_cH1Prog hOB
  | cUdag =>
    show Program.eval _ (dagger (cH1Prog m n)) = controlled _
    rw [eval_dagger, eval_cH1Prog hOB, controlled_conjTranspose]
  | cPi => exact eval_cPiProg _ _ _
  | gate g =>
    show Program.eval _ [gI g (Function.Embedding.refl _)] = g.mat
    rw [eval_gI, embed_refl]
  | rz φ => exact eval_rzProg φ _

/-- `EIGFILTER.queries`' predicate. -/
def qpred (m n : ℕ) : ∀ k, EIGFILTER.Sym (m + 2) (1 + n) k → Bool := fun _ g => match g with
  | .U => true | .Udag => true | .cU => true | .cUdag => true | _ => false

theorem queries_eq_count {N : ℕ} (C : Circuit (EIGFILTER.Sym (m + 2) (1 + n)) N) :
    EIGFILTER.queries C = Circuit.count (qpred m n) C := by
  unfold EIGFILTER.queries Circuit.count
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  cases g <;> rfl

theorem queries_fsym (k : ℕ) (g : EIGFILTER.Sym (m + 2) (1 + n) k) :
    Program.queries (fsym m n k g) = 5 * if qpred m n k g then 1 else 0 := by
  cases g with
  | U => exact queries_h1Prog
  | Udag =>
    rw [fsym, queries_dagger, queries_h1Prog]
    rfl
  | cU => exact queries_cH1Prog
  | cUdag =>
    rw [fsym, queries_dagger, queries_cH1Prog]
    rfl
  | cPi =>
    show Program.queries (cPiProg _ _) = 0
    unfold cPiProg
    simp only [queries_append, queries_ofCircuit]
    rfl
  | gate g => rfl
  | rz φ => rfl

theorem queries_subst_fsym {N : ℕ} (C : Circuit (EIGFILTER.Sym (m + 2) (1 + n)) N) :
    Program.queries (EIGFILTER.subst (fsym m n) C) = 5 * EIGFILTER.queries C := by
  unfold Program.queries
  rw [EIGFILTER.count_subst, queries_eq_count]
  induction C with
  | nil => rfl
  | cons i C ih =>
    have h := queries_fsym (m := m) (n := n) i.arity i.gate
    unfold Program.queries at h
    rw [List.map_cons, List.sum_cons, ih, h]
    unfold Circuit.count
    rw [List.countP_cons]
    ring

end

end QCertBench.LTQLSP
