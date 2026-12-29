import QAlgLib.LIUQSVTSIM.Ladder
import QAlgLib.LIUQSVTSIM.Amp

/-!
# LIUQSVTSIM: the circuit of Lemma 3

The amplified circuit `B R B† R B` over the letters of the statement, with a shared register of
`1 + (a + 1)` clean work qubits.
* `letterC`: each letter of item `QEVT`'s circuit. `C_ΠNOT` is a ladder with `a` controls (`embed_piW`);
  a controlled phase gate is two rotations and two `CNOT` gates (`eval_crzL`).
* `baseC`: the circuit of `baseOp`. `reflC`: `R = e^{i(π/2)(2Π−I)}` as two ladders with `a + 2` controls
  and one rotation (GSLW Fig. 1b). `ampC`: the whole circuit, with `B†` the inverse circuit.
* `counts_ampC`: `3N` queries, `6N + 2` rotations, at most `24aN + 12N + 16a + 51` Clifford and Toffoli
  gates, for `N = |L| + 1` steps.
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix QAlgLib.CIRCUIT QAlgLib.QSVT QAlgLib.QEVT
open QAlgLib.EXACTUNIV (J)
open QAlgLib.BLOCKENC (zeroProj zeroIn)
open QAlgLib.MCGATE (CleanImpl substW sumEmb)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a n N : ℕ}

/-! ### General facts -/

theorem cleanImpl_castAdd {G : ℕ → Type} (I : ∀ k, G k → Op k) {k : ℕ} (w : ℕ) (D : Circuit G k) :
    CleanImpl I (Circuit.mapWires (Fin.castAddEmb w) D) (Circuit.eval I D) := by
  rw [MCGATE.cleanImpl_iff_J, AE.eval_mapWires, CTMODEL.embed_castAdd_mul_J]

/-- One letter on its own wires. -/
def oneL {G : ℕ → Type} {k : ℕ} (g : G k) : Circuit G k :=
  [⟨g, Function.Embedding.refl _⟩]

theorem eval_oneL {G : ℕ → Type} (I : ∀ k, G k → Op k) {k : ℕ} (g : G k) :
    Circuit.eval I (oneL g) = I k g := by
  rw [oneL, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
  exact embed_refl _

/-- If `V` implements `R` with the last `l` of its wires clean, these wires join the work register. -/
theorem cleanImpl_regroup {G : ℕ → Type} (I : ∀ k, G k → Op k) {k l w : ℕ}
    {D : Circuit G ((k + l) + w)} {V : Op (k + l)} {R : Op k} (h : CleanImpl I D V)
    (h' : V * J k l = J k l * R) : CleanImpl I (Circuit.mapWires (assocW k l w) D) R := by
  rw [MCGATE.cleanImpl_iff_J, AE.eval_mapWires, ← implementsWithin_zero_iff]
  have h1 := implementsWithin_regroup
    (implementsWithin_zero_iff.2 ((MCGATE.cleanImpl_iff_J I D V).1 h)) (implementsWithin_zero_iff.2 h')
  rwa [add_zero] at h1

/-! ### `C_ΠNOT` -/

/-- The wires of `C_ΠNOT`'s ladder: control `i` on ancilla `i`, the target on the first wire. -/
def piW (a n : ℕ) : Fin (a + 1) ↪ Fin (1 + (a + n)) where
  toFun := Fin.addCases (fun i : Fin a => Fin.natAdd 1 (Fin.castAdd n i))
    (fun j : Fin 1 => Fin.castAdd (a + n) j)
  inj' := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;> intro h
    · have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      exact congrArg _ (Fin.ext (by omega))
    · have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      have := j.isLt
      omega
    · have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      have := i.isLt
      omega
    · rw [Subsingleton.elim i j]

theorem piW_castAdd (i : Fin a) : piW a n (Fin.castAdd 1 i) = Fin.natAdd 1 (Fin.castAdd n i) :=
  Fin.addCases_left (motive := fun _ => Fin (1 + (a + n)))
    (left := fun i => Fin.natAdd 1 (Fin.castAdd n i)) (right := fun j => Fin.castAdd (a + n) j) i

theorem piW_natAdd (j : Fin 1) : piW a n (Fin.natAdd a j) = Fin.castAdd (a + n) j :=
  Fin.addCases_right (motive := fun _ => Fin (1 + (a + n)))
    (left := fun i => Fin.natAdd 1 (Fin.castAdd n i)) (right := fun j => Fin.castAdd (a + n) j) j

theorem append_comp_piW (b : Qubits 1) (r : Qubits (a + n)) :
    Fin.append b r ∘ piW a n = Fin.append (fun i => r (Fin.castAdd n i)) b := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Function.comp_apply, piW_castAdd, Fin.append_right, Fin.append_left]
  · rw [Function.comp_apply, piW_natAdd, Fin.append_left, Fin.append_right]

theorem agree_piW_iff (b b' : Qubits 1) (r r' : Qubits (a + n)) :
    Agree (piW a n) (Fin.append b r) (Fin.append b' r') ↔
      ∀ i, r (Fin.natAdd a i) = r' (Fin.natAdd a i) := by
  constructor
  · intro h i
    have h1 := h (Fin.natAdd 1 (Fin.natAdd a i)) fun j => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [piW_castAdd]
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        have := j.isLt
        omega
      · rw [piW_natAdd]
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        have := j.isLt
        omega
    rwa [Fin.append_right, Fin.append_right] at h1
  · intro h j hj
    refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) j hj
    · exact absurd (piW_natAdd i) (hi (Fin.natAdd a i))
    · refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) i hi
      · exact absurd (piW_castAdd i) (hi (Fin.castAdd 1 i))
      · rw [Fin.append_right, Fin.append_right, h i]

theorem zeroProj_apply (r r' : Qubits (a + n)) :
    zeroProj a n r r' = if r = r' ∧ (fun i => r (Fin.castAdd n i)) = (0 : Qubits a) then 1 else 0 := by
  have h1 : zeroIn a n = Jd (Fin.natAddEmb a) := by
    ext z y
    show tensor (ket (0 : Qubits a)) (ket y) z = _
    rw [tensor_ket, ket_apply, Jd_apply]
    have h : Fin.append (0 : Qubits a) y = fill (Fin.natAddEmb a) y := by
      refine (eq_fill_iff _ _ _).2 ⟨fun j hj => ?_, funext fun i => Fin.append_right _ _ _⟩
      refine Fin.addCases (fun i _ => ?_) (fun i hj => absurd rfl (hj i)) j hj
      rw [Fin.append_left]
      rfl
    rw [h]
  have h2 : Agree (Fin.natAddEmb a) r 0 ↔ (fun i => r (Fin.castAdd n i)) = (0 : Qubits a) := by
    constructor
    · intro h
      funext i
      refine h (Fin.castAdd n i) fun j e => ?_
      have := congrArg Fin.val e
      simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at this
      have := i.isLt
      omega
    · intro h j hj
      refine Fin.addCases (fun i _ => ?_) (fun i hj => absurd rfl (hj i)) j hj
      exact congrFun h i
  rw [zeroProj, h1, Jd_mul_conjTranspose_apply]
  simp only [h2]

/-- **`C_ΠNOT` is an `X` on the first wire, controlled by `|0^a⟩` on the ancillas.** -/
theorem embed_piW (a n : ℕ) :
    embed (piW a n) (MCGATE.mctrlOn (0 : Qubits a) (op1 pauliXMat)) = cNot (zeroProj a n) := by
  ext z z'
  obtain ⟨b, r, rfl⟩ : ∃ (b : Qubits 1) (r : Qubits (a + n)), z = Fin.append b r :=
    ⟨_, _, (MCGATE.append_data_work z).symm⟩
  obtain ⟨b', r', rfl⟩ : ∃ (b : Qubits 1) (r : Qubits (a + n)), z' = Fin.append b r :=
    ⟨_, _, (MCGATE.append_data_work z').symm⟩
  rw [embed_apply, append_comp_piW, append_comp_piW, MCGATE.mctrlOn, cNot_eq, cNotCore, reindex_apply,
    reindex_apply, submatrix_apply, submatrix_apply, MCGATE.appendEquiv_symm_append,
    MCGATE.appendEquiv_symm_append, MCGATE.appendEquiv_symm_append, MCGATE.appendEquiv_symm_append,
    Matrix.add_apply, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply, kroneckerMap_apply,
    kroneckerMap_apply, Matrix.sub_apply, Matrix.sub_apply, zeroProj_apply]
  have hsplit : r = r' ↔ (fun i => r (Fin.castAdd n i)) = (fun i => r' (Fin.castAdd n i)) ∧
      ∀ i, r (Fin.natAdd a i) = r' (Fin.natAdd a i) := by
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨h1, h2⟩
      funext i
      exact Fin.addCases (fun i => congrFun h1 i) h2 i
  have hproj : ∀ p p' : Qubits a, proj (0 : Qubits a) p p' = if p = p' ∧ p = 0 then 1 else 0 := by
    intro p p'
    rw [proj, single_apply]
    exact if_congr ⟨fun h => ⟨h.1.symm.trans h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.2.symm.trans h.1⟩⟩
      rfl rfl
  simp only [agree_piW_iff, hproj, one_apply, hsplit]
  generalize (fun i => r (Fin.castAdd n i)) = p
  generalize (fun i => r' (Fin.castAdd n i)) = p'
  by_cases h1 : ∀ i, r (Fin.natAdd a i) = r' (Fin.natAdd a i)
  · by_cases h2 : p = p'
    · subst h2
      by_cases h3 : p = 0
      · simp [h1, h3]
      · simp [h1, h3]
    · simp [h1, h2]
  · simp [h1]

/-! ### The controlled phase gate -/

theorem x_rzM_x (φ : ℝ) : op1 pauliXMat * rzM φ * op1 pauliXMat = rzM (-φ) := by
  rw [rzM, rzM, ← op1_mul, ← op1_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QSPCHAR.phase, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The controlled phase gate as two rotations on the target and two `CNOT` gates. -/
def crzL (a n : ℕ) (φ₀ φ₁ : ℝ) : Circuit (Sym a n) (1 + 1) :=
  [⟨Sym.rz ((φ₀ + φ₁) / 2), Fin.natAddEmb 1⟩, ⟨Sym.CNOT, Function.Embedding.refl _⟩,
    ⟨Sym.rz ((φ₀ - φ₁) / 2), Fin.natAddEmb 1⟩, ⟨Sym.CNOT, Function.Embedding.refl _⟩]

theorem eval_crzL (U : Op (a + n)) (φ₀ φ₁ : ℝ) :
    Circuit.eval (Sym.mat U) (crzL a n φ₀ φ₁) = crzMat φ₀ φ₁ := by
  have h1 : Circuit.eval (Sym.mat U) (crzL a n φ₀ φ₁) =
      controlled (op1 pauliXMat) * embed (Fin.natAddEmb 1) (rzM ((φ₀ - φ₁) / 2)) *
        controlled (op1 pauliXMat) * embed (Fin.natAddEmb 1) (rzM ((φ₀ + φ₁) / 2)) := by
    rw [crzL, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons,
      Circuit.eval_nil, Matrix.one_mul]
    simp only [Instr.eval, embed_refl]
    rfl
  have hX : op1 pauliXMat * rzM ((φ₀ - φ₁) / 2) * op1 pauliXMat * rzM ((φ₀ + φ₁) / 2) =
      rzM φ₀ * rzM (φ₁ - φ₀) := by
    rw [x_rzM_x, rzM_mul_rzM, rzM_mul_rzM]
    congr 1
    ring
  have hI : rzM ((φ₀ - φ₁) / 2) * rzM ((φ₀ + φ₁) / 2) = rzM φ₀ := by
    rw [rzM_mul_rzM]
    congr 1
    ring
  have p00 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have p01 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 0, 1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have p10 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have p11 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 0, 1] = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hz : ∀ B : Op 1, QSP.anc (0 : Matrix (Fin 2) (Fin 2) ℂ) B = 0 := by
    intro B
    ext x y
    rw [QSP.anc_apply]
    simp [op1]
  rw [h1, crzMat_eq, QUBSIM.embed_natAdd_eq_anc, QUBSIM.embed_natAdd_eq_anc,
    QUBSIM.embed_natAdd_eq_anc, QSP.controlled_eq_anc, QSP.controlled_eq_anc]
  simp only [Matrix.mul_add, Matrix.add_mul, QSP.anc_mul, Matrix.one_mul, Matrix.mul_one, p00, p01,
    p10, p11, hz, hX, hI, add_zero, zero_add]

/-! ### The letters of item `QEVT`'s circuit -/

/-- **Each letter of item `QEVT`'s circuit**, on its wires and the work register. -/
def letterC (a n : ℕ) : ∀ k, QEVT.Sym a n k → Circuit (Sym a n) (k + (1 + (a + 1)))
  | _, .U => Circuit.mapWires (Fin.castAddEmb _) (oneL Sym.U)
  | _, .Udag => Circuit.mapWires (Fin.castAddEmb _) (oneL Sym.Udag)
  | _, .cU => Circuit.mapWires (Fin.castAddEmb _) (oneL Sym.cU)
  | _, .cPi => Circuit.mapWires (sumEmb (piW a n) (Fin.castLEEmb (by omega))) (toffL a n a)
  | _, .H => Circuit.mapWires (Fin.castAddEmb _) (oneL Sym.H)
  | _, .crz φ₀ φ₁ => Circuit.mapWires (Fin.castAddEmb _) (crzL a n φ₀ φ₁)

theorem cleanImpl_letterC (U : Op (a + n)) : ∀ (k : ℕ) (g : QEVT.Sym a n k),
    CleanImpl (Sym.mat U) (letterC a n k g) (QEVT.Sym.mat U k g)
  | _, .U => by
    have h := cleanImpl_castAdd (Sym.mat U) (1 + (a + 1)) (oneL (Sym.U (a := a) (n := n)))
    rwa [eval_oneL] at h
  | _, .Udag => by
    have h := cleanImpl_castAdd (Sym.mat U) (1 + (a + 1)) (oneL (Sym.Udag (a := a) (n := n)))
    rwa [eval_oneL] at h
  | _, .cU => by
    have h := cleanImpl_castAdd (Sym.mat U) (1 + (a + 1)) (oneL (Sym.cU (a := a) (n := n)))
    rwa [eval_oneL] at h
  | _, .cPi => by
    have h := MCGATE.cleanImpl_place (Sym.mat U) (piW a n)
      (Fin.castLEEmb (by omega : a - 1 ≤ 1 + (a + 1))) (cleanImpl_toffL U a)
    rwa [embed_piW] at h
  | _, .H => by
    have h := cleanImpl_castAdd (Sym.mat U) (1 + (a + 1)) (oneL (Sym.H (a := a) (n := n)))
    rwa [eval_oneL] at h
  | _, .crz φ₀ φ₁ => by
    have h := cleanImpl_castAdd (Sym.mat U) (1 + (a + 1)) (crzL a n φ₀ φ₁)
    rwa [eval_crzL] at h

/-! ### The circuit -/

/-- **The circuit of `baseOp`**: Hadamards, `S` on `c`, the core, Hadamards. -/
def baseC (a n : ℕ) (φN : ℝ) (L : List (ℝ × ℝ)) :
    Circuit (Sym a n) ((1 + (1 + (a + n))) + (1 + (a + 1))) :=
  substW (letterC a n) hads ++ Circuit.mapWires (Fin.castAddEmb _) [⟨Sym.S, wC a n⟩] ++
    substW (letterC a n) (core φN L) ++ substW (letterC a n) hads

theorem cleanImpl_baseC (U : Op (a + n)) (φN : ℝ) (L : List (ℝ × ℝ)) :
    CleanImpl (Sym.mat U) (baseC a n φN L) (baseOp U φN L) := by
  have hS := cleanImpl_castAdd (Sym.mat U) (1 + (a + 1))
    ([⟨Sym.S, wC a n⟩] : Circuit (Sym a n) (1 + (1 + (a + n))))
  have e : Circuit.eval (Sym.mat U) ([⟨Sym.S, wC a n⟩] : Circuit (Sym a n) (1 + (1 + (a + n)))) =
      embed (wC a n) sMat := by
    rw [Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
    rfl
  rw [e] at hS
  have hsub := fun {N : ℕ} (C : Circuit (QEVT.Sym a n) N) =>
    MCGATE.cleanImpl_substW (QEVT.Sym.mat U) (Sym.mat U) (letterC a n) (cleanImpl_letterC U) C
  have h := MCGATE.cleanImpl_append _ (MCGATE.cleanImpl_append _ (MCGATE.cleanImpl_append _
    (hsub hads) hS) (hsub (core φN L))) (hsub hads)
  have e2 : baseOp U φN L = Circuit.eval (QEVT.Sym.mat U) hads *
      (Circuit.eval (QEVT.Sym.mat U) (core φN L) * (embed (wC a n) sMat *
        Circuit.eval (QEVT.Sym.mat U) hads)) := by
    rw [baseOp, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e2]
  exact h

theorem baseOp_mem_unitaryGroup {U : Op (a + n)} (hU : U ∈ unitaryGroup (Qubits (a + n)) ℂ) (φN : ℝ)
    (L : List (ℝ × ℝ)) : baseOp U φN L ∈ unitaryGroup (Qubits (1 + (1 + (a + n)))) ℂ :=
  mul_mem (mul_mem (mul_mem (Circuit.eval_mem_unitaryGroup _ (sym_unitary hU) _)
    (Circuit.eval_mem_unitaryGroup _ (sym_unitary hU) _))
    (embed_mem_unitaryGroup _ (gates_unitary 1 (Gate.phase (Real.pi / 2))).1))
    (Circuit.eval_mem_unitaryGroup _ (sym_unitary hU) _)

/-- The ladder with `a + 2` controls: `c`, `b` and the ancillas of `U`. -/
def ladderR (a n : ℕ) : Circuit (Sym a n) ((a + 2 + 1) + (a + 1)) :=
  toffL a n (a + 2)

/-- **The circuit of `reflOp (π/2)`** (GSLW Fig. 1b): the ladder with `a + 2` controls, whose target is
the first work qubit, a rotation there, and the ladder again. -/
def reflC (a n : ℕ) : Circuit (Sym a n) ((1 + (1 + (a + n))) + (1 + (a + 1))) :=
  Circuit.mapWires (sumEmb (ancW a n) (Function.Embedding.refl _))
    (Circuit.mapWires (assocW (a + 2) 1 (a + 1))
      (ladderR a n ++ Circuit.mapWires (Fin.castAddEmb (a + 1))
        [⟨Sym.rz (Real.pi / 2), AA.wire (Fin.last (a + 2))⟩] ++ ladderR a n))

theorem cleanImpl_reflC (U : Op (a + n)) :
    CleanImpl (Sym.mat U) (reflC a n) (reflOp a n (Real.pi / 2)) := by
  refine MCGATE.cleanImpl_place _ _ _ ?_
  have hl : CleanImpl (Sym.mat U) (ladderR a n) (MCGATE.mctrlOn (0 : Qubits (a + 2)) (op1 pauliXMat)) :=
    cleanImpl_toffL U (a + 2)
  have hr := cleanImpl_castAdd (Sym.mat U) (a + 1)
    ([⟨Sym.rz (Real.pi / 2), AA.wire (Fin.last (a + 2))⟩] : Circuit (Sym a n) (a + 2 + 1))
  have e : Circuit.eval (Sym.mat U)
      ([⟨Sym.rz (Real.pi / 2), AA.wire (Fin.last (a + 2))⟩] : Circuit (Sym a n) (a + 2 + 1)) =
      embed (AA.wire (Fin.last (a + 2))) (op1 (EXACTAMP.rzMat (Real.pi / 2))) := by
    rw [Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
    show embed _ (Sym.mat U 1 (.rz (Real.pi / 2))) = _
    rw [mat_rz]
    rfl
  rw [e] at hr
  have h := MCGATE.cleanImpl_append _ (MCGATE.cleanImpl_append _ hl hr) hl
  refine cleanImpl_regroup _ h ?_
  rw [← Matrix.mul_assoc]
  exact EXACTAMP.toff_rz_toff (a + 2) (Real.pi / 2)

/-- The inverse letters. -/
def symAdj (a n : ℕ) : ∀ k, Sym a n k → Sym a n k
  | _, .U => .Udag
  | _, .Udag => .U
  | _, .cU => .cUdag
  | _, .cUdag => .cU
  | _, .H => .H
  | _, .S => .Sdag
  | _, .Sdag => .S
  | _, .X => .X
  | _, .CNOT => .CNOT
  | _, .Tof => .Tof
  | _, .rz φ => .rz (-φ)

theorem mat_symAdj (U : Op (a + n)) : ∀ (k : ℕ) (g : Sym a n k),
    Sym.mat U k (symAdj a n k g) = (Sym.mat U k g)ᴴ
  | _, .U => rfl
  | _, .Udag => (conjTranspose_conjTranspose U).symm
  | _, .cU => (controlled_conjTranspose U).symm
  | _, .cUdag => by
    show controlled U = (controlled Uᴴ)ᴴ
    rw [controlled_conjTranspose, conjTranspose_conjTranspose]
  | _, .H => (gates_unitary 1 Gate.H).2
  | _, .S => by
    show op1 (phaseMat (-(Real.pi / 2))) = (op1 (phaseMat (Real.pi / 2)))ᴴ
    rw [← op1_conjTranspose, phaseMat_conjTranspose]
  | _, .Sdag => by
    show op1 (phaseMat (Real.pi / 2)) = (op1 (phaseMat (-(Real.pi / 2))))ᴴ
    rw [← op1_conjTranspose, phaseMat_conjTranspose, neg_neg]
  | _, .X => (gates_unitary 1 Gate.X).2
  | _, .CNOT => (gates_unitary (1 + 1) (Gate.ctrl Gate.X)).2
  | _, .Tof => (gates_unitary (1 + (1 + 1)) (Gate.ctrl (Gate.ctrl Gate.X))).2
  | _, .rz φ => by
    show rzM (-φ) = (rzM φ)ᴴ
    have h1 : (rzM φ)ᴴ * rzM φ = 1 := mem_unitaryGroup_iff'.1 (rzM_mem_unitaryGroup φ)
    have h2 : rzM φ * rzM (-φ) = 1 := by
      rw [rzM_mul_rzM, add_neg_cancel, rzM, neg_zero]
      rw [show QSPCHAR.phase 0 = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [QSPCHAR.phase], op1_one]
    calc rzM (-φ) = (rzM φ)ᴴ * rzM φ * rzM (-φ) := by rw [h1, Matrix.one_mul]
      _ = (rzM φ)ᴴ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

/-- **The amplified circuit** `B R B† R B`. -/
def ampC (a n : ℕ) (φN : ℝ) (L : List (ℝ × ℝ)) :
    Circuit (Sym a n) ((1 + (1 + (a + n))) + (1 + (a + 1))) :=
  baseC a n φN L ++ reflC a n ++ Circuit.inverse (symAdj a n) (baseC a n φN L) ++ reflC a n ++
    baseC a n φN L

theorem cleanImpl_ampC {U : Op (a + n)} (hU : U ∈ unitaryGroup (Qubits (a + n)) ℂ) (φN : ℝ)
    (L : List (ℝ × ℝ)) : CleanImpl (Sym.mat U) (ampC a n φN L) (ampOf (baseOp U φN L)) := by
  have hB := cleanImpl_baseC U φN L
  have hR := cleanImpl_reflC U
  have hB' := MCGATE.cleanImpl_inverse (Sym.mat U) (symAdj a n) (mat_mem_unitaryGroup hU)
    (mat_symAdj U) (baseOp_mem_unitaryGroup hU φN L) hB
  have h := MCGATE.cleanImpl_append _ (MCGATE.cleanImpl_append _ (MCGATE.cleanImpl_append _
    (MCGATE.cleanImpl_append _ hB hR) hB') hR) hB
  have e : ampOf (baseOp U φN L) = baseOp U φN L * (reflOp a n (Real.pi / 2) *
      ((baseOp U φN L)ᴴ * (reflOp a n (Real.pi / 2) * baseOp U φN L))) := by
    simp only [ampOf, Matrix.mul_assoc]
  rw [e]
  exact h

/-! ### Its counts -/

/-- A sum of costs over a circuit of item `QEVT`, by the counts of its letters. -/
theorem sum_cost (c : ∀ k, QEVT.Sym a n k → ℕ) {u p h r : ℕ} (hU : c _ .U = u) (hUd : c _ .Udag = u)
    (hcU : c _ .cU = u) (hPi : c _ .cPi = p) (hH : c _ .H = h) (hr : ∀ φ₀ φ₁, c _ (.crz φ₀ φ₁) = r)
    (C : Circuit (QEVT.Sym a n) N) : (C.map fun i => c i.arity i.gate).sum =
      (QEVT.countU C + QEVT.countUdag C + countCU C) * u + QEVT.countPi C * p + countH C * h +
        countCrz C * r := by
  induction C with
  | nil =>
    simp [QEVT.countU, QEVT.countUdag, countCU, QEVT.countPi, countH, countCrz, Circuit.count]
  | cons i C ih =>
    obtain ⟨g, w⟩ := i
    rw [List.map_cons, List.sum_cons, ih]
    cases g <;>
      simp [QEVT.countU, QEVT.countUdag, countCU, QEVT.countPi, countH, countCrz, Circuit.count, hU,
        hUd, hcU, hPi, hH, hr] <;> ring

theorem count_mapWires' {G : ℕ → Type} (p : ∀ k, G k → Bool) {l : ℕ} (f : Fin l ↪ Fin N)
    (C : Circuit G l) : Circuit.count p (Circuit.mapWires f C) = Circuit.count p C :=
  AE.count_mapWires p f C

/-- The counts of `baseC` in one of the three kinds, from the costs of the letters. -/
theorem count_baseC (q : ∀ k, Sym a n k → Bool) {u p h r s : ℕ}
    (hU : Circuit.count q (letterC a n _ .U) = u) (hUd : Circuit.count q (letterC a n _ .Udag) = u)
    (hcU : Circuit.count q (letterC a n _ .cU) = u) (hPi : Circuit.count q (letterC a n _ .cPi) = p)
    (hH : Circuit.count q (letterC a n _ .H) = h)
    (hr : ∀ φ₀ φ₁, Circuit.count q (letterC a n _ (.crz φ₀ φ₁)) = r)
    (hS : Circuit.count q (oneL (Sym.S (a := a) (n := n))) = s) (φN : ℝ) (L : List (ℝ × ℝ)) :
    Circuit.count q (baseC a n φN L) =
      (L.length + 1) * u + 2 * (L.length + 1) * p + 4 * h + (L.length + 1) * r + s := by
  have hsub := fun {N : ℕ} (C : Circuit (QEVT.Sym a n) N) =>
    (MCGATE.count_substW (letterC a n) C q).trans
      (sum_cost (fun k g => Circuit.count q (letterC a n k g)) hU hUd hcU hPi hH hr C)
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := counts_core (a := a) (s := n) φN L
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := counts_hads (a := a) (s := n)
  have hS' : Circuit.count q (Circuit.mapWires (Fin.castAddEmb (1 + (a + 1)))
      ([⟨Sym.S, wC a n⟩] : Circuit (Sym a n) (1 + (1 + (a + n))))) = s := by
    rw [← hS, count_mapWires']
    rfl
  rw [baseC, count_append, count_append, count_append, hS', hsub, hsub, c1, c2, c3, c4, c5, d1, d2,
    d3, d4, d5]
  ring

theorem count_inverse (q : ∀ k, Sym a n k → Bool) (hq : ∀ k g, q k (symAdj a n k g) = q k g)
    (C : Circuit (Sym a n) N) : Circuit.count q (Circuit.inverse (symAdj a n) C) = Circuit.count q C := by
  simp only [Circuit.count, Circuit.inverse, List.countP_reverse, List.countP_map]
  congr 1
  funext i
  exact hq i.arity i.gate

theorem count_reflC (q : ∀ k, Sym a n k → Bool) : Circuit.count q (reflC a n) =
    2 * Circuit.count q (toffL a n (a + 2)) +
      Circuit.count q (oneL (Sym.rz (a := a) (n := n) (Real.pi / 2))) := by
  have h : Circuit.count q (Circuit.mapWires (Fin.castAddEmb (a + 1))
      ([⟨Sym.rz (Real.pi / 2), AA.wire (Fin.last (a + 2))⟩] : Circuit (Sym a n) (a + 2 + 1))) =
      Circuit.count q (oneL (Sym.rz (a := a) (n := n) (Real.pi / 2))) := by
    rw [count_mapWires']
    rfl
  rw [reflC, count_mapWires', count_mapWires', count_append, count_append, h,
    show Circuit.count q (ladderR a n) = Circuit.count q (toffL a n (a + 2)) from rfl]
  ring

/-- **The counts of the circuit**, for `N = |L| + 1` steps. -/
theorem counts_ampC (a n : ℕ) (φN : ℝ) (L : List (ℝ × ℝ)) :
    queries (ampC a n φN L) = 3 * (L.length + 1) ∧
      cliffordToffoli (ampC a n φN L) ≤
        24 * a * (L.length + 1) + 12 * (L.length + 1) + 16 * a + 51 ∧
      rotations (ampC a n φN L) = 6 * (L.length + 1) + 2 := by
  have hadj : ∀ (q : ∀ k, Sym a n k → Bool), (∀ k g, q k (symAdj a n k g) = q k g) →
      Circuit.count q (ampC a n φN L) =
        3 * Circuit.count q (baseC a n φN L) + 2 * Circuit.count q (reflC a n) := by
    intro q hq
    rw [ampC, count_append, count_append, count_append, count_append, count_inverse q hq]
    ring
  obtain ⟨t1, t2, t3⟩ := counts_toffL a n a
  obtain ⟨r1, r2, r3⟩ := counts_toffL a n (a + 2)
  have hPi : ∀ q : ∀ k, Sym a n k → Bool,
      Circuit.count q (letterC a n _ .cPi) = Circuit.count q (toffL a n a) :=
    fun q => count_mapWires' q _ _
  refine ⟨?_, ?_, ?_⟩
  · have hb := count_baseC (a := a) (n := n) (fun k g => Sym.isQuery k g) (u := 1) (p := 0) (h := 0)
      (r := 0) (s := 0) rfl rfl rfl ((hPi _).trans t1) rfl (fun _ _ => rfl) rfl φN L
    have hr := count_reflC (a := a) (n := n) (fun k g => Sym.isQuery k g)
    rw [show Circuit.count (fun k g => Sym.isQuery k g) (toffL a n (a + 2)) = 0 from r1,
      show Circuit.count (fun k g => Sym.isQuery k g) (oneL (Sym.rz (a := a) (n := n) (Real.pi / 2))) = 0
        from rfl] at hr
    show Circuit.count (fun k g => Sym.isQuery k g) (ampC a n φN L) = _
    rw [hadj _ (fun k g => by cases g <;> rfl), hb, hr]
    ring
  · have hb := count_baseC (a := a) (n := n) (fun k g => Sym.isCliffordToffoli k g) (u := 0)
      (p := cliffordToffoli (toffL a n a)) (h := 1) (r := 2) (s := 1) rfl rfl rfl (hPi _) rfl
      (fun _ _ => rfl) rfl φN L
    have hr := count_reflC (a := a) (n := n) (fun k g => Sym.isCliffordToffoli k g)
    rw [show Circuit.count (fun k g => Sym.isCliffordToffoli k g) (toffL a n (a + 2)) =
        cliffordToffoli (toffL a n (a + 2)) from rfl,
      show Circuit.count (fun k g => Sym.isCliffordToffoli k g)
        (oneL (Sym.rz (a := a) (n := n) (Real.pi / 2))) = 0 from rfl] at hr
    show Circuit.count (fun k g => Sym.isCliffordToffoli k g) (ampC a n φN L) ≤ _
    rw [hadj _ (fun k g => by cases g <;> rfl), hb, hr]
    have h1 : 2 * (L.length + 1) * cliffordToffoli (toffL a n a) ≤
        2 * (L.length + 1) * (4 * a + 1) := Nat.mul_le_mul_left _ t2
    have h2 : 2 * (L.length + 1) * (4 * a + 1) = 8 * a * (L.length + 1) + 2 * (L.length + 1) := by
      ring
    have h3 : 24 * a * (L.length + 1) = 3 * (8 * a * (L.length + 1)) := by ring
    rw [h3]
    omega
  · have hb := count_baseC (a := a) (n := n) (fun k g => Sym.isRotation k g) (u := 0) (p := 0) (h := 0)
      (r := 2) (s := 0) rfl rfl rfl ((hPi _).trans t3) rfl (fun _ _ => rfl) rfl φN L
    have hr := count_reflC (a := a) (n := n) (fun k g => Sym.isRotation k g)
    rw [show Circuit.count (fun k g => Sym.isRotation k g) (toffL a n (a + 2)) = 0 from r3,
      show Circuit.count (fun k g => Sym.isRotation k g) (oneL (Sym.rz (a := a) (n := n) (Real.pi / 2))) = 1
        from rfl] at hr
    show Circuit.count (fun k g => Sym.isRotation k g) (ampC a n φN L) = _
    rw [hadj _ (fun k g => by cases g <;> rfl), hb, hr]
    ring

end

end QAlgLib.LIUQSVTSIM
