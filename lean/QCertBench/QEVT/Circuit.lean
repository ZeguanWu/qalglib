import QCertBench.QEVT.Branch
import QCertBench.QUBSIM.Program
import QCertBench.AE.Program
import QCertBench.CIRCUIT.Main
import QCertBench.QUBITIZATION.Basic
import QCertBench.QSPCHAR.Thm3

/-!
# QEVT: the circuit (`ITEM.md`, D2)

The proof's `(H ⊗ H ⊗ I)U_{Φ^{(c)}}(H ⊗ H ⊗ I)` on `1 + (1 + (a + s))` qubits: the control `c` (wire `0`),
the ancilla `b` of Corollary 18 (wire `1`), the register of `U`.
* `gadget φ₀ φ₁`: `C_ΠNOT`, `∑_c |c⟩⟨c| ⊗ e^{−iφ_cσ_z}`, `C_ΠNOT`; on `|c⟩|b⟩v` it is
  `|c⟩|b⟩e^{(−1)^b iφ_c(2Π−I)}v` (Figure 1b, 1c; `act_gadget`).
* `core φN L`: step `0` is controlled `U` with the phase `φ_N` on `c = 1` and `0` on `c = 0`; then one step
  per pair `(ψ_j, φ_j)`, `U†` or `U` and the gadget. On `|1⟩|b⟩v` it is Figure 1d for `U` and the phases
  `φ_1, …, φ_N`, on `|0⟩|b⟩v` Figure 1d for `U†` and `ψ_1, …, ψ_{N−1}` (`act_core`).
* `full`: Hadamards on `c` and `b`, the core, Hadamards; `prog`: the same on `1 + (1 + a) + s` qubits.
* `block_prog`: the block is `¼∑_{c,b}⟨0|W_{c,b}|0⟩`; `counts_prog`, `prog_mem_unitaryGroup`.
-/

namespace QCertBench.QEVT

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QSVT
open scoped InnerProductSpace Kronecker Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

variable {a s : ℕ}

/-! ### Wires of `1 + (1 + (a + s))` qubits -/

/-- The control `c`. -/
def wC (a s : ℕ) : Fin 1 ↪ Fin (1 + (1 + (a + s))) := Fin.castAddEmb (1 + (a + s))

/-- The ancilla `b`. -/
def wB (a s : ℕ) : Fin 1 ↪ Fin (1 + (1 + (a + s))) :=
  (Fin.castAddEmb (a + s)).trans (Fin.natAddEmb 1)

/-- The register of `U`. -/
def wR (a s : ℕ) : Fin (a + s) ↪ Fin (1 + (1 + (a + s))) :=
  (Fin.natAddEmb 1).trans (Fin.natAddEmb 1)

/-- `b` and the register: the wires of `C_ΠNOT`. -/
def wBR (a s : ℕ) : Fin (1 + (a + s)) ↪ Fin (1 + (1 + (a + s))) := Fin.natAddEmb 1

/-- `c` and the register: the wires of controlled `U`. -/
def wCR (a s : ℕ) : Fin (1 + (a + s)) ↪ Fin (1 + (1 + (a + s))) := QUBSIM.liftW (Fin.natAddEmb 1)

/-- `c` and `b`: the wires of the controlled phase gate. -/
def wCB (a s : ℕ) : Fin (1 + 1) ↪ Fin (1 + (1 + (a + s))) := QUBSIM.liftW (Fin.castAddEmb (a + s))

/-- `|c⟩|b⟩v`. -/
def st (c b : Fin 2) (v : State (a + s)) : State (1 + (1 + (a + s))) :=
  tensor (ket ![c]) (tensor (ket ![b]) v)

theorem embed_pow {k n : ℕ} (w : Fin k ↪ Fin n) (M : Op k) (m : ℕ) : embed w (M ^ m) = embed w M ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, embed_one]
  | succ m ih => rw [pow_succ, pow_succ, embed_mul, ih]

theorem act_wR (M : Op (a + s)) (c b : Fin 2) (v : State (a + s)) :
    act (embed (wR a s) M) (st c b v) = st c b (act M v) := by
  rw [wR, embed_trans_natAdd, st, act_reindex_kronecker, act_one, embed_natAddEmb,
    act_reindex_kronecker, act_one]
  rfl

theorem act_wBR (M : Op (1 + (a + s))) (c : Fin 2) (w : State (1 + (a + s))) :
    act (embed (wBR a s) M) (tensor (ket ![c]) w) = tensor (ket ![c]) (act M w) := by
  rw [wBR, embed_natAddEmb, act_reindex_kronecker, act_one]
  rfl

theorem act_wC (M : Op 1) (u : State 1) (w : State (1 + (a + s))) :
    act (embed (wC a s) M) (tensor u w) = tensor (act M u) w := by
  rw [wC, embed_castAddEmb, act_reindex_kronecker, act_one]
  rfl

theorem act_wB (M : Op 1) (u u' : State 1) (v : State (a + s)) :
    act (embed (wB a s) M) (tensor u (tensor u' v)) = tensor u (tensor (act M u') v) := by
  rw [wB, embed_trans_natAdd, act_reindex_kronecker, act_one, embed_castAddEmb,
    act_reindex_kronecker, act_one]
  rfl

/-- **Controlled `U`** on `|c⟩|b⟩v` is `|c⟩|b⟩U^c v`. -/
theorem act_wCR (U : Op (a + s)) (c b : Fin 2) (v : State (a + s)) :
    act (embed (wCR a s) (controlled U)) (st c b v) = st c b (act (U ^ (c : ℕ)) v) := by
  rw [wCR, ← QUBSIM.controlled_embed, st, act_controlled_tensor, ← embed_pow, embed_natAddEmb,
    act_reindex_kronecker, act_one]
  rfl

theorem st_add (c b : Fin 2) (x y : State (a + s)) : st c b (x + y) = st c b x + st c b y := by
  rw [st, st, st, tensor_add_right, tensor_add_right]

theorem st_smul (c b : Fin 2) (z : ℂ) (x : State (a + s)) : st c b (z • x) = z • st c b x := by
  rw [st, st, tensor_smul_right, tensor_smul_right]

theorem st_zero (c b : Fin 2) : st c b (0 : State (a + s)) = 0 := by
  have := st_smul c b (0 : ℂ) (0 : State (a + s))
  simpa using this

/-! ### The controlled phase gate -/

/-- `e^{−iφσ_z}`. -/
def rzM (φ : ℝ) : Op 1 := op1 (QSPCHAR.phase (-φ))

theorem phase_mul_phase (x y : ℝ) : QSPCHAR.phase x * QSPCHAR.phase y = QSPCHAR.phase (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QSPCHAR.phase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

theorem phase_conjTranspose (x : ℝ) : (QSPCHAR.phase x)ᴴ = QSPCHAR.phase (-x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QSPCHAR.phase, conjTranspose_apply, QSPCHAR.conj_exp_phase, QSPCHAR.conj_exp_neg_phase]

theorem rzM_mem_unitaryGroup (φ : ℝ) : rzM φ ∈ unitaryGroup (Qubits 1) ℂ := by
  refine op1_mem_unitaryGroup ?_
  rw [phase_conjTranspose, phase_mul_phase, neg_neg, neg_add_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [QSPCHAR.phase]

theorem rzM_mul_rzM (x y : ℝ) : rzM x * rzM y = rzM (x + y) := by
  rw [rzM, rzM, rzM, ← op1_mul, phase_mul_phase, neg_add]

/-- `∑_c |c⟩⟨c| ⊗ e^{−iφ_cσ_z} = (I ⊗ e^{−iφ₀σ_z}) · controlled e^{−i(φ₁−φ₀)σ_z}`. -/
theorem crzMat_eq (φ₀ φ₁ : ℝ) :
    crzMat φ₀ φ₁ = embed (Fin.natAddEmb 1) (rzM φ₀) * controlled (rzM (φ₁ - φ₀)) := by
  rw [embed_natAddEmb, controlled_eq, reindex_mul_reindex, crzMat]
  congr 1
  rw [mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, rzM_mul_rzM, add_sub_cancel]
  rfl

theorem crzMat_mem_unitaryGroup (φ₀ φ₁ : ℝ) : crzMat φ₀ φ₁ ∈ unitaryGroup (Qubits (1 + 1)) ℂ := by
  rw [crzMat_eq]
  exact mul_mem (embed_mem_unitaryGroup _ (rzM_mem_unitaryGroup _))
    (controlled_mem_unitaryGroup (rzM_mem_unitaryGroup _))

theorem wCB_natAdd : (Fin.natAddEmb 1).trans (wCB a s) = wB a s := by
  ext i
  simp only [wCB, wB, Function.Embedding.trans_apply]
  show (QUBSIM.liftW (Fin.castAddEmb (a + s)) (Fin.natAdd 1 i) : ℕ) = _
  rw [QUBSIM.liftW_right]
  rfl

/-- `e^{−i(−1)^bφ}`. -/
def phs (b : Fin 2) (φ : ℝ) : ℂ := Complex.exp (-((((-1) ^ (b : ℕ) * φ : ℝ) : ℂ) * Complex.I))

theorem act_rzM (φ : ℝ) (b : Fin 2) : act (rzM φ) (ket ![b]) = phs b φ • ket ![b] :=
  act_rz_ket φ b

theorem phs_add (b : Fin 2) (x y : ℝ) : phs b x * phs b y = phs b (x + y) := by
  rw [phs, phs, phs, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The controlled phase gate** on `|c⟩|b⟩v` multiplies by `e^{−i(−1)^bφ_c}`. -/
theorem act_wCB (φ₀ φ₁ : ℝ) (c b : Fin 2) (v : State (a + s)) :
    act (embed (wCB a s) (crzMat φ₀ φ₁)) (st c b v) = st c b (phs b (![φ₀, φ₁] c) • v) := by
  rw [crzMat_eq, embed_mul, act_mul, mul_apply_eq_comp, wCB, ← QUBSIM.controlled_embed, st,
    act_controlled_tensor, ← wCB, ← AE.embed_trans, wCB_natAdd, st_smul]
  fin_cases c
  · have h0 : (![φ₀, φ₁] : Fin 2 → ℝ) 0 = φ₀ := by simp
    simp only [Fin.isValue, Fin.zero_eta, pow_zero, act_one, one_apply_eq_self]
    rw [act_wB, act_rzM, tensor_smul_left, tensor_smul_right, h0]
    rfl
  · have h1 : (![φ₀, φ₁] : Fin 2 → ℝ) 1 = φ₁ := by simp
    simp only [Fin.isValue, Fin.mk_one, pow_one]
    rw [embed_castAddEmb, act_reindex_kronecker, act_one, act_rzM, tensor_smul_left,
      tensor_smul_right, map_smul, act_wB, act_rzM, tensor_smul_left, tensor_smul_right, smul_smul,
      phs_add, sub_add_cancel, h1]
    rfl

/-! ### `C_ΠNOT` and the gadget -/

theorem act_cPi (c b : Fin 2) (x : State (a + s)) :
    act (embed (wBR a s) (cNot (zeroProj a s))) (st c b x) =
      st c (b + 1) (Qp a s x) + st c b ((1 - Qp a s) x) := by
  rw [st, act_wBR, cNot_tensor, tensor_add_right, act_sub', act_one]
  rfl

/-- Figure 1b with the controlled phase of Figure 1c: `C_ΠNOT`, `∑_c |c⟩⟨c| ⊗ e^{−iφ_cσ_z}`, `C_ΠNOT`. -/
def gadget (φ₀ φ₁ : ℝ) : Circuit (Sym a s) (1 + (1 + (a + s))) :=
  [⟨Sym.cPi, wBR a s⟩, ⟨Sym.crz φ₀ φ₁, wCB a s⟩, ⟨Sym.cPi, wBR a s⟩]

theorem eval_gadget (U : Op (a + s)) (φ₀ φ₁ : ℝ) :
    Circuit.eval (Sym.mat U) (gadget φ₀ φ₁) =
      embed (wBR a s) (cNot (zeroProj a s)) * embed (wCB a s) (crzMat φ₀ φ₁) *
        embed (wBR a s) (cNot (zeroProj a s)) := by
  simp [gadget, Circuit.eval, Instr.eval, Sym.mat, Matrix.mul_assoc]

/-- **The gadget** on `|c⟩|b⟩v` is `|c⟩|b⟩e^{(−1)^b iφ_c(2Π−I)}v`. -/
theorem act_gadget (U : Op (a + s)) (φ₀ φ₁ : ℝ) (c b : Fin 2) (v : State (a + s)) :
    act (Circuit.eval (Sym.mat U) (gadget φ₀ φ₁)) (st c b v) =
      st c b (phaseOp (Qp a s) (signPh b (![φ₀, φ₁] c)) v) := by
  have hQ := isStarProjection_Qp (a := a) (s := s)
  set P := Qp a s with hPdef
  have hPP : ∀ w, P (P w) = P w := proj_proj hQ
  have hQQ : ∀ w, P ((1 - P) w) = 0 := proj_compl_proj hQ
  have hQ' : ∀ w, (1 - P) (P w) = 0 := by
    intro w
    simp [hPP]
  have hQ'' : ∀ w, (1 - P) ((1 - P) w) = (1 - P) w := by
    intro w
    have : (1 - P) ((1 - P) w) = (1 - P) w - P ((1 - P) w) := by simp
    rw [this, hQQ, sub_zero]
  rw [eval_gadget, act_mul, act_mul, mul_apply_eq_comp, mul_apply_eq_comp, act_cPi, map_add, act_wCB,
    act_wCB, map_add, act_cPi, act_cPi, map_smul, map_smul, map_smul, map_smul, hPP, hQ', hQQ, hQ'',
    QSVT.add_one_add_one, smul_zero, smul_zero, st_zero, add_zero, zero_add, ← st_add,
    phaseOp_eq _ _ hQ]
  congr 1
  simp only [_root_.add_apply, _root_.smul_apply, phs, signPh]
  rw [QSVT.sign_add_one]
  congr 2
  congr 1
  push_cast
  ring_nf

/-! ### The core -/

/-- The core of the circuit, in time order: step `0` (controlled `U`, the gadget with `0` on `c = 0` and
`φ_N` on `c = 1`), then for each pair `(ψ_j, φ_j)` of the list (the first pair last in time) `U` or `U†`
and the gadget. -/
def core (φN : ℝ) : List (ℝ × ℝ) → Circuit (Sym a s) (1 + (1 + (a + s)))
  | [] => ⟨Sym.cU, wCR a s⟩ :: gadget 0 φN
  | p :: L => core φN L ++
      (⟨if Even (L.length + 1) then Sym.U else Sym.Udag, wR a s⟩ :: gadget p.1 p.2)

/-- The operator the core applies on `|c⟩|b⟩`: Figure 1d for `U` and `φ_1, …, φ_N` on `c = 1`, for `U†`
and `ψ_1, …, ψ_{N−1}` on `c = 0`, with the phases times `(−1)^b`. -/
def W (U : Op (a + s)) (φN : ℝ) (L : List (ℝ × ℝ)) (c b : Fin 2) : State (a + s) →L[ℂ] State (a + s) :=
  if c = 1 then alt (act U) (Qp a s) (Qp a s) ((L.map Prod.snd ++ [φN]).map (signPh b))
  else alt (act Uᴴ) (Qp a s) (Qp a s) ((L.map Prod.fst).map (signPh b))

theorem phaseOp_zero : phaseOp (Qp a s) 0 = 1 := by
  rw [phaseOp_eq _ _ isStarProjection_Qp]
  simp

theorem act_ite (U : Op (a + s)) (h : Prop) [Decidable h] :
    Sym.mat U (a + s) (if h then Sym.U else Sym.Udag) = if h then U else Uᴴ := by
  split_ifs <;> rfl

/-- One step of the core: `U` or `U†` on the register, then the gadget. -/
theorem act_step (U : Op (a + s)) (h : Prop) [Decidable h] (φ₀ φ₁ : ℝ) (c b : Fin 2)
    (x : State (a + s)) :
    act (Circuit.eval (Sym.mat U) (⟨if h then Sym.U else Sym.Udag, wR a s⟩ :: gadget φ₀ φ₁)) (st c b x) =
      st c b (phaseOp (Qp a s) (signPh b (![φ₀, φ₁] c)) (act (if h then U else Uᴴ) x)) := by
  rw [Circuit.eval_cons, act_mul, mul_apply_eq_comp]
  show act (Circuit.eval (Sym.mat U) (gadget φ₀ φ₁))
    (act (embed (wR a s) (Sym.mat U (a + s) (if h then Sym.U else Sym.Udag))) (st c b x)) = _
  rw [act_ite, act_wR, act_gadget]

/-- **The core on `|1⟩|b⟩v`**: Figure 1d for `U` and `φ_1, …, φ_N`. -/
theorem act_core_one (U : Op (a + s)) (φN : ℝ) (L : List (ℝ × ℝ)) (b : Fin 2) (v : State (a + s)) :
    act (Circuit.eval (Sym.mat U) (core φN L)) (st 1 b v) =
      st 1 b (alt (act U) (Qp a s) (Qp a s) ((L.map Prod.snd ++ [φN]).map (signPh b)) v) := by
  have h1 : ∀ x y : ℝ, (![x, y] : Fin 2 → ℝ) 1 = y := fun x y => by simp
  induction L generalizing v with
  | nil =>
    rw [core, Circuit.eval_cons, act_mul, mul_apply_eq_comp]
    show act (Circuit.eval (Sym.mat U) (gadget 0 φN)) (act (embed (wCR a s) (controlled U)) (st 1 b v)) = _
    rw [act_wCR, act_gadget, h1, Fin.val_one, pow_one, List.map_nil, List.nil_append, List.map_cons,
      List.map_nil, alt_cons_even _ _ _ _ (by simp), alt_nil, mul_one]
    rfl
  | cons p L ih =>
    rw [core, Circuit.eval_append, act_mul, mul_apply_eq_comp, ih, act_step, h1]
    simp only [List.map_cons, List.cons_append]
    have hlen : ((L.map Prod.snd ++ [φN]).map (signPh b)).length = L.length + 1 := by simp
    by_cases hL : Even (L.length + 1)
    · rw [alt_cons_even _ _ _ _ (by rwa [hlen]), ite_eq_left hL]
      rfl
    · rw [alt_cons_odd _ _ _ _ (by rwa [hlen]), ite_eq_right hL, star_act]
      rfl

/-- **The core on `|0⟩|b⟩v`**: Figure 1d for `U†` and `ψ_1, …, ψ_{N−1}`. -/
theorem act_core_zero (U : Op (a + s)) (φN : ℝ) (L : List (ℝ × ℝ)) (b : Fin 2) (v : State (a + s)) :
    act (Circuit.eval (Sym.mat U) (core φN L)) (st 0 b v) =
      st 0 b (alt (act Uᴴ) (Qp a s) (Qp a s) ((L.map Prod.fst).map (signPh b)) v) := by
  have h0 : ∀ x y : ℝ, (![x, y] : Fin 2 → ℝ) 0 = x := fun x y => by simp
  induction L generalizing v with
  | nil =>
    rw [core, Circuit.eval_cons, act_mul, mul_apply_eq_comp]
    show act (Circuit.eval (Sym.mat U) (gadget 0 φN)) (act (embed (wCR a s) (controlled U)) (st 0 b v)) = _
    rw [act_wCR, act_gadget, h0, Fin.val_zero, pow_zero, act_one, one_apply_eq_self, signPh, mul_zero,
      phaseOp_zero, List.map_nil, List.map_nil, alt_nil]
  | cons p L ih =>
    rw [core, Circuit.eval_append, act_mul, mul_apply_eq_comp, ih, act_step, h0]
    simp only [List.map_cons]
    have hlen : ((L.map Prod.fst).map (signPh b)).length = L.length := by simp
    by_cases hL : Even L.length
    · have hL' : ¬ Even (L.length + 1) := Nat.not_even_iff_odd.mpr hL.add_one
      rw [alt_cons_even _ _ _ _ (by rwa [hlen]), ite_eq_right hL']
      rfl
    · have hL' : Even (L.length + 1) := (Nat.not_even_iff_odd.mp hL).add_one
      rw [alt_cons_odd _ _ _ _ (by rwa [hlen]), ite_eq_left hL', star_act, conjTranspose_conjTranspose]
      rfl

/-- **The core on `|c⟩|b⟩v`.** -/
theorem act_core (U : Op (a + s)) (φN : ℝ) (L : List (ℝ × ℝ)) (c b : Fin 2) (v : State (a + s)) :
    act (Circuit.eval (Sym.mat U) (core φN L)) (st c b v) = st c b (W U φN L c b v) := by
  fin_cases c
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, act_core_zero, W, ite_eq_right (by decide)]
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, act_core_one, W, ite_eq_left rfl]

end

end QCertBench.QEVT
