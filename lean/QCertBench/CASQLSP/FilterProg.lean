import QCertBench.CASQLSP.WalkProg
import QCertBench.CASQLSP.Relabel
import QCertBench.CASQLSP.FilterVec

/-!
# CASQLSP: the program of the filter

The filter is item `QSVT`'s program of GSLW Figure 1d (`QSVT.prog Φ`) between two Hadamard gates on
its ancilla `f`, as in item `EIGFILTER`'s Theorem 3 but with `U = U_H(1)` itself (no shift, R9), on
the register `f | a₂, a₃, anc | a₄, a₁, sys`. Its symbols are replaced by programs of the query model:
* `U` and `U†` by `vC`, the circuit `uhC` at `φ = π/2` on the block-encoding layout (`U_H` is
  Hermitian, so `U_H† = U_H`);
* `C_ΠNOT` by `cnotPiC`: `X` on the ancillas, `H` on `f`, item `AA`'s `R_π` on `f` and the ancillas,
  `H`, `X` on the ancillas: the `NOT` on `f` controlled on the ancillas being `|0^m⟩`, which is
  `QSVT.cNot Π` (`eval_cnotPiC`);
* `e^{−iφσ_z}` by `rzC φ`: `R_φ`, `X`, `R_{−φ}`, `X` (`eval_rzC`).

`act_coreC`: on `|0⟩_f ⊗ |0^m⟩ ⊗ k`, the program followed by the projection on `f = 0` and the
ancillas in `|0^m⟩` gives `|0⟩_f ⊗ |0^m⟩ ⊗ (avgBlock k)`, item `QEVT`'s `½(⟨0|U_Φ|0⟩ + ⟨0|U_{−Φ}|0⟩)`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.QLSP QCertBench.BLOCKENC
open QCertBench.QSP (anc anc_one anc_mul)
open QCertBench.QUBSIM (liftW controlled_embed)
open QCertBench.QUBITIZATION (mv mv_mul act_eq_mv)
open QCertBench.QEVT (compress avgBlock)
open scoped InnerProductSpace

noncomputable section

variable {s n : ℕ}

/-- The block-encoding layout. -/
abbrev BL (s n : ℕ) : ℕ := Ma s + Sy n

/-- `Π = |0^m⟩⟨0^m| ⊗ I` on the block-encoding layout. -/
abbrev PiB (s n : ℕ) : Op (BL s n) := zeroProj (Ma s) (Sy n)

variable (s n)

/-- `U_H(1)` on the block-encoding layout. -/
def vC : Prog s n (BL s n) := Circuit.mapWires (sig s n) (uhC s n (Real.pi / 2))

/-- The ancillas of the block-encoding layout, inside `f | BL`. -/
def wAnc : Fin (Ma s) ↪ Fin (1 + BL s n) := (Fin.castAddEmb (Sy n)).trans (Fin.natAddEmb 1)

/-- `f` and the ancillas, inside `f | BL`. -/
def wFA : Fin (AA.mcz (Ma s)).1 ↪ Fin (1 + BL s n) :=
  (finCongr (AE.mcz_arity' (Ma s))).toEmbedding.trans (liftW (Fin.castAddEmb (Sy n)))

/-- `X` on every ancilla. -/
def xaC : Prog s n (1 + BL s n) := Circuit.mapWires (wAnc s n) (Program.ofCircuit (AA.xLayer (Ma s)))

/-- `C_ΠNOT`: `NOT` on `f` controlled on the ancillas being `|0^m⟩`. -/
def cnotPiC : Prog s n (1 + BL s n) :=
  xaC s n ++ [gI Gate.H (Fin.castAddEmb (BL s n)), gI (AA.mcz (Ma s)).2 (wFA s n),
    gI Gate.H (Fin.castAddEmb (BL s n))] ++ xaC s n

/-- `e^{−iφσ_z}`: `R_φ`, `X`, `R_{−φ}`, `X`. -/
def rzC (φ : ℝ) : Prog s n 1 :=
  [gI (Gate.phase φ) (Function.Embedding.refl _), gI Gate.X (Function.Embedding.refl _),
    gI (Gate.phase (-φ)) (Function.Embedding.refl _), gI Gate.X (Function.Embedding.refl _)]

/-- The replacement of the symbols of Figure 1d. -/
def fsubC : ∀ k, QSVT.Sym (BL s n) k → Prog s n k
  | _, .U => vC s n
  | _, .Udag => vC s n
  | _, .cPi => cnotPiC s n
  | _, .cPit => cnotPiC s n
  | _, .rz φ => rzC s n φ

/-- `H` on `f`. -/
def hfI : PInstr s n (1 + BL s n) := gI Gate.H (Fin.castAddEmb (BL s n))

/-- **The filter program**: `H`, Figure 1d with the replaced symbols, `H`. -/
def coreC {d : ℕ} (Φ : Fin d → ℝ) : Prog s n (1 + BL s n) :=
  hfI s n :: (EIGFILTER.subst (fsubC s n) (QSVT.prog (s := BL s n) Φ) ++ [hfI s n])

variable {s n}

/-! ## The symbols -/

section Eval

variable (B : Op n) (UA : Unit → Op (s + n))

/-- `U_H(1)` in the block-encoding layout. -/
abbrev Vfin (B : Op n) (UA : Unit → Op (s + n)) : Op (BL s n) :=
  Vw (UA ()) (act B (ket 0)) (fun _ => Real.pi / 2) 0

lemma eval_vC (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) :
    (vC s n).eval (bx B UA) = Vfin B UA := by
  rw [vC, Program.eval, AE.eval_mapWires, ← Program.eval, eval_uhC B UA hBu hUA]; rfl

lemma Hm_P1_Hm : Hm * P1 * Hm = (1 / 2 : ℂ) • (1 - Xm) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Hm, P1, Xm, Matrix.mul_apply, Fin.sum_univ_two, sqrt2_inv_sq] <;> norm_num

lemma eval_cnotPiC : (cnotPiC s n).eval (bx B UA) = QSVT.cNot (PiB s n) := by
  have hxa : (xaC s n).eval (bx B UA) = anc 1 (embed (Fin.castAddEmb (Sy n)) (XL (Ma s))) := by
    rw [xaC, Program.eval, AE.eval_mapWires, ← Program.eval, AA.Program.eval_ofCircuit, wAnc,
      QUBITIZATION.embed_trans, embed_natAdd1]
  have hm : Instr.eval (interp (bx B UA)) (gI (s := s) (n := n) (AA.mcz (Ma s)).2 (wFA s n)) =
      1 - (2 : ℂ) • anc P1 (embed (Fin.castAddEmb (Sy n)) (proj (fun _ : Fin (Ma s) => (1 : Fin 2)))) := by
    show embed (wFA s n) (AA.mcz (Ma s)).2.mat = _
    rw [wFA, QUBITIZATION.embed_trans, mcz_op, embed_subW, embed_one, embed_smul, proj_ones_succ,
      embed_liftW_anc]
  have hH : Instr.eval (interp (bx B UA)) (hfI s n) = anc Hm 1 := by
    show embed (Fin.castAddEmb (BL s n)) Gate.H.mat = _
    rw [gate_H, embed_castAdd_op1]
  rw [cnotPiC, AA.Program.eval_append, AA.Program.eval_append, hxa]
  simp only [Program.eval, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rw [show gI Gate.H (Fin.castAddEmb (BL s n)) = hfI s n from rfl, hH, hm]
  set X := embed (Fin.castAddEmb (Sy n)) (XL (Ma s))
  set Y := embed (Fin.castAddEmb (Sy n)) (proj (fun _ : Fin (Ma s) => (1 : Fin 2)))
  have hXX : X * X = 1 := by rw [← embed_mul, xLayer_sq, embed_one]
  have hXYX : X * Y * X = PiB s n := by
    rw [← embed_mul, ← embed_mul, xLayer_proj_ones, ← zeroProj_eq_embed]
  have hc : QSVT.cNot (PiB s n) = anc Xm (PiB s n) + anc 1 (1 - PiB s n) := by
    rw [QSVT.cNot_eq_add]
    congr 1
    simp only [QSP.anc, op1_one]
  rw [hc]
  have e : anc 1 X * (anc Hm 1 * (1 - (2 : ℂ) • anc P1 Y) * anc Hm 1) * anc 1 X =
      anc 1 (1 - PiB s n) + anc Xm (PiB s n) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      anc_mul, Matrix.one_mul, Hm_mul_Hm, one_mul, mul_one]
    have h2 : (2 : ℂ) • (Hm * P1 * Hm) = 1 + -Xm := by
      rw [Hm_P1_Hm, smul_smul]; norm_num; abel
    rw [hXX, hXYX, ← QSP.anc_smul_left, h2, QSP.anc_add_left, anc_neg_left, anc_sub_right, anc_one]
    abel
  convert e using 1
  · simp only [mul_assoc]
  · exact add_comm (anc Xm (PiB s n)) _

lemma rz_mat (φ : ℝ) : Xm * phaseMat (-φ) * Xm * phaseMat φ = QSPCHAR.phase (-φ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Xm, phaseMat, QSPCHAR.phase, Matrix.mul_apply, Fin.sum_univ_two]

lemma eval_rzC (φ : ℝ) : (rzC s n φ).eval (bx B UA) = op1 (QSPCHAR.phase (-φ)) := by
  simp only [rzC, Program.eval, Circuit.eval_cons, Circuit.eval_nil, one_mul, ev_gI, embed_refl]
  rw [gate_X, show ((Gate.phase (-φ)).mat : Op 1) = op1 (phaseMat (-φ)) from rfl,
    show ((Gate.phase φ).mat : Op 1) = op1 (phaseMat φ) from rfl, ← op1_mul, ← op1_mul, ← op1_mul,
    rz_mat]

lemma Vfin_ct (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) :
    (Vfin B UA)ᴴ = Vfin B UA :=
  Vw_ct _ hUA (AA.norm_act_ket_zero hBu) 0

lemma Vfin_mem (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) :
    Vfin B UA ∈ unitaryGroup (Qubits (BL s n)) ℂ :=
  mem_unitaryGroup_of_ct (Vfin_ct B UA hBu hUA) (Vw_sq _ hUA (AA.norm_act_ket_zero hBu) 0)

/-- The replaced symbols mean `U_H(1)`, `U_H(1)† = U_H(1)`, `C_ΠNOT`, `C_ΠNOT`, `e^{−iφσ_z}`. -/
lemma eval_fsubC (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) :
    (fun k g => Circuit.eval (interp (bx B UA)) (fsubC s n k g)) =
      QSVT.Sym.mat (Vfin B UA) (QSVT.cNot (PiB s n)) (QSVT.cNot (PiB s n)) := by
  funext k g
  cases g with
  | U => exact eval_vC B UA hBu hUA
  | Udag =>
    show (vC s n).eval (bx B UA) = (Vfin B UA).conjTranspose
    rw [eval_vC B UA hBu hUA, Vfin_ct B UA hBu hUA]
  | cPi => exact eval_cnotPiC B UA
  | cPit => exact eval_cnotPiC B UA
  | rz φ => exact eval_rzC B UA φ

/-- `Π T (|0^m⟩ ⊗ k) = |0^m⟩ ⊗ ⟨0^m|T|0^m⟩ k`. -/
lemma zeroProj_lift0 (T : State (BL s n) →L[ℂ] State (BL s n)) (k : State (Sy n)) :
    act (PiB s n) (T (lift0 k)) = lift0 (act (compress T) k) := by
  obtain ⟨M, rfl⟩ : ∃ M : Op (BL s n), act M = T :=
    ⟨(Matrix.toEuclideanCLM (n := Qubits (BL s n)) (𝕜 := ℂ)).symm T, StarAlgEquiv.apply_symm_apply _ _⟩
  rw [QEVT.compress_act, lift0_eq, lift0_eq, act_eq_mv, act_eq_mv, act_eq_mv]
  simp only [PiB, zeroProj, block, ← mv_mul, Matrix.mul_assoc]

lemma P0_mul_Hm : P0 * Hm = !![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹; 0, 0] := by m2

lemma act_P0H (b : Fin 2) :
    act (op1 P0) (act (op1 Hm) (ket ![b])) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![0] := by
  rw [← AA.act_mul_apply, ← op1_mul, P0_mul_Hm, EIGFILTER.act_op1_ket]
  fin_cases b <;> simp

/-- **The filter program on `|0⟩_f|0^m⟩k`, projected on `f = 0` and `|0^m⟩`.** -/
lemma act_coreC (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ)
    {d : ℕ} (Φ : Fin d → ℝ) (k : State (Sy n)) :
    act (anc P0 (PiB s n)) (act ((coreC s n Φ).eval (bx B UA)) (tensor (ket ![0]) (lift0 k))) =
      tensor (ket ![0]) (lift0 (act (avgBlock (act (Vfin B UA)) Φ) k)) := by
  have hV := Vfin_mem B UA hBu hUA
  obtain ⟨-, -, h19⟩ := QSVT.lemma19 (BL s n) (Vfin B UA) (PiB s n) (PiB s n) hV
    QEVT.isProjOp_zeroProj QEVT.isProjOp_zeroProj
  have hact := (h19 d Φ).1
  have hH : Instr.eval (interp (bx B UA)) (hfI s n) = anc Hm 1 := by
    show embed (Fin.castAddEmb (BL s n)) Gate.H.mat = _
    rw [gate_H, embed_castAdd_op1]
  have hS : Circuit.eval (interp (bx B UA)) (EIGFILTER.subst (fsubC s n) (QSVT.prog (s := BL s n) Φ)) =
      Circuit.eval (QSVT.Sym.mat (Vfin B UA) (QSVT.cNot (PiB s n)) (QSVT.cNot (PiB s n)))
        (QSVT.prog (s := BL s n) Φ) := by
    rw [EIGFILTER.eval_subst, eval_fsubC B UA hBu hUA]
  have hev : (coreC s n Φ).eval (bx B UA) =
      anc Hm 1 * Circuit.eval (QSVT.Sym.mat (Vfin B UA) (QSVT.cNot (PiB s n)) (QSVT.cNot (PiB s n)))
        (QSVT.prog (s := BL s n) Φ) * anc Hm 1 := by
    show Circuit.eval _ (hfI s n :: _) = _
    rw [Circuit.eval_cons, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, one_mul, hH, hS]
  have hc : act (op1 Hm) (ket ![0]) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![0] +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![1] := by
    rw [EIGFILTER.act_op1_ket]; rfl
  rw [hev, AA.act_mul_apply, AA.act_mul_apply, QSP.act_anc_tensor, act_one, one_apply_eq_self, hc,
    tensor_add_left, tensor_smul_left, tensor_smul_left, map_add, map_smul, map_smul, hact 0, hact 1,
    map_add, map_smul, map_smul, QSP.act_anc_tensor, QSP.act_anc_tensor, act_one, one_apply_eq_self,
    one_apply_eq_self, map_add, map_smul, map_smul, QSP.act_anc_tensor, QSP.act_anc_tensor, act_P0H,
    act_P0H, EIGFILTER.signPhases_zero, EIGFILTER.signPhases_one, zeroProj_lift0, zeroProj_lift0]
  simp only [lift0, QEVT.avgBlock, act_smul, act_add, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, tensor_smul_left, tensor_smul_right, QSVT.tensor_add_right,
    smul_smul, sqrt2_inv_sq, smul_add, QEVT.Qp]

end Eval

/-! ## Queries -/

lemma queries_vC : (vC s n).queries = 6 := by
  rw [vC, Program.queries, AE.count_mapWires, ← Program.queries, queries_uhC]

lemma queries_cnotPiC : (cnotPiC s n).queries = 0 := by
  have hx : (xaC s n).queries = 0 := by
    rw [xaC, Program.queries, AE.count_mapWires, ← Program.queries, QUBITIZATION.queries_ofCircuit']
  rw [cnotPiC, QUBITIZATION.queries_append', QUBITIZATION.queries_append', hx]
  simp [Program.queries, Circuit.count, gI, List.countP_cons, List.countP_nil]

lemma queries_rzC (φ : ℝ) : (rzC s n φ).queries = 0 := by
  simp [rzC, Program.queries, Circuit.count, gI, List.countP_cons, List.countP_nil]

lemma queries_subst_fsubC (C : Circuit (QSVT.Sym (BL s n)) (1 + BL s n)) :
    Program.queries (EIGFILTER.subst (fsubC s n) C) = 6 * (QSVT.countU C + QSVT.countUdag C) := by
  rw [Program.queries, EIGFILTER.count_subst]
  induction C with
  | nil => rfl
  | cons i C ih =>
    obtain ⟨g, w⟩ := i
    rw [List.map_cons, List.sum_cons, ih]
    have hv := queries_vC (s := s) (n := n)
    have hp := queries_cnotPiC (s := s) (n := n)
    simp only [Program.queries, Circuit.count] at hv hp
    cases g with
    | U => simp [fsubC, hv, QSVT.countU, QSVT.countUdag, Circuit.count, List.countP_cons]; ring
    | Udag => simp [fsubC, hv, QSVT.countU, QSVT.countUdag, Circuit.count, List.countP_cons]; ring
    | cPi => simp [fsubC, hp, QSVT.countU, QSVT.countUdag, Circuit.count, List.countP_cons]
    | cPit => simp [fsubC, hp, QSVT.countU, QSVT.countUdag, Circuit.count, List.countP_cons]
    | rz φ =>
      have hr := queries_rzC (s := s) (n := n) φ
      simp only [Program.queries, Circuit.count] at hr
      simp [fsubC, hr, QSVT.countU, QSVT.countUdag, Circuit.count, List.countP_cons]

lemma queries_coreC {d : ℕ} (Φ : Fin d → ℝ) : (coreC s n Φ).queries = 6 * d := by
  have hc := QSVT.counts_progL (s := BL s n) (List.ofFn Φ)
  simp only [List.length_ofFn] at hc
  have hp : QSVT.countU (QSVT.prog (s := BL s n) Φ) + QSVT.countUdag (QSVT.prog (s := BL s n) Φ) = d := by
    rw [QSVT.prog_eq_progL, hc.1, hc.2.1]; omega
  have h0 : Program.queries ([hfI s n] : Prog s n (1 + BL s n)) = 0 := by
    simp [Program.queries, Circuit.count, hfI, gI]
  rw [coreC, show hfI s n :: (EIGFILTER.subst (fsubC s n) (QSVT.prog (s := BL s n) Φ) ++ [hfI s n]) =
      [hfI s n] ++ (EIGFILTER.subst (fsubC s n) (QSVT.prog (s := BL s n) Φ) ++ [hfI s n]) from rfl,
    QUBITIZATION.queries_append', QUBITIZATION.queries_append', queries_subst_fsubC, hp, h0]
  ring

end

end QCertBench.CASQLSP
