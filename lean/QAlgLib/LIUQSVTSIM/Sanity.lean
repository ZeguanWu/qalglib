import QAlgLib.LIUQSVTSIM.Statement
import QAlgLib.BLOCKENC.Basic
import QAlgLib.CTMODEL.Main

/-!
# LIUQSVTSIM: sanity checks for the statement

* The hypotheses on `A` and `U` hold together for every `a`, `n` and `α > 0` (`hyps`), and for a
  matrix that is not a multiple of a unitary: `SWAP` is a `(1, 1, 0)`-block encoding of `|0⟩⟨0|`
  (`swap_hyps`).
* The success condition is not trivial: for `A = αI` and `t = π/α` the target is `−I`, and doing
  nothing does not implement it to any error below `2` (`doing_nothing_fails`).
* The hypothesis on imperfect queries can be met for every circuit, every `η ≥ 0` and every number
  of further ancillas (`carriesOut_exact`).
* Every gate of a circuit is counted exactly once (`counts_add`).
* The fixed gates are the expected ones (`mat_S`, `mat_Sdag`, `mat_rz`, `act_Tof_ket`).
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix QAlgLib.CIRCUIT QAlgLib.BLOCKENC
open QAlgLib.CTMODEL (ImplementsWithin implementsWithin_iff_norm implementsWithin_mono)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a n : ℕ}

/-! ### The hypotheses on `A` and `U` -/

/-- `U = I` is an `(α, a, 0)`-block encoding of the Hermitian matrix `αI`, for all `a`, `n`, `α > 0`. -/
theorem hyps (a n : ℕ) {α : ℝ} (hα : 0 < α) :
    ((α : ℂ) • (1 : Op n)).IsHermitian ∧
      IsBlockEncoding α a 0 ((α : ℂ) • (1 : Op n)) (1 : Op (a + n)) := by
  refine ⟨?_, one_mem _, hα, le_rfl, ?_⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  · rw [block_one, sub_self, norm_zero]

/-- `SWAP` is a `(1, 1, 0)`-block encoding of the projector `|0⟩⟨0|`. -/
theorem swap_hyps :
    (proj (![0] : Qubits 1)).IsHermitian ∧
      IsBlockEncoding 1 1 0 (proj (![0] : Qubits 1)) (swapMat : Op (1 + 1)) := by
  refine ⟨proj_conjTranspose _, (gates_unitary 2 Gate.SWAP).1, one_pos, le_rfl, ?_⟩
  have h : block (a := 1) (s := 1) (swapMat : Op (1 + 1)) = proj (![0] : Qubits 1) := by
    ext x y
    rw [block_apply]
    obtain ⟨b, rfl⟩ : ∃ b, x = ![b] := ⟨x 0, qubits1_eq x⟩
    obtain ⟨c, rfl⟩ : ∃ c, y = ![c] := ⟨y 0, qubits1_eq y⟩
    have h0 : (0 : Qubits 1) = ![0] := qubits1_eq 0
    rw [h0, ← vec2_eq_append, ← vec2_eq_append]
    fin_cases b <;> fin_cases c <;> simp [swapMat, proj]
  rw [h, Complex.ofReal_one, one_smul, sub_self, norm_zero]

/-! ### The success condition -/

theorem evolution_smul_one (α t : ℝ) :
    evolution ((α : ℂ) • (1 : Op n)) t = Complex.exp ((t : ℂ) * Complex.I * α) • (1 : Op n) := by
  rw [evolution, smul_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
    Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.algebraMap_exp_comm _).symm

/-- For `A = αI` and `t = π/α`, doing nothing does not implement `e^{iAt}` to an error below `2`. -/
theorem doing_nothing_fails (n m : ℕ) {α δ : ℝ} (hα : 0 < α) (hδ : δ < 2) :
    ¬ Implements (1 : Op (n + m)) (evolution ((α : ℂ) • (1 : Op n)) (Real.pi / α)) δ := by
  rintro ⟨-, h⟩
  have he : ((Real.pi / α : ℝ) : ℂ) * Complex.I * α = Real.pi * Complex.I := by
    have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    push_cast
    field_simp
  rw [evolution_smul_one, he, Complex.exp_pi_mul_I, implementsWithin_iff_norm, Matrix.one_mul,
    neg_smul, one_smul, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add, ← two_smul ℂ, norm_smul] at h
  have hJ : ‖EXACTUNIV.J n m‖ = 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self (EXACTUNIV.J n m)
    rw [CTMODEL.J_conj_mul_J, CStarRing.norm_one] at h1
    nlinarith [norm_nonneg (EXACTUNIV.J n m)]
  rw [hJ] at h
  norm_num at h
  linarith

/-! ### Imperfect queries -/

theorem mat_mem_unitaryGroup {U : Op (a + n)} (hU : U ∈ unitaryGroup (Qubits (a + n)) ℂ) :
    ∀ (k : ℕ) (g : Sym a n k), Sym.mat U k g ∈ unitaryGroup (Qubits k) ℂ
  | _, .U => hU
  | _, .Udag => Unitary.star_mem hU
  | _, .cU => controlled_mem_unitaryGroup hU
  | _, .cUdag => controlled_mem_unitaryGroup (Unitary.star_mem hU)
  | _, .H => (gates_unitary 1 Gate.H).1
  | _, .S => (gates_unitary 1 (Gate.phase _)).1
  | _, .Sdag => (gates_unitary 1 (Gate.phase _)).1
  | _, .X => (gates_unitary 1 Gate.X).1
  | _, .CNOT => (gates_unitary _ (Gate.ctrl Gate.X)).1
  | _, .Tof => (gates_unitary _ (Gate.ctrl (Gate.ctrl Gate.X))).1
  | _, .rz φ => by
    refine op1_mem_unitaryGroup ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QSPCHAR.phase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]

/-- A gate, with `m'` further ancillas that it does not touch, implements itself exactly. -/
theorem implementsWithin_pad_self {k : ℕ} (m' : ℕ) (V : Op k) :
    ImplementsWithin (CTMODEL.pad (Nat.le_add_right k m') V) V 0 := by
  have h : CTMODEL.pad (Nat.le_add_right k m') V = embed (Fin.castAddEmb m') V := rfl
  rw [implementsWithin_iff_norm, h, CTMODEL.embed_castAdd_mul_J, sub_self, norm_zero]

/-- For every circuit, every `η ≥ 0` and every `m'`, the exact gates carry out the instructions. -/
theorem carriesOut_exact {U : Op (a + n)} (hU : U ∈ unitaryGroup (Qubits (a + n)) ℂ) {η : ℝ}
    (hη : 0 ≤ η) {m : ℕ} (m' : ℕ) (S : Circuit (Sym a n) (n + m)) :
    ∃ Ws : List (Op (n + (m + m'))), List.Forall₂ (CarriesOut U η) S Ws := by
  refine ⟨S.map fun i => embed (withExtra i.wires m')
    (CTMODEL.pad (Nat.le_add_right i.arity m') (Sym.mat U i.arity i.gate)), ?_⟩
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro i _
  refine ⟨_, rfl, ?_⟩
  split_ifs
  · exact ⟨CTMODEL.pad_mem_unitaryGroup _ (mat_mem_unitaryGroup hU _ _),
      implementsWithin_mono (implementsWithin_pad_self m' _) hη⟩
  · rfl

/-! ### The counts -/

/-- Each symbol is a query, a Clifford or Toffoli gate, or a rotation, and only one of these. -/
theorem kinds : ∀ (k : ℕ) (g : Sym a n k),
    (Sym.isQuery k g).toNat + (Sym.isCliffordToffoli k g).toNat + (Sym.isRotation k g).toNat = 1
  | _, .U | _, .Udag | _, .cU | _, .cUdag | _, .H | _, .S | _, .Sdag | _, .X | _, .CNOT | _, .Tof
  | _, .rz _ => rfl

/-- The three counts of a circuit add up to its number of gates. -/
theorem counts_add {N : ℕ} (S : Circuit (Sym a n) N) :
    queries S + cliffordToffoli S + rotations S = Circuit.size S := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    have h := kinds i.arity i.gate
    simp only [queries, cliffordToffoli, rotations, Circuit.count, Circuit.size, List.countP_cons,
      List.length_cons] at ih ⊢
    revert h
    cases Sym.isQuery i.arity i.gate <;> cases Sym.isCliffordToffoli i.arity i.gate <;>
      cases Sym.isRotation i.arity i.gate <;> simp <;> omega

/-! ### The fixed gates -/

theorem mat_S (U : Op (a + n)) : Sym.mat U 1 .S = op1 !![1, 0; 0, Complex.I] := by
  show op1 (phaseMat (Real.pi / 2)) = _
  rw [phaseMat]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

theorem mat_Sdag (U : Op (a + n)) : Sym.mat U 1 .Sdag = op1 !![1, 0; 0, -Complex.I] := by
  show op1 (phaseMat (-(Real.pi / 2))) = _
  rw [phaseMat]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem mat_rz (U : Op (a + n)) (φ : ℝ) :
    Sym.mat U 1 (.rz φ) =
      op1 !![Complex.exp (-(φ * Complex.I)), 0; 0, Complex.exp (φ * Complex.I)] := by
  show op1 (QSPCHAR.phase (-φ)) = _
  rw [QSPCHAR.phase]
  push_cast
  rw [neg_mul, neg_neg]

/-- The Toffoli gate maps `|x, y, z⟩` to `|x, y, z ⊕ xy⟩`. -/
theorem act_Tof_ket (U : Op (a + n)) (x y z : Fin 2) :
    act (Sym.mat U (1 + (1 + 1)) .Tof) (ket ![x, y, z]) = ket ![x, y, z + x * y] :=
  ARITH.act_toffoli_ket x y z

end

end QAlgLib.LIUQSVTSIM
