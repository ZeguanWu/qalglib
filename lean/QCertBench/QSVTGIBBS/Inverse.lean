import QCertBench.QSVTGIBBS.Statement2
import QCertBench.QSVTGIBBS.Gibbs

/-!
# QSVTGIBBS: the inverse circuit and `Gibbs2`

The proof of `Gibbs2` (`Statement2.lean`, reading R12). `invCirc C` runs `C` backwards with adjoint
gates: `U ↔ U†`; `C_ΠNOT` and `H` are self-adjoint; the controlled phase gate gets negated angles. Each
controlled `U` becomes `X` on its control, controlled `U`, `X` on its control and `U†` on its target:
`controlled U† = (I ⊗ U†)(X ⊗ I) controlled U (X ⊗ I)` for unitary `U` (`controlled_adj_eq`), the
two-call circuit of Astra's F1. So `invCirc C` is over `Sym2 a s`, has `C(U)†` as its operator
(`eval_invCirc`), and uses `U` and `U†` one more time than `C` (`counts_invCirc`). `gibbs2` takes
`gibbs` and adds the inverse circuit, its counts and the total `(2l + 1)N + l`.

It reuses CIRCUIT's `controlled_eq`, `embed_castAddEmb`, `embed_natAddEmb`, `embed_mul`,
`embed_conjTranspose`, `op1_conjTranspose`, `hadamardMat_conjTranspose`, `Circuit.eval_append`;
item AE's `embed_trans`; item QSVT's `cNot_eq`, `cNotCore_conjTranspose`; item QEVT's
`isProjOp_zeroProj`, `phase_conjTranspose`; DENSITY's `kron_conjTranspose`.
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {a s n : ℕ}

/-! ### Gate identities -/

/-- `|b⟩⟨b|` on one qubit is `op1` of the `2 × 2` matrix unit. -/
theorem proj_eq_op1 (b : Fin 2) : proj (![b] : Qubits 1) = op1 (Matrix.single b b 1) := by
  ext x y
  have hx : (![b] : Qubits 1) = x ↔ b = x 0 := by
    rw [qubits1_eq x, vec1_inj]
    rfl
  have hy : (![b] : Qubits 1) = y ↔ b = y 0 := by
    rw [qubits1_eq y, vec1_inj]
    rfl
  simp only [proj, op1, Matrix.of_apply, Matrix.single_apply, hx, hy]

/-- `X |0⟩⟨0| X = |1⟩⟨1|`. -/
theorem x_proj0_x : op1 pauliXMat * proj (![0] : Qubits 1) * op1 pauliXMat = proj ![1] := by
  rw [proj_eq_op1, proj_eq_op1, ← op1_mul, ← op1_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
    Matrix.vecMul, dotProduct]

/-- `X |1⟩⟨1| X = |0⟩⟨0|`. -/
theorem x_proj1_x : op1 pauliXMat * proj (![1] : Qubits 1) * op1 pauliXMat = proj ![0] := by
  rw [proj_eq_op1, proj_eq_op1, ← op1_mul, ← op1_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
    Matrix.vecMul, dotProduct]

/-- **`controlled U† = (I ⊗ U†)(X ⊗ I) controlled U (X ⊗ I)`** for `U†U = 1`: two calls of the oracle,
controlled `U` and `U†` (Astra's F1). -/
theorem controlled_adj_eq {k : ℕ} (U : Op k) (hU : Uᴴ * U = 1) :
    embed (Fin.natAddEmb 1) Uᴴ * embed (Fin.castAddEmb k) Gate.X.mat * controlled U *
      embed (Fin.castAddEmb k) Gate.X.mat = controlled Uᴴ := by
  rw [embed_natAddEmb, embed_castAddEmb, controlled_eq, controlled_eq, reindex_mul_reindex,
    reindex_mul_reindex, reindex_mul_reindex]
  congr 1
  simp only [Gate.mat, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hU, x_proj0_x, x_proj1_x]
  rw [add_comm]

/-- `C_ΠNOT` for `Π = |0⟩⟨0|^{⊗a} ⊗ I` is self-adjoint. -/
theorem cNot_zeroProj_conjTranspose :
    (QSVT.cNot (BLOCKENC.zeroProj a s))ᴴ = QSVT.cNot (BLOCKENC.zeroProj a s) := by
  rw [QSVT.cNot_eq, reindex_apply, conjTranspose_submatrix,
    QSVT.cNotCore_conjTranspose QEVT.isProjOp_zeroProj]

/-- The controlled phase gate with negated angles is the adjoint. -/
theorem crzMat_neg (φ₀ φ₁ : ℝ) : QEVT.crzMat (-φ₀) (-φ₁) = (QEVT.crzMat φ₀ φ₁)ᴴ := by
  rw [QEVT.crzMat, QEVT.crzMat, conjTranspose_reindex, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_kronecker, proj_conjTranspose, proj_conjTranspose, ← op1_conjTranspose,
    ← op1_conjTranspose, QEVT.phase_conjTranspose, QEVT.phase_conjTranspose]

/-! ### The inverse circuit -/

/-- The control wire of an instruction on `1 + (a + s)` wires. -/
def ctrlW (w : Fin (1 + (a + s)) ↪ Fin n) : Fin 1 ↪ Fin n :=
  (Fin.castAddEmb (a + s)).trans w

/-- The target wires of an instruction on `1 + (a + s)` wires. -/
def tgtW (w : Fin (1 + (a + s)) ↪ Fin n) : Fin (a + s) ↪ Fin n :=
  (Fin.natAddEmb 1).trans w

/-- The inverse of one instruction of item QEVT's alphabet, over `Sym2 a s`. -/
def invInstr : Instr (QEVT.Sym a s) n → Circuit (Sym2 a s) n
  | ⟨.U, w⟩ => [⟨.qevt .Udag, w⟩]
  | ⟨.Udag, w⟩ => [⟨.qevt .U, w⟩]
  | ⟨.cU, w⟩ => [⟨.X, ctrlW w⟩, ⟨.qevt .cU, w⟩, ⟨.X, ctrlW w⟩, ⟨.qevt .Udag, tgtW w⟩]
  | ⟨.cPi, w⟩ => [⟨.qevt .cPi, w⟩]
  | ⟨.H, w⟩ => [⟨.qevt .H, w⟩]
  | ⟨.crz φ₀ φ₁, w⟩ => [⟨.qevt (.crz (-φ₀) (-φ₁)), w⟩]

/-- The inverse circuit: the instructions in reverse order, each inverted by `invInstr`. -/
def invCirc : Circuit (QEVT.Sym a s) n → Circuit (Sym2 a s) n
  | [] => []
  | i :: C => invCirc C ++ invInstr i

/-- One inverted instruction has the adjoint operator, for unitary `U`. -/
theorem eval_invInstr {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ)
    (i : Instr (QEVT.Sym a s) n) :
    Circuit.eval (Sym2.mat U) (invInstr i) = (i.eval (QEVT.Sym.mat U))ᴴ := by
  obtain ⟨g, w⟩ := i
  cases g with
  | U => simp [invInstr, Instr.eval, Sym2.mat, QEVT.Sym.mat, embed_conjTranspose]
  | Udag => simp [invInstr, Instr.eval, Sym2.mat, QEVT.Sym.mat, embed_conjTranspose]
  | cU =>
    have hU' : Uᴴ * U = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff'.1 hU
    simp only [invInstr, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, Instr.eval, Sym2.mat,
      QEVT.Sym.mat, ctrlW, tgtW, AE.embed_trans, ← embed_mul, controlled_adj_eq U hU',
      ← embed_conjTranspose, controlled_conjTranspose]
  | cPi =>
    simp only [invInstr, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, Instr.eval, Sym2.mat,
      QEVT.Sym.mat, ← embed_conjTranspose, cNot_zeroProj_conjTranspose]
  | H =>
    simp only [invInstr, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, Instr.eval, Sym2.mat,
      QEVT.Sym.mat, ← embed_conjTranspose, Gate.mat, ← op1_conjTranspose, hadamardMat_conjTranspose]
  | crz φ₀ φ₁ =>
    simp only [invInstr, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, Instr.eval, Sym2.mat,
      QEVT.Sym.mat, ← embed_conjTranspose, crzMat_neg]

/-- **The inverse circuit has the adjoint operator**, for unitary `U`. -/
theorem eval_invCirc {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    ∀ C : Circuit (QEVT.Sym a s) n,
      Circuit.eval (Sym2.mat U) (invCirc C) = (Circuit.eval (QEVT.Sym.mat U) C)ᴴ
  | [] => by simp [invCirc]
  | i :: C => by
    rw [invCirc, Circuit.eval_append, eval_invInstr hU, eval_invCirc hU C, Circuit.eval_cons,
      conjTranspose_mul]

/-! ### The counts -/

theorem count_append {G : ℕ → Type} (p : ∀ k, G k → Bool) (C₁ C₂ : Circuit G n) :
    Circuit.count p (C₁ ++ C₂) = Circuit.count p C₁ + Circuit.count p C₂ :=
  List.countP_append

theorem count_cons {G : ℕ → Type} (p : ∀ k, G k → Bool) (i : Instr G n) (C : Circuit G n) :
    Circuit.count p (i :: C) = Circuit.count p [i] + Circuit.count p C := by
  simp only [Circuit.count, List.countP_cons, List.countP_nil]
  omega

/-- The counts of one inverted instruction. -/
theorem counts_invInstr (i : Instr (QEVT.Sym a s) n) :
    countU2 (invInstr i) + countUdag2 (invInstr i) =
        QEVT.countU [i] + QEVT.countUdag [i] + QEVT.countCU [i] ∧
      countCU2 (invInstr i) = QEVT.countCU [i] := by
  obtain ⟨g, w⟩ := i
  cases g <;> simp [invInstr, countU2, countUdag2, countCU2, QEVT.countU, QEVT.countUdag,
    QEVT.countCU, Circuit.count]

/-- **The counts of the inverse circuit:** its uses of `U` and `U†` together are those of `C` plus
one for each controlled `U`, and it has as many controlled `U` as `C`. -/
theorem counts_invCirc : ∀ C : Circuit (QEVT.Sym a s) n,
    countU2 (invCirc C) + countUdag2 (invCirc C) =
        QEVT.countU C + QEVT.countUdag C + QEVT.countCU C ∧
      countCU2 (invCirc C) = QEVT.countCU C
  | [] => by simp [invCirc, countU2, countUdag2, countCU2, QEVT.countU, QEVT.countUdag,
      QEVT.countCU, Circuit.count]
  | i :: C => by
    obtain ⟨h1, h2⟩ := counts_invInstr i
    obtain ⟨h3, h4⟩ := counts_invCirc C
    simp only [countU2, countUdag2, countCU2, QEVT.countU, QEVT.countUdag, QEVT.countCU] at *
    simp only [invCirc, count_append, count_cons _ i C]
    omega

/-! ### `Gibbs2` -/

/-- `(2l + 1)N + l ≤ (3/2)(2l + 1)N` for `N ≥ 2`. -/
theorem total_le (l N : ℕ) (hN : 2 ≤ N) :
    (((2 * l + 1) * N + l : ℕ) : ℝ) ≤ 3 / 2 * (((2 * l + 1) * N : ℕ) : ℝ) := by
  have h2 : 2 * l ≤ (2 * l + 1) * N :=
    calc 2 * l ≤ (2 * l + 1) * 2 := by omega
      _ ≤ (2 * l + 1) * N := Nat.mul_le_mul_left _ hN
  have h2' : ((2 * l : ℕ) : ℝ) ≤ (((2 * l + 1) * N : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h2' ⊢
  linarith

/-- **`Gibbs2`**: `Gibbs` with the inverse circuit `invCirc C`, its counts and the total. -/
theorem gibbs2 : Gibbs2 := by
  obtain ⟨C₀, K, K', h⟩ := gibbs
  refine ⟨C₀, K, K', fun a s β ε hβ hε hε2 => ?_⟩
  obtain ⟨d, C, hd, hd', hcU, hcCU, hrest⟩ := h a s β ε hβ hε hε2
  obtain ⟨hi1, hi2⟩ := counts_invCirc C
  have hN : 2 ≤ max d 2 := le_max_right _ _
  refine ⟨d, C, invCirc C, hd, hd', hcU, hcCU, by omega, by omega, fun U hU => eval_invCirc hU C,
    fun z δ hz hz1 hδ hδ1 => ?_⟩
  obtain ⟨l, hL, hfwd, hinv, hO, hprod, hmain⟩ := hrest z δ hz hz1 hδ hδ1
  refine ⟨l, hL, hfwd, hinv, hO, ?_, fun hβ1 => ?_, ?_⟩
  · have e1 : QEVT.countU C + QEVT.countUdag C + QEVT.countCU C = max d 2 := by omega
    have e2 : countU2 (invCirc C) + countUdag2 (invCirc C) + countCU2 (invCirc C) = max d 2 + 1 := by
      omega
    rw [hfwd, hinv, e1, e2]
    ring
  · exact (total_le l _ hN).trans (mul_le_mul_of_nonneg_left (hprod hβ1) (by norm_num))
  · intro εU H U P O hbe hH hHn hz' hη hP hPk hO'
    obtain ⟨h1, h2, h3⟩ := hmain εU H U P O hbe hH hHn hz' hη hP hPk hO'
    refine ⟨?_, h1, h2, h3⟩
    rw [conjTranspose_mul, DENSITY.kron_conjTranspose, conjTranspose_one, eval_invCirc hbe.1 C]

end

end QCertBench.QSVTGIBBS
