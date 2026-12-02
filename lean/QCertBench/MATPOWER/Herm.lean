import QCertBench.MATPOWER.Lemma50
import QCertBench.LCUEXACT.Main

/-!
# MATPOWER: the Hermitian part of a block-encoding (reading choice R3)

For a unitary `U` on `a + s` qubits with block `B = (⟨0| ⊗ I)U(|0⟩ ⊗ I)`:
* `selAlg`: `(I ⊗ U) · c(U†U†) = |0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ U†`, item LCUEXACT's `select 1 ![U, U†]` (three uses);
* `herm1Alg`: `(H ⊗ I) select (H ⊗ I)`, LCUEXACT's `lcuOp` with weights `(1, 1)`, whose one-qubit block is
  `(U + U†)/2`;
* `hermAlg`: the same on `(1 + a) + s` qubits; its `(1 + a)`-qubit block is `K = (B + B†)/2`, Hermitian, so it is an
  exact `(1, 1 + a, 0)`-block-encoding of `K` (`hermAlg_enc`);
* `norm_herm_sub_le`: if `U` is an `(α, a, δ)`-block-encoding of a Hermitian `H`, then `‖αK − H‖ ≤ δ`.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.LCUEXACT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a s : ℕ}

/-- `|0⟩⟨0|` and `|1⟩⟨1|` on one qubit. -/
abbrev P0 : Op 1 := proj ![0]
abbrev P1 : Op 1 := proj ![1]

lemma controlled_eq_kron {n : ℕ} (V : Op n) :
    controlled V = DENSITY.kron P0 1 + DENSITY.kron P1 V := by
  simp only [controlled, DENSITY.kron, Matrix.reindex_apply, Matrix.submatrix_add]
  rfl

/-- The algorithm of `|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ U†`: `c(U†U†)`, then `I ⊗ U`. -/
def selAlg (a s : ℕ) : Alg (a + s) (1 + (a + s)) :=
  .seq (.ctrl (.seq (.adj .call) (.adj .call))) (.place .call (Fin.natAddEmb 1))

lemma toNat_vec1 (b : Fin 2) : toNat (![b] : Qubits 1) = b := by
  unfold CIRCUIT.toNat
  simp

lemma select_two (U V : Op (a + s)) :
    select 1 ![U, V] = DENSITY.kron P0 U + DENSITY.kron P1 V := by
  apply op_ext_append
  intro x y x' y'
  rw [select_apply, Matrix.add_apply, DENSITY.kron_apply, DENSITY.kron_apply]
  obtain ⟨b, rfl⟩ : ∃ b, x = ![b] := ⟨x 0, qubits1_eq x⟩
  obtain ⟨b', rfl⟩ : ∃ b', x' = ![b'] := ⟨x' 0, qubits1_eq x'⟩
  fin_cases b <;> fin_cases b' <;> simp [selOp, toNat_vec1, proj]

lemma eval_selAlg {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    (selAlg a s).eval U = select 1 ![U, Uᴴ] := by
  show embed (Fin.natAddEmb 1) U * controlled (Uᴴ * Uᴴ) = _
  rw [DENSITY.embed_natAddEmb_eq_kron, controlled_eq_kron, mul_add, DENSITY.kron_mul_kron,
    DENSITY.kron_mul_kron, one_mul, one_mul, mul_one, ← Matrix.mul_assoc,
    show U * Uᴴ = 1 from (mem_unitaryGroup_iff.1 hU), one_mul, select_two]

lemma uses_selAlg : (selAlg a s).uses = 3 :=
  rfl

/-- `H ⊗ I` on `1 + (a + s)` qubits. -/
def hadI (a s : ℕ) : Op (1 + (a + s)) :=
  embed (Fin.castAddEmb (a + s)) (op1 hadamardMat)

lemma hadamard_herm : (op1 hadamardMat)ᴴ = op1 hadamardMat := by
  rw [← op1_conjTranspose, hadamardMat_conjTranspose]

lemma hadamard_mem : op1 hadamardMat ∈ unitaryGroup (Qubits 1) ℂ :=
  op1_mem_unitaryGroup (by rw [hadamardMat_conjTranspose, hadamardMat_mul_self])

/-- The algorithm of `(H ⊗ I) select (H ⊗ I)`. -/
def herm1Alg (a s : ℕ) : Alg (a + s) (1 + (a + s)) :=
  .seq (.free (hadI a s) (embed_mem_unitaryGroup _ hadamard_mem))
    (.seq (selAlg a s) (.free (hadI a s) (embed_mem_unitaryGroup _ hadamard_mem)))

lemma prep_hadamard : act (op1 hadamardMat) (ket 0) = prepState 1 ![1, 1] := by
  ext x
  rw [qubits1_eq x]
  have h0 : (0 : Qubits 1) = ![0] := by
    funext i
    fin_cases i
    rfl
  rw [h0, act_op1_ket, prepState_apply]
  have hn : normOne (![1, 1] : Fin 2 → ℝ) = 2 := by
    simp [normOne, Fin.sum_univ_two]
    norm_num
  generalize x 0 = b
  fin_cases b <;>
    simp [toNat_vec1, hn, hadamardMat, Real.sqrt_inv, Complex.ofReal_inv, ket]

lemma block_herm1 {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    block (a := 1) (s := a + s) ((herm1Alg a s).eval U) = (2 : ℂ)⁻¹ • (U + Uᴴ) := by
  have hl := (LCUEXACT.statement.1 2 1 (a + s) ![1, 1] ![U, Uᴴ] (op1 hadamardMat) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro h; simpa using congrFun h 0)
    (by intro i; fin_cases i
        · exact hU
        · exact AGGWTOMO.conjTranspose_mem_unitaryGroup hU)
    hadamard_mem prep_hadamard).1
  have hev : (herm1Alg a s).eval U = lcuOp (op1 hadamardMat) (select 1 ![U, Uᴴ]) := by
    show hadI a s * (selAlg a s).eval U * hadI a s = _
    rw [eval_selAlg hU, lcuOp, hadamard_herm, hadI]
  rw [hev, hl]
  simp [normOne, lcu, Fin.sum_univ_two]
  norm_num


/-! ## Two ancilla registers as one -/

/-- `1 + (a + s)` qubits counted as `(1 + a) + s`. -/
lemma reassoc (a s : ℕ) : 1 + (a + s) = (1 + a) + s :=
  (Nat.add_assoc 1 a s).symm

lemma agree_castW {n n' : ℕ} (h : n = n') (z z' : Qubits n') : Agree (castW h) z z' := by
  intro j hj
  exact absurd (show castW h (Fin.cast h.symm j) = j from Fin.ext rfl) (hj _)

lemma append_zero_comp (x : Qubits s) :
    (Fin.append (0 : Qubits (1 + a)) x) ∘ castW (reassoc a s) =
      Fin.append (0 : Qubits 1) (Fin.append (0 : Qubits a) x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · have hj : castW (reassoc a s) (Fin.castAdd (a + s) j) = Fin.castAdd s (Fin.castAdd a j) :=
      Fin.ext rfl
    simp only [Function.comp_apply, hj, Fin.append_left, Pi.zero_apply]
  · refine Fin.addCases (fun l => ?_) (fun m => ?_) k
    · have hl : castW (reassoc a s) (Fin.natAdd 1 (Fin.castAdd s l)) =
          Fin.castAdd s (Fin.natAdd 1 l) := Fin.ext rfl
      simp only [Function.comp_apply, hl, Fin.append_left, Fin.append_right, Pi.zero_apply]
    · have hm : castW (reassoc a s) (Fin.natAdd 1 (Fin.natAdd a m)) = Fin.natAdd (1 + a) m :=
        Fin.ext (by simp [castW]; omega)
      simp only [Function.comp_apply, hm, Fin.append_right]

lemma block_castW (M : Op (1 + (a + s))) :
    block (a := 1 + a) (s := s) (embed (castW (reassoc a s)) M) =
      block (a := a) (s := s) (block (a := 1) (s := a + s) M) := by
  ext x y
  rw [block_apply, block_apply, block_apply, embed_apply, ite_eq_left (agree_castW _ _ _),
    append_zero_comp, append_zero_comp]

lemma block_add {n m : ℕ} (M N : Op (n + m)) : block (M + N) = block M + block N := by
  simp only [block, Matrix.mul_add, Matrix.add_mul]

lemma block_smul {n m : ℕ} (c : ℂ) (M : Op (n + m)) : block (c • M) = c • block M := by
  simp only [block, Matrix.mul_smul, Matrix.smul_mul]

lemma block_conjTranspose {n m : ℕ} (M : Op (n + m)) : block Mᴴ = (block M)ᴴ := by
  simp only [block, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! ## The Hermitian part -/

/-- `K = (B + B†)/2` for the block `B` of `U`. -/
def hpart (U : Op (a + s)) : Op s :=
  (2 : ℂ)⁻¹ • (block U + (block U)ᴴ)

lemma hpart_herm (U : Op (a + s)) : (hpart U).IsHermitian := by
  rw [IsHermitian, hpart, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
    add_comm]
  congr 1
  simp

/-- **The algorithm of the Hermitian part**, on `(1 + a) + s` qubits. -/
def hermAlg (a s : ℕ) : Alg (a + s) ((1 + a) + s) :=
  .place (herm1Alg a s) (castW (reassoc a s))

lemma uses_hermAlg : (hermAlg a s).uses = 3 :=
  rfl

lemma hermAlg_enc {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    IsBlockEncoding 1 (1 + a) 0 (hpart U) ((hermAlg a s).eval U) := by
  refine ⟨Alg.eval_mem hU _, one_pos, le_rfl, ?_⟩
  have hb : block (a := 1 + a) (s := s) ((hermAlg a s).eval U) = hpart U := by
    show block (embed (castW (reassoc a s)) ((herm1Alg a s).eval U)) = _
    rw [block_castW, block_herm1 hU, block_smul, block_add, block_conjTranspose, hpart]
  rw [hb, Complex.ofReal_one, one_smul, sub_self, norm_zero]

/-- **`‖αK − H‖ ≤ δ`.** -/
lemma norm_herm_sub_le {α δ : ℝ} {H : Op s} {U : Op (a + s)} (hH : H.IsHermitian)
    (hU : IsBlockEncoding α a δ H U) : ‖(α : ℂ) • hpart U - H‖ ≤ δ := by
  set D : Op s := H - (α : ℂ) • block U
  have hD : ‖D‖ ≤ δ := hU.2.2.2
  have hDh : Dᴴ = H - (α : ℂ) • (block U)ᴴ := by
    simp only [D, conjTranspose_sub, conjTranspose_smul, hH.eq, Complex.star_def,
      Complex.conj_ofReal]
  have heq : (α : ℂ) • hpart U - H = -((2 : ℂ)⁻¹ • (D + Dᴴ)) := by
    rw [hDh, hpart]
    simp only [D, smul_add, smul_sub, smul_smul]
    module
  rw [heq, norm_neg, norm_smul]
  have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
  rw [h2]
  calc 2⁻¹ * ‖D + Dᴴ‖ ≤ 2⁻¹ * (‖D‖ + ‖Dᴴ‖) := by gcongr; exact norm_add_le _ _
    _ = ‖D‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
    _ ≤ δ := hD

end

end QCertBench.MATPOWER
