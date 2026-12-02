import QCertBench.COUNT.Statement
import QCertBench.AE.Main

/-!
# COUNT: the reduction to amplitude estimation

`W` is unitary and `W|0⟩` is uniform; `a = t/N` (BHMT p. 20). BHT's `Count(F, P)` applies `F_P` in
step 4 where BHMT's `Est_Amp(W, F, P)` applies `F_P⁻¹`. Since
`(F_P)_{y,j} = ω^{yj} = conj(ω^{j(P−y)}) = (F_P⁻¹)_{P−y, j}`, the two final states agree up to the
relabeling `y ↦ P − y` (AE's `mirror`), which `sin²(πy/P)` does not see.
-/

namespace QCertBench.COUNT

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped Kronecker

noncomputable section

variable {n : ℕ}

/-! ## `W` and `a = t/N` -/

/-- `W` is unitary. -/
lemma walsh_unitary (n : ℕ) : walsh n ∈ unitaryGroup (Qubits n) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) _

/-- `G_F` is unitary. -/
lemma grover_unitary (F : Qubits n → Fin 2) : grover F ∈ unitaryGroup (Qubits n) ℂ :=
  AE.iterOp_mem_unitaryGroup (walsh_unitary n) F

/-- `W|0⟩ = 2^{−n/2} ∑_x |x⟩` (QPE's Hadamard layer). -/
lemma act_walsh_zero (n : ℕ) :
    act (walsh n) (ket 0) = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ • ∑ x : Qubits n, ket x :=
  QPE.act_hadamards_zero

lemma walsh_zero_apply (x : Qubits n) :
    act (walsh n) (ket 0) x = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ := by
  have h := QPE.sum_smul_ket_apply (fun _ : Qubits n => ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹) x
  rw [act_walsh_zero, Finset.smul_sum]
  exact h

/-- `t ≤ N`. -/
lemma solutions_le (F : Qubits n → Fin 2) : solutions F ≤ 2 ^ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Qubits n)) (fun x => F x = 1)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- **`a = t/N`** (BHMT p. 20). -/
lemma goodProb_walsh (F : Qubits n → Fin 2) :
    AA.goodProb F (act (walsh n) (ket 0)) = (solutions F : ℝ) / 2 ^ n := by
  rw [AA.goodProb_eq_sum]
  simp_rw [walsh_zero_apply]
  rw [Finset.sum_const, nsmul_eq_mul, solutions]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hn : ‖((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 ^ n := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt h2.le, one_div]
  rw [hn, mul_one_div]

/-! ## The relabeling `y ↦ P − y` -/

/-- AE's `mirror` is an involution. -/
lemma mirror_mirror {M : ℕ} [NeZero M] (y : Fin M) : AE.mirror (AE.mirror y) = y := by
  apply Fin.ext
  show (M - (M - (y : ℕ)) % M) % M = y
  by_cases hy : (y : ℕ) = 0
  · simp [hy]
  · have hlt : M - (y : ℕ) < M :=
      Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne M)) (Nat.pos_of_ne_zero hy)
    rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self y.isLt.le, Nat.mod_eq_of_lt y.isLt]

/-- `mirror` as a permutation. -/
def mirrorEquiv (M : ℕ) [NeZero M] : Fin M ≃ Fin M :=
  Function.Involutive.toPerm _ mirror_mirror

@[simp] lemma mirrorEquiv_apply {M : ℕ} [NeZero M] (y : Fin M) : mirrorEquiv M y = AE.mirror y :=
  rfl

/-- `(F_M)_{y,j} = conj((F_M)_{j, M−y})`: `ω^{yj} ω^{j(M−y)} = 1`. -/
lemma dft_eq_star_mirror {M : ℕ} [NeZero M] (y j : Fin M) :
    DFT.dft M y j = star (DFT.dft M j (AE.mirror y)) := by
  rw [DFT.dft_apply, DFT.dft_apply, star_mul', DFT.star_scale, DFT.star_root_pow]
  congr 1
  have hym : ((y : ℕ) + (AE.mirror y : ℕ)) % M = 0 := by
    show ((y : ℕ) + (M - (y : ℕ)) % M) % M = 0
    rw [Nat.add_mod_mod, Nat.add_sub_cancel' y.isLt.le, Nat.mod_self]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hym
  have hprod : DFT.root M ^ ((y : ℕ) * (j : ℕ)) * DFT.root M ^ ((j : ℕ) * (AE.mirror y : ℕ)) = 1 := by
    rw [← pow_add, show (y : ℕ) * (j : ℕ) + (j : ℕ) * (AE.mirror y : ℕ) =
      (j : ℕ) * ((y : ℕ) + (AE.mirror y : ℕ)) by ring, hq,
      show (j : ℕ) * (M * q) = M * ((j : ℕ) * q) by ring, pow_mul, DFT.root_pow_self, one_pow]
  rw [_root_.zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left hprod

/-- `(A ⊗ I)Φ` at `(y, z)` is `∑_j A_{yj} Φ(j, z)`. -/
lemma jointAct_kron_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (Φ : AE.JointState M n)
    (y : Fin M) (z : Qubits n) :
    AE.jointAct (A ⊗ₖ (1 : Op n)) Φ (y, z) = ∑ j, A y j * Φ (j, z) := by
  rw [AE.jointAct_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single z]
  · simp [kroneckerMap_apply]
  · intro w _ hw
    simp [kroneckerMap_apply, one_apply, Ne.symm hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **BHT's state against BHMT's**: `Count(F, P)` at `(y, z)` is `Est_Amp(W, F, P)` at
`(P − y, z)`. -/
lemma countState_apply {P : ℕ} [NeZero P] (F : Qubits n → Fin 2) (y : Fin P) (z : Qubits n) :
    countState P F (y, z) = AE.estAmpState P (walsh n) F (AE.mirror y, z) := by
  rw [AE.estAmpState_eq, countState, countOp, AE.jointAct_mul, AE.jointAct_mul,
    jointAct_kron_apply, jointAct_kron_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [BHMTPHASE.inv_dft_apply, ← dft_eq_star_mirror]
  rfl

/-- **The outcome law**: `Count(F, P)` measures `y` with the probability that `Est_Amp(W, F, P)`
measures `P − y`. -/
lemma countProb_eq {P : ℕ} [NeZero P] (F : Qubits n → Fin 2) (y : Fin P) :
    countProb P F y = AE.estAmpProb P (walsh n) F (AE.mirror y) := by
  rw [countProb, AE.estAmpProb, AE.prob_firstMeas, AE.prob_firstMeas]
  simp_rw [countState_apply]

lemma output_mirror (N : ℕ) {P : ℕ} [NeZero P] (y : Fin P) :
    output N P (AE.mirror y : Fin P) = output N P y := by
  rw [output, output, AE.estimate_mirror]

/-- **`Reduction`.** -/
theorem reduction : Reduction := fun n F =>
  ⟨walsh_unitary n, act_walsh_zero n, goodProb_walsh F, fun _ _ y =>
    ⟨countProb_eq F y, output_mirror _ y⟩⟩

end

end QCertBench.COUNT
