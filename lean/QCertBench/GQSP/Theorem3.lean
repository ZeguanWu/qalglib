import QCertBench.GQSP.Reverse

/-!
# GQSP: Theorem 3

`theorem3 : Theorem3` and `theorem3Fwd : Theorem3Fwd`. The reverse direction is
`exists_gqspPoly` with `column`. For the forward direction, (7) for every unitary `U` determines
`P` and `Q`: on `k = 0` qubits the scalar unitaries `U = z`, `|z| = 1`, give `P(z)` and `Q(z)` on
`𝕋`, and a polynomial is determined by its values there (`eq_zero_of_circle`); the pair of the
angles has conditions 1 and 2 (`natDegree_gqspPoly`, `onCircle_gqspPoly`).
-/

namespace QCertBench.GQSP

open Matrix Polynomial QCertBench.CIRCUIT

noncomputable section

lemma append_castAdd {k : ℕ} (a : Fin 2) (y : Qubits k) :
    (fun i : Fin 1 => (Fin.append ![a] y : Qubits (1 + k)) (Fin.castAdd k i)) = ![a] := by
  funext i
  rw [Fin.append_left]

lemma append_natAdd {k : ℕ} (a : Fin 2) (y : Qubits k) :
    (fun j : Fin k => (Fin.append ![a] y : Qubits (1 + k)) (Fin.natAdd 1 j)) = y := by
  funext j
  rw [Fin.append_right]

lemma qubit_ne : (![0] : Qubits 1) ≠ ![1] := by decide

lemma column_apply0 {k : ℕ} (w v : State k) (y : Qubits k) :
    (tensor (ket ![0]) w + tensor (ket ![1]) v) (Fin.append ![0] y) = w y := by
  rw [PiLp.add_apply, tensor_apply, tensor_apply, append_castAdd, append_natAdd, ket_apply,
    ket_apply, if_pos rfl, if_neg qubit_ne]
  ring

lemma column_apply1 {k : ℕ} (w v : State k) (y : Qubits k) :
    (tensor (ket ![0]) w + tensor (ket ![1]) v) (Fin.append ![1] y) = v y := by
  rw [PiLp.add_apply, tensor_apply, tensor_apply, append_castAdd, append_natAdd, ket_apply,
    ket_apply, if_neg qubit_ne.symm, if_pos rfl]
  ring

/-- The first block column is determined by the operator. -/
lemma firstColumn_unique {k : ℕ} {M : Op (1 + k)} {A B A' B' : Op k} (h : FirstColumn M A B)
    (h' : FirstColumn M A' B') (ψ : State k) : act A ψ = act A' ψ ∧ act B ψ = act B' ψ := by
  have e := (h ψ).symm.trans (h' ψ)
  constructor
  · ext y
    have := congrArg (fun f : State (1 + k) => f (Fin.append ![0] y)) e
    simpa only [column_apply0] using this
  · ext y
    have := congrArg (fun f : State (1 + k) => f (Fin.append ![1] y)) e
    simpa only [column_apply1] using this

lemma scalar_mem_unitary {z : ℂ} (hz : ‖z‖ = 1) :
    algebraMap ℂ (Op 0) z ∈ unitaryGroup (Qubits 0) ℂ := by
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hz]
    simp
  rw [Matrix.mem_unitaryGroup_iff, Algebra.algebraMap_eq_smul_one, star_smul, star_one,
    smul_mul_smul_comm, mul_one, hzz, one_smul]

lemma act_algebraMap {k : ℕ} (c : ℂ) (ψ : State k) : act (algebraMap ℂ (Op k) c) ψ = c • ψ := by
  rw [Algebra.algebraMap_eq_smul_one, act_smul, act_one]
  rfl

lemma aeval_scalar (z : ℂ) (P : ℂ[X]) :
    aeval (algebraMap ℂ (Op 0) z) P = algebraMap ℂ (Op 0) (P.eval z) := by
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval]

/-- The basis state of the empty register, a nonzero vector. -/
def psi0 : State 0 :=
  ket (fun i => i.elim0)

lemma psi0_ne : psi0 ≠ 0 := by
  intro h
  have := norm_ket (n := 0) (fun i => i.elim0)
  rw [← psi0, h, norm_zero] at this
  exact zero_ne_one this

/-- If (7) has first block column `(P(U), Q(U))` for every unitary `U`, then `(P, Q)` is the pair of
the angles. -/
theorem poly_eq_of_column {d : ℕ} {θ φ : Fin (d + 1) → ℝ} {lam : ℝ} {P Q : ℂ[X]}
    (hcol : ∀ (k : ℕ) (U : Op k), U ∈ unitaryGroup (Qubits k) ℂ →
      FirstColumn (gqspOp U θ φ lam) (aeval U P) (aeval U Q)) :
    P = (gqspPoly d θ φ lam).1 ∧ Q = (gqspPoly d θ φ lam).2 := by
  have key : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = (gqspPoly d θ φ lam).1.eval z ∧
      Q.eval z = (gqspPoly d θ φ lam).2.eval z := by
    intro z hz
    obtain ⟨h1, h2⟩ := firstColumn_unique (hcol 0 _ (scalar_mem_unitary hz))
      (column (algebraMap ℂ (Op 0) z) d θ φ lam) psi0
    rw [aeval_scalar, aeval_scalar, act_algebraMap, act_algebraMap] at h1 h2
    exact ⟨smul_left_injective ℂ psi0_ne h1, smul_left_injective ℂ psi0_ne h2⟩
  constructor
  · rw [← sub_eq_zero]
    apply eq_zero_of_circle
    intro z hz
    rw [eval_sub, (key z hz).1, sub_self]
  · rw [← sub_eq_zero]
    apply eq_zero_of_circle
    intro z hz
    rw [eval_sub, (key z hz).2, sub_self]

/-- **MW23 Theorem 3.** -/
theorem theorem3 : Theorem3 := by
  intro d P Q
  constructor
  · rintro ⟨θ, φ, lam, hcol⟩
    obtain ⟨hd1, hd2⟩ := natDegree_gqspPoly d θ φ lam
    obtain ⟨hP, hQ⟩ := poly_eq_of_column hcol
    rw [hP, hQ]
    exact ⟨hd1, hd2, onCircle_gqspPoly d θ φ lam⟩
  · rintro ⟨hP, hQ, h⟩
    obtain ⟨θ, φ, lam, hpoly⟩ := exists_gqspPoly d P Q hP hQ h
    refine ⟨θ, φ, lam, fun k U _ => ?_⟩
    have := column U d θ φ lam
    rwa [hpoly] at this

/-- **MW23 Theorem 3, the forward direction as its proof states it.** -/
theorem theorem3Fwd : Theorem3Fwd := by
  intro d θ φ lam
  obtain ⟨h1, h2⟩ := natDegree_gqspPoly d θ φ lam
  exact ⟨_, _, h1, h2, onCircle_gqspPoly d θ φ lam, fun k U _ => column U d θ φ lam⟩

end

end QCertBench.GQSP
