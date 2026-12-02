import QCertBench.SCHMIDTGRAPH.Cut

/-!
# SCHMIDTGRAPH: the two forms of the reduced states

* `ptraceL (ketbra ψ) = Σ_x ketbra (⟨x|_A ψ)` and `ptraceR (ketbra ψ) = Σ_y ketbra (⟨y|_B ψ)`: the partial trace
  in the computational basis of the traced side (HEB04 Eq. (75); HDERVB06 Eq. (119)).
* `⟨x|_A |G⟩ = ⟨x|G[A]⟩ U(x)|G − A⟩` (HEB04 Eq. (79)) and `⟨y|_B |G⟩ = ⟨y|G − A⟩ |Γ′y⟩_{G[A]}` (HDERVB06
  Eq. (122)), and `|⟨x|H⟩|² = 2^{−|V(H)|}`.
* `reducedStateB` (HEB04 Eq. (41)) and `basisForm` (HDERVB06 Eq. (117)).
-/

namespace QCertBench.SCHMIDTGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY

noncomputable section

universe u

/-! ## Partial traces of a pure state -/

section Partial

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma ptraceL_ketbra (ψ : VState (X ⊕ Y)) :
    ptraceL (ketbra ψ) = ∑ x : VQubits X, ketbra (braL (vket x) ψ) := by
  ext y y'
  simp only [ptraceL, ketbra, Matrix.of_apply, Matrix.sum_apply, braL_vket]

lemma ptraceR_ketbra (ψ : VState (X ⊕ Y)) :
    ptraceR (ketbra ψ) = ∑ y : VQubits Y, ketbra (braR (vket y) ψ) := by
  ext x x'
  simp only [ptraceR, ketbra, Matrix.of_apply, Matrix.sum_apply, braR_vket]

lemma ketbra_smul {ι : Type*} (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    ketbra (c • ψ) = (c * star c) • ketbra ψ := by
  ext i j
  simp only [ketbra, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  ring

end Partial

/-! ## Entries of graph states -/

lemma graphState_mul_star {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (x : VQubits W) : graphState H x * star (graphState H x) = ((2 : ℂ) ^ Fintype.card W)⁻¹ := by
  rw [QCertBench.PAULIYZ.graphState_pairCount, star_mul', star_pow, star_pow, star_neg, star_one,
    star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm, ← mul_pow, ← mul_pow, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp [inv_pow]

lemma vact_onSet_Z_apply {W : Type*} [Fintype W] [DecidableEq W] (U : Finset W) (ψ : VState W)
    (y : VQubits W) :
    vact (onSet U pauliZMat) ψ y = (∏ b, if b ∈ U ∧ y b = 1 then (-1 : ℂ) else 1) * ψ y := by
  have h := QCertBench.PAULIYZ.onSet_Z_diagonal U
  rw [show pauliMat 3 = pauliZMat from rfl] at h
  rw [h, GRAPHSTATE.VLocal.vact_diagonal_apply]

variable {V : Type u} [Fintype V] [DecidableEq V]

lemma relabel_symm_apply_elim (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (x : VQubits {a // a ∈ A}) (y : VQubits {b // b ∉ A}) :
    relabel (splitEquiv A).symm (graphState G) (Sum.elim x y) = graphState G (joinLabel A x y) :=
  rfl

/-- **HEB04 Eq. (79)**: `⟨x|_A |G⟩ = ⟨x|G[A]⟩ U(x)|G − A⟩`. -/
theorem braL_graphState (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (x : VQubits {a // a ∈ A}) :
    braL (vket x) (relabel (splitEquiv A).symm (graphState G)) =
      graphState (inducedIn G A) x • vact (cutOp G A (zv x)) (graphState (inducedOut G A)) := by
  ext y
  rw [braL_vket, relabel_symm_apply_elim, graphState_join, cross_sign_right, PiLp.smul_apply,
    smul_eq_mul, cutOp, vact_onSet_Z_apply]
  ring

/-- **HDERVB06 Eq. (122)**: `⟨y|_B |G⟩ = ⟨y|G − A⟩ |Γ′y⟩_{G[A]}`. -/
theorem braR_graphState (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (y : VQubits {b // b ∉ A}) :
    braR (vket y) (relabel (splitEquiv A).symm (graphState G)) =
      graphState (inducedOut G A) y • cutKet G A (zv y) := by
  ext x
  rw [braR_vket, relabel_symm_apply_elim, graphState_join, cross_sign_left, PiLp.smul_apply,
    smul_eq_mul, cutKet, graphBasis, vact_onSet_Z_apply]
  ring

/-- The labels in `Fin 2` and the vectors over `𝔽₂ = ZMod 2`. -/
def zvEquiv (ι : Type*) : VQubits ι ≃ (ι → ZMod 2) where
  toFun := zv
  invFun z := fun i => ⟨(z i).val, ZMod.val_lt (z i)⟩
  left_inv x := by
    funext i
    exact Fin.ext (by simp [zv, ZMod.val_natCast, Nat.mod_eq_of_lt (x i).isLt])
  right_inv z := by
    funext i
    simp only [zv]
    exact ZMod.natCast_zmod_val (z i)

lemma rho_relabel (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    relabelOp (splitEquiv A).symm (ketbra (graphState G)) =
      ketbra (relabel (splitEquiv A).symm (graphState G)) :=
  relabelOp_ketbra _ _

/-- **HEB04 Proposition 3, Eq. (41).** -/
theorem reducedStateB_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    rhoB G A = ((2 : ℂ) ^ A.card)⁻¹ •
      ∑ z : {a // a ∈ A} → ZMod 2, ketbra (vact (cutOp G A z) (graphState (inducedOut G A))) := by
  rw [rhoB, rho_relabel, ptraceL_ketbra, Finset.smul_sum]
  simp only [braL_graphState, ketbra_smul, graphState_mul_star, Fintype.card_coe]
  exact Fintype.sum_equiv (zvEquiv _) _ _ fun x => rfl

/-- **HDERVB06 Proposition 8, Eq. (117).** -/
theorem basisForm_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    rhoA G A = ((2 : ℂ) ^ Fintype.card {b // b ∉ A})⁻¹ •
      ∑ y : {b // b ∉ A} → ZMod 2, ketbra (cutKet G A y) := by
  rw [rhoA, rho_relabel, ptraceR_ketbra, Finset.smul_sum]
  simp only [braR_graphState, ketbra_smul, graphState_mul_star]
  exact Fintype.sum_equiv (zvEquiv _) _ _ fun y => rfl

end

end QCertBench.SCHMIDTGRAPH
