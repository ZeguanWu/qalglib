import QCertBench.PAULIYZ.Closed
import QCertBench.CIRCUIT.Basic

/-!
# PAULIYZ: the `σ_z` rule

`P^a_{z,±}|G⟩ = (1/√2) |z,±⟩^a ⊗ U^a_{z,±}|G ∖ a⟩` exactly (HDERVB06 Eqs. (96), (99), (102)): the
closed form across `vertexSplit a` (`graphState_split`) with `G_X = G ∖ a`; the crossing sign is
`∏_{b∈N_a} (−1)^{x_b}` when `x_a = 1` and `1` when `x_a = 0`, the entries of `U^a_{z,±}`.
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Diagonal operators on the register -/

/-- A one-site diagonal operator is diagonal on the register. -/
lemma onSite_diagonal (a : V) (d : Fin 2 → ℂ) :
    onSite a (Matrix.diagonal d) = Matrix.diagonal fun x : VQubits V => d (x a) := by
  ext x y
  rw [onSite_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [show (if x = y then d (x a) else 0) = 0 by simp [hxy]]
    by_cases h : ∀ b, b ≠ a → x b = y b
    · have h' : x a ≠ y a := fun h' => hxy (funext fun b => if hb : b = a then hb ▸ h' else h b hb)
      simp [h']
    · simp [h]

/-- `σ_z^U` is diagonal with entry `∏_{b∈U} (−1)^{x_b}`. -/
lemma onSet_Z_diagonal {W : Type*} [Fintype W] [DecidableEq W] (U : Finset W) :
    onSet U (pauliMat 3) =
      Matrix.diagonal fun x : VQubits W => ∏ b, if b ∈ U ∧ x b = 1 then (-1 : ℂ) else 1 := by
  ext x y
  rw [onSet, siteProd_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    refine Finset.prod_congr rfl fun b _ => ?_
    by_cases hb : b ∈ U
    · have : ∀ i : Fin 2, pauliZMat i i = if i = 1 then -1 else 1 := by
        intro i; fin_cases i <;> simp [pauliZMat]
      simp [hb, pauliMat, this]
    · simp [hb]
  · simp only [hxy, ite_false]
    obtain ⟨b, hb⟩ : ∃ b, x b ≠ y b := Function.ne_iff.1 hxy
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    have hz : ∀ i j : Fin 2, i ≠ j → pauliZMat i j = 0 := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [pauliZMat]
    split_ifs
    · simpa [pauliMat] using hz _ _ hb
    · simpa [Matrix.one_apply] using hb

/-- `P_{z,±} = |z,±⟩⟨z,±|` is diagonal. -/
lemma pauliProj_three (s : Fin 2) :
    pauliProj 3 s = Matrix.diagonal fun i => if i = s then 1 else 0 := by
  ext i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [pauliProj, pauliMat, pauliZMat, sgn] <;> norm_num

/-! ## The entries -/

lemma graphState_bot_fin_one (y : VQubits (Fin 1)) :
    graphState (⊥ : SimpleGraph (Fin 1)) y = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [graphState_empty_graph, VLocal.prodState_plus_apply, Fintype.card_fin, pow_one]

/-- **`⟨x|G⟩` across `vertexSplit a`**: `⟨x|G⟩ = (1/√2) ⟨x_{V∖a}|G ∖ a⟩ (−1)^{x_a Σ_{b∈N_a} x_b}`. -/
lemma graphState_vertexSplit (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (x : VQubits V) :
    graphState G x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * graphState (deleteVertex G a) (fun b => x b.1) *
      (if x a = 1 then ∏ b : {b // b ≠ a}, if G.Adj a b.1 ∧ x b.1 = 1 then (-1 : ℂ) else 1
        else 1) := by
  rw [graphState_split (vertexSplit a) G (deleteVertex G a) (⊥ : SimpleGraph (Fin 1))
    (fun _ _ => Iff.rfl) (fun _ _ => by simp) x, graphState_bot_fin_one]
  simp only [vertexSplit_inl]
  rw [mul_comm (graphState (deleteVertex G a) _)]
  congr 1
  rw [crossCount]
  simp only [vertexSplit_inl, vertexSplit_inr, Finset.univ_unique, Finset.sum_singleton]
  rw [← Finset.prod_pow_eq_pow_sum]
  split_ifs with ha
  · refine Finset.prod_congr rfl fun b _ => ?_
    simp only [ha, and_true, G.adj_comm b.1 a]
    split_ifs <;> simp
  · refine Finset.prod_eq_one fun b _ => ?_
    simp [ha]

/-! ## The rule -/

/-- **The `σ_z` rule** (HDERVB06 Eqs. (96), (99), (102); HEB04 Eqs. (31), (35), (36)). -/
theorem zRule_apply (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) :
    pauliMeas a 3 s (graphState G) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        withVertex a (zKet s) (vact (uZ G a s) (graphState (deleteVertex G a))) := by
  ext x
  rw [pauliMeas, pauliProj_three, onSite_diagonal, VLocal.vact_diagonal_apply,
    graphState_vertexSplit G a x, PiLp.smul_apply, smul_eq_mul, withVertex, relabel_apply,
    vtensor_apply]
  simp only [vertexSplit_inl, vertexSplit_inr, zKet, ket_apply]
  have hk : ((fun _ : Fin 1 => x a) = fun _ => s) ↔ x a = s :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  simp only [hk]
  by_cases hs : x a = s
  · rw [ite_eq_left hs, one_mul, mul_one, ← hs]
    generalize x a = t
    fin_cases t
    · simp [uZ, vact_one_apply]
    · simp only [uZ, Fin.mk_one, one_ne_zero, ite_false, ite_true, onSet_Z_diagonal,
        VLocal.vact_diagonal_apply, nbhdDel, Finset.mem_filter, Finset.mem_univ, true_and]
      ring
  · simp [hs]

end

end QCertBench.PAULIYZ
