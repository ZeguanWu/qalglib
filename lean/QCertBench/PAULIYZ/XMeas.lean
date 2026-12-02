import QCertBench.PAULIYZ.XRule

/-!
# PAULIX: the isolated vertex and the `σ_x` measurement

* `graphState_isolated`: for an isolated `a`, `|G⟩ = |x,+⟩^a ⊗ |G ∖ a⟩` (the closed form across
  `vertexSplit a` has no crossing edges; HDERVB06 footnote 19).
* `pauliMeas_withVertex`: `P^a` acts on `|φ⟩^a ⊗ χ` through `φ` alone.
* `xIsolated_apply`, `xMeasurement_apply`: the claims `XIsolated` and `XMeasurement`.
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP QCertBench.OPENGRAPH

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `P^a` acts on `|φ⟩^a ⊗ χ` through `φ`. -/
lemma pauliMeas_withVertex (a : V) (j : Fin 4) (s : Fin 2) (φ : State 1) (χ : VState {b // b ≠ a}) :
    pauliMeas a j s (withVertex a φ χ) = withVertex a (act (op1 (pauliProj j s)) φ) χ := by
  rw [pauliMeas, onSite_eq_siteProd, siteProd_withVertex, Function.update_self]
  congr 1
  rw [siteProd_congr (B' := fun _ => 1) fun b => Function.update_of_ne b.2 _ _, siteProd_one,
    vact_one_apply]

/-- **The isolated vertex**: `|G⟩ = |x,+⟩^a ⊗ |G ∖ a⟩` (HDERVB06 footnote 19, p. 36). -/
theorem graphState_isolated (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (hiso : ∀ b, ¬ G.Adj a b) :
    graphState G = withVertex a (xKet 0) (graphState (deleteVertex G a)) := by
  ext x
  rw [graphState_vertexSplit, withVertex_apply]
  have hp : (∏ b : {b // b ≠ a}, if G.Adj a b.1 ∧ x b.1 = 1 then (-1 : ℂ) else 1) = 1 :=
    Finset.prod_eq_one fun b _ => by simp [hiso b.1]
  rw [hp, ite_self, mul_one]
  simp only [xKet, sgn, PiLp.toLp_apply, ite_true, ite_self, mul_one]
  ring

lemma act_pauliProj_x_xKet_zero :
    act (op1 (pauliProj 1 0)) (xKet 0) = xKet 0 ∧ act (op1 (pauliProj 1 1)) (xKet 0) = 0 := by
  constructor <;> refine state1_ext ?_ ?_ <;>
    simp [op1_apply_state, pauliProj, pauliMat, pauliXMat, sgn, xKet] <;> ring

/-- **`σ_x` at an isolated vertex** (claim `XIsolated`). -/
theorem xIsolated_apply (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (hiso : ∀ b, ¬ G.Adj a b) :
    pauliMeas a 1 0 (graphState G) = graphState G ∧ pauliMeas a 1 1 (graphState G) = 0 ∧
      graphState G = withVertex a (xKet 0) (graphState (deleteVertex G a)) := by
  have hG := graphState_isolated G a hiso
  obtain ⟨h0, h1⟩ := act_pauliProj_x_xKet_zero
  refine ⟨?_, ?_, hG⟩
  · rw [hG, pauliMeas_withVertex, h0]
  · rw [hG, pauliMeas_withVertex, h1]
    ext x
    rw [withVertex_apply]
    simp

lemma uX_mem (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0) (s : Fin 2) :
    uX G h s ∈ unitaryGroup (VQubits {b // b ≠ a}) ℂ :=
  Submonoid.mul_mem _ (onSite_mem_unitaryGroup _ (expPauli_mul_conjTranspose _ _))
    (onSet_mem_unitaryGroup _ (by rw [pauliMat_conjTranspose, pauliMat_mul_self]))

/-- **The `σ_x` measurement** (claim `XMeasurement`). -/
theorem xMeasurement_apply (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    IsProjMeas (pauliMeas a 1) ∧
    (∀ (b0 : V) (h : G.Adj a b0) (s : Fin 2),
      prob (pauliMeas a 1) (graphState G) s = 1 / 2 ∧
      VEqUpToPhase (post (pauliMeas a 1) (graphState G) s)
        (withVertex a (xKet s) (vact (uX G h s) (graphState (xGraph G h))))) ∧
    ((∀ b, ¬ G.Adj a b) →
      prob (pauliMeas a 1) (graphState G) 0 = 1 ∧
        post (pauliMeas a 1) (graphState G) 0 = graphState G) := by
  refine ⟨isProjMeas_pauliMeas a 1, fun b0 h s => ?_, fun hiso => ?_⟩
  · obtain ⟨c, hc, hx⟩ := xRule_apply G h s
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hc
      exact absurd hc.symm (by positivity)
    obtain ⟨hp, hq⟩ := prob_post_of_eq (pauliMeas a 1) _ _ s c
      (norm_rule_state a (xKet s) (norm_xKet s) (uX_mem G h s) _) hx
    refine ⟨?_, ?_⟩
    · rw [hp, hc, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [hq]
      exact vEqUpToPhase_of_post c hc0 _
  · have h0 := (xIsolated_apply G a hiso).1
    refine ⟨?_, ?_⟩
    · rw [prob, h0, norm_graphState, one_pow]
    · rw [post, h0, norm_graphState, Complex.ofReal_one, inv_one, one_smul]

end

end QCertBench.PAULIYZ
