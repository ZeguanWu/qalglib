import QCertBench.PAULIYZ.XGraph

/-!
# PAULIX: the `σ_x` rule

HDERVB06 Eq. (103), `P^a_{x,±} = U^τ_{b_0} P^a_{y,±} U^{τ†}_{b_0}` "along the same lines" (also HEB04
p. 11), written out: `U^{τ†}_{b_0}|G⟩ ≐ |τ_{b_0}(G)⟩`; the `σ_y` rule on `τ_{b_0}(G)` at `a`; at `a`,
`e^{iπ/4σ_z}|y,±⟩ ≐ |x,±⟩`; on the other vertices, the factors of `U^τ_{b_0}(G)` times `U^a_{y,±}` of
`τ_{b_0}(G)` equal `U^a_{x,±}` times `U^τ_{b_0}(G″)` up to a phase, site by site (`site_compare`),
for `G″ = τ_a(τ_{b_0}(G)) − a`; and the LC rule at `b_0` on `G″`.
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP

noncomputable section

universe u

/-! ## One-qubit identities at `b_0` -/

/-- `e^{−iπ/4σ_x} e^{−iπ/4σ_z} = e^{iπ/4σ_y} e^{−iπ/4σ_x}`. -/
lemma clifford_b0_plus :
    expPauli (-(Real.pi / 4)) 1 * expPauli (-(Real.pi / 4)) 3 =
      expPauli (Real.pi / 4) 2 * expPauli (-(Real.pi / 4)) 1 := by
  obtain ⟨_, hx⟩ := expPauli_quarter_entries 1 (by decide)
  obtain ⟨_, hz⟩ := expPauli_quarter_entries 3 (by decide)
  obtain ⟨hy, _⟩ := expPauli_quarter_entries 2 (by decide)
  rw [hx, hz, hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- `e^{−iπ/4σ_x} e^{iπ/4σ_z} = e^{−iπ/4σ_y} e^{−iπ/4σ_x}`. -/
lemma clifford_b0_minus :
    expPauli (-(Real.pi / 4)) 1 * expPauli (Real.pi / 4) 3 =
      expPauli (-(Real.pi / 4)) 2 * expPauli (-(Real.pi / 4)) 1 := by
  obtain ⟨_, hx⟩ := expPauli_quarter_entries 1 (by decide)
  obtain ⟨hz, _⟩ := expPauli_quarter_entries 3 (by decide)
  obtain ⟨_, hy⟩ := expPauli_quarter_entries 2 (by decide)
  rw [hx, hz, hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- `σ_z e^{iπ/4σ_z} = i e^{−iπ/4σ_z}`. -/
lemma Z_mul_expPauli_z :
    pauliMat 3 * expPauli (Real.pi / 4) 3 = Complex.I • expPauli (-(Real.pi / 4)) 3 := by
  rw [pauliMat_mul_expPauli_of_comm (by decide), expPauli_z_mul_Z]

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## The steps -/

/-- **HDERVB06 Eq. (103)** on the register: `P^a_{x,±} = U^τ_{b_0} P^a_{y,±} U^{τ†}_{b_0}` for
`b_0 ∈ N_a`. -/
theorem onSite_pauliProj_x (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0)
    (s : Fin 2) :
    onSite a (pauliProj 1 s) = lcOp G b0 * onSite a (pauliProj 2 s) * (lcOp G b0)ᴴ := by
  rw [lcOp_eq_siteProd, conj_onSite _ (lcFactor_unitary G b0), lcFactor_of_adj G b0 h.symm,
    conj_z_pauliProj_y]

/-- The one-site factors on the remaining vertices, compared site by site. -/
theorem site_compare (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0)
    (s : Fin 2) (b : {b // b ≠ a}) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      lcFactor G b0 b.1 * (if b ∈ nbhdDel (localComp G b0) a a then
          expPauli (if s = 0 then -(Real.pi / 4) else Real.pi / 4) 3 else 1) =
        c • (Function.update (fun _ : {b // b ≠ a} => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (keptVertex G h)
            (expPauli (if s = 0 then Real.pi / 4 else -(Real.pi / 4)) 2) b *
          (if b ∈ (if s = 0 then Finset.univ.filter fun b : {b // b ≠ a} =>
              G.Adj a b.1 ∧ ¬ G.Adj b0 b.1 ∧ b.1 ≠ b0
            else Finset.univ.filter fun b : {b // b ≠ a} => G.Adj b0 b.1 ∧ ¬ G.Adj a b.1) then
            pauliMat 3 else 1) *
          lcFactor (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h) b) := by
  have hN : b ∈ nbhdDel (localComp G b0) a a ↔ Xor (G.Adj a b.1) (G.Adj b0 b.1) := by
    simp only [nbhdDel, Finset.mem_filter, Finset.mem_univ, true_and, adj_a_tau_b0 G h, ne_eq,
      b.2.symm, not_false_eq_true, true_and]
  have hb0 : (b = keptVertex G h) ↔ b.1 = b0 := ⟨fun h' => h' ▸ rfl, fun h' => Subtype.ext h'⟩
  have hL2 : lcFactor (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h) b =
      if b.1 = b0 then expPauli (-(Real.pi / 4)) 1
      else if G.Adj a b.1 then expPauli (Real.pi / 4) 3 else 1 := by
    simp only [lcFactor, hb0, adj_b0_xgraph G h]
    by_cases h' : b.1 = b0 <;> simp [h']
  rw [hL2]
  by_cases hbb : b.1 = b0
  · have hupd : Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (keptVertex G h)
        (expPauli (if s = 0 then Real.pi / 4 else -(Real.pi / 4)) 2) b =
        expPauli (if s = 0 then Real.pi / 4 else -(Real.pi / 4)) 2 := by
      rw [hb0.2 hbb, Function.update_self]
    refine ⟨1, by simp, ?_⟩
    rw [hupd, one_smul]
    have hNb : b ∈ nbhdDel (localComp G b0) a a := by
      rw [hN, hbb]; unfold Xor; simp [h]
    simp only [hNb, ite_true, hbb, lcFactor_self, ite_true]
    fin_cases s
    · simpa [hbb] using clifford_b0_plus
    · simpa [hbb] using clifford_b0_minus
  · have hupd : Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (keptVertex G h)
        (expPauli (if s = 0 then Real.pi / 4 else -(Real.pi / 4)) 2) b = 1 := by
      rw [Function.update_of_ne (fun h' => hbb (hb0.1 h'))]
    rw [hupd, Matrix.one_mul]
    have hL1 : lcFactor G b0 b.1 = if G.Adj b0 b.1 then expPauli (Real.pi / 4) 3 else 1 := by
      simp [lcFactor, hbb]
    rw [hL1]
    simp only [hbb, ite_false]
    by_cases ha : G.Adj a b.1 <;> by_cases hb : G.Adj b0 b.1
    · have : ¬ b ∈ nbhdDel (localComp G b0) a a := by rw [hN]; unfold Xor; simp [ha, hb]
      refine ⟨1, by simp, ?_⟩
      fin_cases s <;> simp [this, ha, hb, hbb]
    · have : b ∈ nbhdDel (localComp G b0) a a := by rw [hN]; unfold Xor; simp [ha, hb]
      fin_cases s
      · refine ⟨-Complex.I, by simp, ?_⟩
        simp [this, ha, hb, hbb, Z_mul_expPauli_z, smul_smul]
      · refine ⟨1, by simp, ?_⟩
        simp [this, ha, hb]
    · have : b ∈ nbhdDel (localComp G b0) a a := by rw [hN]; unfold Xor; simp [ha, hb]
      fin_cases s
      · refine ⟨1, by simp, ?_⟩
        simp [this, ha, hb, hbb, expPauli_mul, expPauli_zero]
      · refine ⟨Complex.I, by simp, ?_⟩
        simp [this, ha, hb, expPauli_quarter_sq (j := 3) (by decide)]
    · have : ¬ b ∈ nbhdDel (localComp G b0) a a := by rw [hN]; unfold Xor; simp [ha, hb]
      refine ⟨1, by simp, ?_⟩
      fin_cases s <;> simp [this, ha, hb, hbb]

/-- **The factors off `a`**: `(⊗_{b≠a} U^τ_{b_0}(G)_b) U^a_{y,±}(τ_{b_0}(G)) = c U^a_{x,±} U^τ_{b_0}(G″)`
with `|c| = 1`. -/
theorem factors_compare (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0)
    (s : Fin 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (siteProd fun b : {b // b ≠ a} => lcFactor G b0 b.1) * uY (localComp G b0) a s =
        c • (uX G h s * lcOp (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h)) := by
  choose c hc hcmp using site_compare G h s
  refine ⟨∏ b, c b, by rw [norm_prod]; exact Finset.prod_eq_one fun b _ => hc b, ?_⟩
  rw [uY, onSet, siteProd_mul, funext hcmp, siteProd_smul_factor', uX, onSite_eq_siteProd, onSet,
    siteProd_mul, lcOp_eq_siteProd, siteProd_mul]

/-- `U^τ_{b_0}(G″)|G″⟩ = c |τ_{b_0}(G″)⟩` with `|c| = 1` (the LC rule at `b_0` on `G″`). -/
theorem lcOp_xgraph (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      vact (lcOp (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h))
        (graphState (deleteVertex (localComp (localComp G b0) a) a)) = c • graphState (xGraph G h) := by
  obtain ⟨c, hc, hst⟩ := lcRule_vertex (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    exact zero_ne_one hc
  refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], ?_⟩
  have hx : graphState (xGraph G h) =
      graphState (localComp (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h)) :=
    graphState_congr' rfl
  rw [hx, hst, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-! ## The rule -/

/-- **The `σ_x` rule** at a non-isolated vertex, for any `b_0 ∈ N_a` (HDERVB06 Eqs. (98), (101), (103);
HEB04 Eqs. (33)–(35), (53)), up to a global phase, in the `τ` form. -/
theorem xRule_apply (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0) (s : Fin 2) :
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      pauliMeas a 1 s (graphState G) =
        c • withVertex a (xKet s) (vact (uX G h s) (graphState (xGraph G h))) := by
  obtain ⟨c₁, hc₁, h₁⟩ := lcOp_conjTranspose_graphState G b0
  obtain ⟨c₂, hc₂, h₂⟩ := yRule_apply (localComp G b0) a s
  obtain ⟨c₃, hc₃, h₃⟩ := expPauli_z_yKet s
  obtain ⟨c₄, hc₄, h₄⟩ := factors_compare G h s
  obtain ⟨c₅, hc₅, h₅⟩ := lcOp_xgraph G h
  refine ⟨c₁ * c₂ * c₃ * c₄ * c₅, ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, hc₁, hc₂, hc₃, hc₄, hc₅]
    ring
  · rw [pauliMeas, onSite_pauliProj_x G h s, vact_mul_apply, vact_mul_apply, h₁, map_smul,
      ← pauliMeas, h₂, map_smul, map_smul, lcOp_eq_siteProd, siteProd_withVertex,
      lcFactor_of_adj G b0 h.symm, h₃, ← vact_mul_apply, h₄, vact_smul, _root_.smul_apply,
      vact_mul_apply, h₅, map_smul, withVertex_smul_left, withVertex_smul_right,
      withVertex_smul_right, smul_smul, smul_smul, smul_smul, smul_smul]

/-- **The `σ_x` rule in HEB04's form** (Eqs. (33)–(35), (37)). -/
theorem xRule_heb37 (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0) (s : Fin 2) :
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      pauliMeas a 1 s (graphState G) =
        c • withVertex a (xKet s) (vact (uX G h s) (graphState (heb37Graph G a b0))) := by
  rw [← graphState_congr' (xGraph_eq_heb37 G h)]
  exact xRule_apply G h s

end

end QCertBench.PAULIYZ
