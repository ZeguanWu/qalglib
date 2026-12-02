import QCertBench.PAULIYZ.Local

/-!
# PAULIYZ: the `σ_y` rule

HDERVB06 Eqs. (104)–(105): `P^a_{y,±} = U^τ_a P^a_{z,∓} U^{τ†}_a`, `U^{τ†}_a|G⟩ ≐ |τ_a(G)⟩` (item
LOCALCOMP's LC rule for `τ_a(G)`, with `τ_a ∘ τ_a = id`), the `σ_z` rule on `τ_a(G)`, and the factors
of `U^τ_a`: `e^{−iπ/4σ_x}|z,∓⟩ ≐ |y,±⟩` at `a` and `e^{iπ/4σ_z}σ_z^{[∓]} ≐ e^{∓iπ/4σ_z}` on `N_a`.
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## The LC unitary at `a` -/

omit [Fintype V] in
lemma lcFactor_unitary (G : SimpleGraph V) [DecidableRel G.Adj] (a v : V) :
    lcFactor G a v * (lcFactor G a v)ᴴ = 1 := by
  unfold lcFactor
  split_ifs <;> simp [expPauli_mul_conjTranspose]

/-- `U^τ_a(τ_a(G)) = U^τ_a(G)`: local complementation at `a` keeps `N_a`. -/
lemma lcOp_localComp (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    lcOp (localComp G a) a = lcOp G a := by
  rw [lcOp_eq_siteProd, lcOp_eq_siteProd]
  refine siteProd_congr fun v => ?_
  simp only [lcFactor, localComp_adj_left]

/-- `U^{τ†}_a(G)|G⟩ = c |τ_a(G)⟩` with `|c| = 1` (the LC rule for `τ_a(G)`, `τ_a ∘ τ_a = id`). -/
theorem lcOp_conjTranspose_graphState (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ vact (lcOp G a)ᴴ (graphState G) = c • graphState (localComp G a) := by
  obtain ⟨c, hc, h⟩ := lcRule_vertex (localComp G a) a
  rw [graphState_congr' (localComp_localComp G a), lcOp_localComp] at h
  refine ⟨c, hc, ?_⟩
  rw [h, map_smul, ← vact_mul_apply, lcOp_conjTranspose_mul, vact_one_apply]

/-- **HDERVB06 Eq. (104)** on the register: `P^a_{y,±} = U^τ_a P^a_{z,∓} U^{τ†}_a`. -/
theorem onSite_pauliProj_y (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) :
    onSite a (pauliProj 2 s) = lcOp G a * onSite a (pauliProj 3 (1 - s)) * (lcOp G a)ᴴ := by
  rw [lcOp_eq_siteProd, conj_onSite _ (lcFactor_unitary G a), lcFactor_self, conj_x_pauliProj_z]

/-- The factors of `U^τ_a` off `a`: `e^{iπ/4σ_z}` on `N_a`. -/
lemma siteProd_lcFactor_off (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    (siteProd fun b : {b // b ≠ a} => lcFactor G a b.1) =
      onSet (nbhdDel G a a) (expPauli (Real.pi / 4) 3) := by
  rw [onSet]
  refine siteProd_congr fun b => ?_
  simp [lcFactor, b.2, nbhdDel]

lemma nbhdDel_localComp (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    nbhdDel (localComp G a) a a = nbhdDel G a a := by
  ext b
  simp [nbhdDel, localComp_adj_left]

lemma onSet_mul_onSet {W : Type*} [Fintype W] [DecidableEq W] (U : Finset W)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) : onSet U A * onSet U B = onSet U (A * B) := by
  rw [onSet, onSet, onSet, siteProd_mul]
  refine siteProd_congr fun b => ?_
  split_ifs <;> simp

lemma onSet_smul {W : Type*} [Fintype W] [DecidableEq W] (U : Finset W) (c : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSet U (c • A) = (∏ b, if b ∈ U then c else 1) • onSet U A := by
  rw [onSet, onSet, ← siteProd_smul_factor']
  refine siteProd_congr fun b => ?_
  split_ifs <;> simp

lemma norm_prod_ite_unit {W : Type*} [Fintype W] [DecidableEq W] (U : Finset W) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖∏ b, if b ∈ U then c else (1 : ℂ)‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun b _ => by split_ifs <;> simp [hc]

/-- The factors on `N_a` turn `U^a_{z,∓}` of `τ_a(G)` into `U^a_{y,±}` of `G`, up to a phase. -/
theorem onSet_uZ (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      onSet (nbhdDel G a a) (expPauli (Real.pi / 4) 3) * uZ (localComp G a) a (1 - s) =
        c • uY G a s := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · refine ⟨∏ b, if b ∈ nbhdDel G a a then Complex.I else 1,
      norm_prod_ite_unit _ (by simp), ?_⟩
    rw [show (1 : Fin 2) - 0 = 1 from rfl, uZ, uY, nbhdDel_localComp, ite_eq_right (by decide),
      ite_eq_left rfl, onSet_mul_onSet, expPauli_z_mul_Z, onSet_smul]
  · refine ⟨1, by simp, ?_⟩
    rw [show (1 : Fin 2) - 1 = 0 from rfl, uZ, uY, ite_eq_left rfl,
      ite_eq_right (by decide), Matrix.mul_one, one_smul]

/-! ## The rule -/

/-- **The `σ_y` rule** (HDERVB06 Eqs. (97), (100), (104)–(105); HEB04 Eqs. (32), (35), (36)), up to a
global phase. -/
theorem yRule_apply (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) :
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      pauliMeas a 2 s (graphState G) =
        c • withVertex a (yKet s) (vact (uY G a s) (graphState (deleteVertex (localComp G a) a))) := by
  obtain ⟨c₁, hc₁, h₁⟩ := lcOp_conjTranspose_graphState G a
  obtain ⟨c₂, hc₂, h₂⟩ := expPauli_x_zKet s
  obtain ⟨c₃, hc₃, h₃⟩ := onSet_uZ G a s
  refine ⟨c₁ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * c₂ * c₃, ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_mul, hc₁, hc₂, hc₃, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  · rw [pauliMeas, onSite_pauliProj_y G a s, vact_mul_apply, vact_mul_apply, h₁, map_smul,
      map_smul, ← pauliMeas, zRule_apply, map_smul, lcOp_eq_siteProd, siteProd_withVertex,
      lcFactor_self, h₂, siteProd_lcFactor_off, ← vact_mul_apply, h₃,
      vact_smul, _root_.smul_apply, withVertex_smul_left, withVertex_smul_right, smul_smul,
      smul_smul, smul_smul]

end

end QCertBench.PAULIYZ
