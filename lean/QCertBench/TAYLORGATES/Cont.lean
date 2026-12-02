import QCertBench.TAYLORGATES.Error

/-!
# TAYLORGATES: continuity in the time (proof of `Continuity`)

The program `S_t` has a fixed shape; `t` enters only through the angles `arccos(s_K(x)/2)` and
`2 arctan √(∑_{i<j≤K} x^{j−i} i!/j!)` with `x = 2^d α t/r`, which are continuous in `t`. So the operators of the
gates, of `B_t`, of `S_t` and `segOpT` are continuous (products, adjoints, placements on wires and `controlled`
are continuous), and so is every iterate of the segment channel `ρ ↦ ∑_x K_x ρ K_x†` (issue SSO-22 (c)).
-/

namespace QCertBench.TAYLORGATES

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.TAYLORSIM

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-! ## Operators -/

lemma continuous_embed {k N : ℕ} (w : Fin k ↪ Fin N) {M : X → Op k} (hM : Continuous M) :
    Continuous fun t => embed w (M t) := by
  refine continuous_matrix fun i j => ?_
  simp only [embed, Matrix.of_apply]
  exact continuous_if_const _ (fun _ => hM.matrix_elem _ _) (fun _ => continuous_const)

lemma continuous_op1 {A : X → Matrix (Fin 2) (Fin 2) ℂ} (hA : Continuous A) :
    Continuous fun t => op1 (A t) := by
  refine continuous_matrix fun i j => ?_
  simp only [op1, Matrix.of_apply]
  exact hA.matrix_elem _ _

lemma continuous_controlled {k : ℕ} {U : X → Op k} (hU : Continuous U) :
    Continuous fun t => controlled (U t) := by
  unfold controlled
  refine Continuous.matrix_reindex ?_ _ _
  refine continuous_matrix fun i j => ?_
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  simp only [Matrix.add_apply, Matrix.kronecker_apply]
  exact continuous_const.add (continuous_const.mul (hU.matrix_elem _ _))

lemma continuous_ryMat : Continuous fun θ : ℝ => ryMat θ := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [ryMat] <;> fun_prop

/-! ## Circuits -/

lemma continuous_eval_ofFn {N : ℕ} :
    ∀ {k : ℕ} (f : X → Fin k → Instr Gate N), (∀ i, Continuous fun t => (f t i).eval MCGATE.gateI) →
      Continuous fun t => Circuit.eval MCGATE.gateI (List.ofFn (f t))
  | 0, f, _ => by
    simp only [List.ofFn_zero, Circuit.eval_nil]
    exact continuous_const
  | k + 1, f, hf => by
    simp only [List.ofFn_succ, Circuit.eval_cons]
    exact (continuous_eval_ofFn (fun t i => f t i.succ) (fun i => hf i.succ)).matrix_mul (hf 0)

lemma continuous_sTrunc (K : ℕ) : Continuous fun x => sTrunc x K := by
  unfold sTrunc coef
  exact continuous_finsetSum _ fun k _ => (continuous_pow k).div_const _

lemma continuous_unaryRatio (K i : ℕ) : Continuous fun x => unaryRatio x K i := by
  unfold unaryRatio
  exact continuous_finsetSum _ fun j _ => ((continuous_pow _).mul continuous_const).div_const _

lemma continuous_unaryAngle (K i : ℕ) : Continuous fun x => unaryAngle x K i := by
  unfold unaryAngle
  exact continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (continuous_unaryRatio K i)))

lemma continuous_unaryCirc {x : X → ℝ} (hx : Continuous x) (K : ℕ) :
    Continuous fun t => MBU.gateOp (unaryCirc (x t) K) := by
  refine continuous_eval_ofFn (fun t i => unaryInstr (x t) K i) fun i => ?_
  have hθ : Continuous fun t => ryMat (unaryAngle (x t) K i) :=
    continuous_ryMat.comp ((continuous_unaryAngle K i).comp hx)
  by_cases hi : (i : ℕ) = 0
  · have e : ∀ t, (unaryInstr (x t) K i).eval MCGATE.gateI =
        embed (AA.wire i) (op1 (ryMat (unaryAngle (x t) K i))) := fun t => by
      rw [unaryInstr, dite_eq_left hi]
      rfl
    simp only [e]
    exact continuous_embed _ (continuous_op1 hθ)
  · have e : ∀ t, (unaryInstr (x t) K i).eval MCGATE.gateI =
        embed (chainW K i hi) (controlled (op1 (ryMat (unaryAngle (x t) K i)))) := fun t => by
      rw [unaryInstr, dite_eq_right hi]
      rfl
    simp only [e]
    exact continuous_embed _ (continuous_controlled (continuous_op1 hθ))

lemma gateOp_rot (c : ℝ) :
    MBU.gateOp ([⟨Gate.Ry (compAngle c), AA.wire (0 : Fin 1)⟩] : Circuit Gate 1) =
      embed (AA.wire (0 : Fin 1)) (op1 (ryMat (compAngle c))) := by
  rw [MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
  rfl

/-- `B_t` is continuous in `t`. -/
lemma continuous_prep {x : X → ℝ} (hx : Continuous x) (K d : ℕ) :
    Continuous fun t => MBU.gateOp (prepCirc (x t) (comp (x t) K) K d) := by
  have hc : Continuous fun t => ryMat (compAngle (comp (x t) K)) :=
    continuous_ryMat.comp (Real.continuous_arccos.comp (((continuous_sTrunc K).comp hx).div_const 2))
  simp only [prepCirc, gateOp_append, gateOp_mapWires, gateOp_rot]
  exact continuous_const.matrix_mul ((continuous_embed _ (continuous_unaryCirc hx K)).matrix_mul
    (continuous_embed _ (continuous_embed _ (continuous_op1 hc))))

/-! ## The segment -/

variable {K d n : ℕ}

lemma continuous_wCirc {C : X → Circuit Gate (anc K d)} (hC : Continuous fun t => MBU.gateOp (C t))
    (O : Op (d + n)) : Continuous fun t => Program.eval (boxes O) (wCirc (n := n) (C t)) := by
  simp only [eval_wCirc, LCUEXACT.lcuOp]
  exact ((continuous_embed _ hC.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
    (continuous_embed _ hC)

lemma eval_lift (O : Op (d + n)) (P : Prog d n (anc K d + n)) :
    Program.eval (boxes O) (lift P) = embed (Fin.castAddEmb (work K d)) (Program.eval (boxes O) P) :=
  AE.eval_mapWires _ _ _

lemma continuous_eval_segOf {C : X → Circuit Gate (anc K d)}
    (hC : Continuous fun t => MBU.gateOp (C t)) (O : Op (d + n)) :
    Continuous fun t => Program.eval (boxes O) (segOf (n := n) (C t)) := by
  have hW := continuous_wCirc (n := n) hC O
  simp only [segOf, AA.Program.eval_append, eval_lift, eval_dagger]
  exact continuous_const.matrix_mul ((continuous_embed _ hW).matrix_mul (continuous_const.matrix_mul
    ((continuous_embed _ hW.matrix_conjTranspose).matrix_mul
      (continuous_const.matrix_mul (continuous_embed _ hW)))))

lemma continuous_segOp {C : X → Circuit Gate (anc K d)} (hC : Continuous fun t => MBU.gateOp (C t))
    (O : Op (d + n)) : Continuous fun t => segOp (MBU.gateOp (C t)) O := by
  have hW : Continuous fun t => LCUEXACT.lcuOp (MBU.gateOp (C t)) (Program.eval (boxes O) (selProg K d n)) := by
    simp only [← eval_wCirc]
    exact continuous_wCirc hC O
  unfold segOp ROAA.ampA
  exact ((((hW.matrix_mul continuous_const).matrix_mul hW.matrix_conjTranspose).matrix_mul
    continuous_const).matrix_mul hW).neg

/-! ## The segment channel -/

lemma continuous_segChannel {m : ℕ} {A : X → Op (m + n)} {ρ : X → Op n} (hA : Continuous A)
    (hρ : Continuous ρ) : Continuous fun t => segChannel (A t) (ρ t) := by
  simp only [segChannel_eq_sum, kraus]
  refine continuous_finsetSum _ fun x _ => ?_
  have hk : Continuous fun t => (DENSITY.inA (n := n) x)ᴴ * (A t * DENSITY.inA (n := n) (0 : Qubits m)) :=
    continuous_const.matrix_mul (hA.matrix_mul continuous_const)
  exact (hk.matrix_mul hρ).matrix_mul hk.matrix_conjTranspose

lemma continuous_iterate {m : ℕ} {A : X → Op (m + n)} (hA : Continuous A) (σ : Op n) :
    ∀ k : ℕ, Continuous fun t => (segChannel (A t))^[k] σ
  | 0 => continuous_const
  | k + 1 => by
    simp only [Function.iterate_succ_apply']
    exact continuous_segChannel hA (continuous_iterate hA σ k)

/-- **(4) `Continuity`.** -/
theorem continuity : Continuity := by
  intro d n K r α O
  have hx : Continuous fun t => xSeg d α t r := by
    unfold xSeg
    fun_prop
  have hC := continuous_prep hx K d
  have hS := continuous_segOp (n := n) hC O
  exact ⟨continuous_eval_segOf hC O, hS, fun k σ => continuous_iterate hS σ k⟩

end

end QCertBench.TAYLORGATES
