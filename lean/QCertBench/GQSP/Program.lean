import QCertBench.GQSP.Column
import QCertBench.QSP.Circuit

/-!
# GQSP: Fig. 2 as a program (`Implements`, `Cost`)

`implements`: the program `gqspProgram` has operator (7) for every box value `U`. Each rotation's
gate list multiplies out to `R(θ, φ, λ) ⊗ I` (`eval_rotProg`, from
`R(θ, φ, λ) = diag(e^{iφ}, 1) R_y(2θ) Z diag(e^{iλ}, 1)`), and `X`, controlled-`U`, `X` is `A`
(`eval_signalProg`). `cost`: `d` queries, all to controlled-`U`, counted from the program.
-/

namespace QCertBench.GQSP

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {k : ℕ}

/-! ## The matrices -/

/-- `diag(e^{iα}, 1)`. -/
def dg (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp ((α : ℂ) * Complex.I), 0; 0, 1]

lemma xpx (α : ℝ) : pauliXMat * phaseMat α * pauliXMat = dg α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, phaseMat, dg, Matrix.mul_apply, Fin.sum_univ_two]

lemma ryz (θ : ℝ) :
    ryMat (2 * θ) * phaseMat Real.pi =
      !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); (Real.sin θ : ℂ), -(Real.cos θ : ℂ)] := by
  have h2 : 2 * θ / 2 = θ := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryMat, phaseMat, Matrix.mul_apply, Fin.sum_univ_two, h2, Complex.exp_pi_mul_I]

lemma exp_add_mul_I (a b : ℝ) :
    Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma rotR_eq_prod (θ φ lam : ℝ) :
    rotR θ φ lam = dg φ * !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); (Real.sin θ : ℂ), -(Real.cos θ : ℂ)] *
      dg lam := by
  simp only [rotR, exp_add_mul_I lam φ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The gates of `rotProg`, last first, multiply to `R(θ, φ, λ)`. -/
lemma rot_gates (θ φ lam : ℝ) :
    pauliXMat * phaseMat φ * pauliXMat * ryMat (2 * θ) * phaseMat Real.pi * pauliXMat *
      phaseMat lam * pauliXMat = rotR θ φ lam := by
  rw [rotR_eq_prod, ← xpx φ, ← xpx lam, ← ryz θ]
  simp only [Matrix.mul_assoc]

lemma x_e00_x : pauliXMat * !![(1 : ℂ), 0; 0, 0] * pauliXMat = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma x_e11_x : pauliXMat * !![(0 : ℂ), 0; 0, 1] * pauliXMat = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## The operators of the program's pieces -/

lemma eval_onAnc (U : Op k) (g : Gate 1) {M : Matrix (Fin 2) (Fin 2) ℂ} (hg : g.mat = op1 M) :
    Instr.eval (interp (acc := fun _ => acc) (fun _ : Unit => U)) (onAnc g) = QSP.anc M 1 := by
  show embed (Fin.castAddEmb k) g.mat = _
  rw [hg]
  exact QSP.embed_op1_eq M

lemma eval_ctrlCall (U : Op k) :
    Instr.eval (interp (acc := fun _ => acc) (fun _ : Unit => U)) ctrlCall = controlled U := by
  show embed (Function.Embedding.refl _) (controlled U) = _
  exact embed_refl _

theorem eval_rotProg (U : Op k) (θ φ lam : ℝ) :
    evalAt U (rotProg k θ φ lam) = QSP.anc (rotR θ φ lam) 1 := by
  simp only [evalAt, Program.eval, rotProg, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rw [eval_onAnc U Gate.X rfl, eval_onAnc U (Gate.phase lam) rfl, eval_onAnc U (Gate.phase Real.pi) rfl,
    eval_onAnc U (Gate.Ry (2 * θ)) rfl, eval_onAnc U (Gate.phase φ) rfl]
  simp only [QSP.anc_mul, mul_one]
  rw [rot_gates]

theorem eval_signalProg (U : Op k) : evalAt U (signalProg k) = signalA U := by
  simp only [evalAt, Program.eval, signalProg, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rw [eval_onAnc U Gate.X rfl, eval_ctrlCall, QSP.controlled_eq_anc, mul_add, add_mul,
    QSP.anc_mul, QSP.anc_mul, QSP.anc_mul, QSP.anc_mul, mul_one, one_mul, mul_one, one_mul,
    x_e00_x, x_e11_x, signalA]
  exact add_comm _ _

/-- **Fig. 2 as a program**: its operator is (7), for every `U`. -/
theorem implements : Implements := by
  intro k d U θ φ lam
  simp only [evalAt, Program.eval, gqspProgram]
  rw [Circuit.eval_append, QSP.eval_flatMap, QSP.finRange_reverse_map]
  simp only [Circuit.eval_append]
  have h1 := eval_rotProg U (θ 0) (φ 0) lam
  simp only [evalAt, Program.eval] at h1
  rw [h1, gqspOp]
  congr 2
  congr 1
  funext j
  have h2 := eval_rotProg U (θ (Fin.rev j).succ) (φ (Fin.rev j).succ) 0
  have h3 := eval_signalProg U
  simp only [evalAt, Program.eval] at h2 h3
  rw [h2, h3]

/-! ## The cost -/

/-- **The cost**: `d` queries, all to controlled-`U`. -/
theorem cost : Cost := by
  intro k d θ φ lam
  have hcalls : ∀ c : Call, (gqspProgram k θ φ lam).calls () c =
      ∑ _j : Fin d, (if c = Call.ctrl then 1 else 0) := by
    intro c
    rw [Program.calls, Circuit.count, gqspProgram, List.countP_append,
      QSP.countP_flatMap_finRange]
    have h0 : List.countP (fun i : Instr (QSym Unit (fun _ => k) (fun _ => acc)) (1 + k) =>
        Sum.elim (fun _ => false) (fun b => decide (b.1 = () ∧ b.2.call = c)) i.gate)
        (rotProg k (θ 0) (φ 0) lam) = 0 := rfl
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases c <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Program.queries, Circuit.count, gqspProgram, List.countP_append,
      QSP.countP_flatMap_finRange]
    have h0 : List.countP (fun i : Instr (QSym Unit (fun _ => k) (fun _ => acc)) (1 + k) =>
        i.gate.isRight) (rotProg k (θ 0) (φ 0) lam) = 0 := rfl
    have h1 : ∀ j : Fin d, List.countP
        (fun i : Instr (QSym Unit (fun _ => k) (fun _ => acc)) (1 + k) => i.gate.isRight)
        (signalProg k ++ rotProg k (θ j.succ) (φ j.succ) 0) = 1 := fun _ => rfl
    simp only [h0, h1]
    simp
  · rw [hcalls]
    simp
  · rw [hcalls]
    simp
  · rw [hcalls]
    simp
  · rw [hcalls]
    simp

end

end QCertBench.GQSP
