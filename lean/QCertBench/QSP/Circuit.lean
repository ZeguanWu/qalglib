import QCertBench.QSP.Core
import QCertBench.SVD.Basic
import QCertBench.CIRCUIT.Circuits

/-!
# QSP: the program, Eqs. (3)–(5)

* `anc` algebra and `diagSum`, the operators `∑_λ M_λ ⊗ |u_λ⟩⟨u_λ|`, which multiply label by label;
* `controlled_of_sum`: controlled-`Ŵ` on the eigenbasis (block `kickback`);
* `transduction`: Eq. (4), one step with its phase `e^{±iθ_λ/2}`;
* `evalAt_program`: the alternating program is `V̂` of Eqs. (3), (5), for even `N`;
* `cost`: its counts.
-/

namespace QCertBench.QSP

open Matrix QCertBench.CIRCUIT QCertBench.Query
open scoped Kronecker InnerProductSpace

noncomputable section

variable {k : ℕ}

/-! ## `A ⊗ B` -/

lemma anc_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Op k) (x y : Qubits (1 + k)) :
    anc A B x y = op1 A (fun i => x (Fin.castAdd k i)) (fun i => y (Fin.castAdd k i)) *
      B (fun j => x (Fin.natAdd 1 j)) (fun j => y (Fin.natAdd 1 j)) := by
  simp only [anc, reindex_apply, submatrix_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply]

lemma anc_mul (A A' : Matrix (Fin 2) (Fin 2) ℂ) (B B' : Op k) :
    anc A B * anc A' B' = anc (A * A') (B * B') := by
  rw [anc, anc, reindex_mul_reindex, ← mul_kronecker_mul, ← op1_mul, anc]

lemma anc_one : anc (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Op k) = 1 := by
  rw [anc, op1_one, one_kronecker_one, reindex_apply, submatrix_one_equiv]

lemma anc_smul_left (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Op k) :
    anc (c • A) B = c • anc A B := by
  ext x y
  simp only [anc_apply, Matrix.smul_apply, op1, of_apply, smul_eq_mul]
  ring

lemma anc_smul_right (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Op k) :
    anc A (c • B) = c • anc A B := by
  ext x y
  simp only [anc_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma anc_add_left (A A' : Matrix (Fin 2) (Fin 2) ℂ) (B : Op k) :
    anc (A + A') B = anc A B + anc A' B := by
  ext x y
  simp only [anc_apply, Matrix.add_apply, op1, of_apply]
  ring

lemma anc_add_right (A : Matrix (Fin 2) (Fin 2) ℂ) (B B' : Op k) :
    anc A (B + B') = anc A B + anc A B' := by
  ext x y
  simp only [anc_apply, Matrix.add_apply]
  ring

lemma anc_zero_right (A : Matrix (Fin 2) (Fin 2) ℂ) : anc A (0 : Op k) = 0 := by
  ext x y
  simp only [anc_apply, Matrix.zero_apply, mul_zero]

lemma anc_sum_right {ι : Type*} (s : Finset ι) (A : Matrix (Fin 2) (Fin 2) ℂ) (f : ι → Op k) :
    anc A (∑ l ∈ s, f l) = ∑ l ∈ s, anc A (f l) := by
  ext x y
  simp only [anc_apply, Matrix.sum_apply, Finset.mul_sum]

lemma embed_op1_eq (A : Matrix (Fin 2) (Fin 2) ℂ) : embed (ancWire k) (op1 A) = anc A 1 := by
  rw [ancWire, embed_castAddEmb, anc]

/-! ## Operators diagonal in the eigenbasis -/

variable (u : OrthonormalBasis (Qubits k) ℂ (State k))

/-- `∑_λ M_λ ⊗ |u_λ⟩⟨u_λ|`. -/
def diagSum (M : Qubits k → Matrix (Fin 2) (Fin 2) ℂ) : Op (1 + k) :=
  ∑ l, anc (M l) (SVD.outer (u l) (u l))

lemma outer_mul_self (l m : Qubits k) :
    SVD.outer (u l) (u l) * SVD.outer (u m) (u m) =
      if l = m then SVD.outer (u l) (u l) else 0 := by
  rw [SVD.outer_mul_outer, OrthonormalBasis.inner_eq_ite]
  split_ifs with h
  · subst h
    rw [one_smul]
  · rw [zero_smul]

lemma diagSum_mul (M M' : Qubits k → Matrix (Fin 2) (Fin 2) ℂ) :
    diagSum u M * diagSum u M' = diagSum u fun l => M l * M' l := by
  simp only [diagSum, Finset.sum_mul, Finset.mul_sum, anc_mul, outer_mul_self]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [ite_eq_left rfl]
  · intro m _ hm
    rw [ite_eq_right hm, anc_zero_right]
  · intro h
    exact absurd (Finset.mem_univ l) h

lemma diagSum_one : diagSum u (fun _ => 1) = 1 := by
  rw [diagSum, ← anc_sum_right, SVD.sum_outer_self, anc_one]

lemma prod_diagSum {N : ℕ} (M : Fin N → Qubits k → Matrix (Fin 2) (Fin 2) ℂ) :
    (List.ofFn fun j => diagSum u (M j)).prod =
      diagSum u fun l => (List.ofFn fun j => M j l).prod := by
  induction N with
  | zero => simpa using (diagSum_one u).symm
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, diagSum_mul]

lemma anc_one_mul_diagSum (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Qubits k → Matrix (Fin 2) (Fin 2) ℂ) :
    anc A 1 * diagSum u M = diagSum u fun l => A * M l := by
  simp only [diagSum, Finset.mul_sum, anc_mul, Matrix.one_mul]

lemma diagSum_mul_anc_one (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Qubits k → Matrix (Fin 2) (Fin 2) ℂ) :
    diagSum u M * anc A 1 = diagSum u fun l => M l * A := by
  simp only [diagSum, Finset.sum_mul, anc_mul, Matrix.mul_one]

/-! ## Controlled-`Ŵ` on the eigenbasis (block `kickback`) -/

/-- `diag(1, e)`: the action of controlled-`Ŵ` on the ancilla for an eigenvalue `e` of `Ŵ`. -/
def ctrlMat (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, e]

lemma proj_zero_eq : (proj ![0] : Op 1) = op1 !![1, 0; 0, 0] := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y, op1_apply]
  generalize x 0 = a
  generalize y 0 = b
  fin_cases a <;> fin_cases b <;> simp [proj]

lemma proj_one_eq : (proj ![1] : Op 1) = op1 !![0, 0; 0, 1] := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y, op1_apply]
  generalize x 0 = a
  generalize y 0 = b
  fin_cases a <;> fin_cases b <;> simp [proj]

lemma controlled_eq_anc (W : Op k) :
    controlled W = anc !![1, 0; 0, 0] 1 + anc !![0, 0; 0, 1] W := by
  ext x y
  simp only [controlled_eq, proj_zero_eq, proj_one_eq, Matrix.add_apply, anc_apply, reindex_apply,
    submatrix_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply]

/-- Controlled-`Ŵ` for `Ŵ = ∑_λ e_λ|u_λ⟩⟨u_λ|` is `∑_λ diag(1, e_λ) ⊗ |u_λ⟩⟨u_λ|`. -/
lemma controlled_of_sum {W : Op k} {e : Qubits k → ℂ}
    (hW : W = ∑ l, e l • SVD.outer (u l) (u l)) :
    controlled W = diagSum u fun l => ctrlMat (e l) := by
  have h1 : ∀ l, ctrlMat (e l) = !![1, 0; 0, 0] + e l • !![0, 0; 0, 1] := fun l => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ctrlMat]
  rw [controlled_eq_anc, ← SVD.sum_outer_self u, hW, anc_sum_right, anc_sum_right, diagSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h1, anc_add_left, anc_smul_left, anc_smul_right]

/-- `Ŵ†` of a decomposition. -/
lemma conjTranspose_of_decomp {W : Op k} {θ : Qubits k → ℝ} (h : IsEigenDecomp W u θ) :
    Wᴴ = ∑ l, Complex.exp (-((θ l : ℂ) * Complex.I)) • SVD.outer (u l) (u l) := by
  rw [h, conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [conjTranspose_smul, SVD.conjTranspose_outer]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

/-! ## Eq. (4) -/

lemma evalAt_stepWith (W : Op k) (s : BoxSym k ⟨true, true⟩ (1 + k)) (φ : ℝ) :
    evalAt W (stepWith s φ) =
      anc (phaseMat φ) 1 * anc hadamardMat 1 * s.mat W * anc hadamardMat 1 *
        anc (phaseMat (-φ)) 1 := by
  have hH : embed (ancWire k) (Gate.H.mat : Op 1) = anc hadamardMat 1 := embed_op1_eq _
  have hP : ∀ a : ℝ, embed (ancWire k) ((Gate.phase a).mat : Op 1) = anc (phaseMat a) 1 :=
    fun a => embed_op1_eq _
  simp only [evalAt, Program.eval, stepWith, Circuit.eval, Instr.eval, onAncilla, boxCall, interp,
    embed_refl, hH, hP, Matrix.one_mul]

lemma half_cos (θ : ℝ) (e : ℂ) (he : e = Complex.exp ((θ : ℂ) * Complex.I)) :
    (1 / 2 : ℂ) * (1 + e) = Complex.exp ((θ / 2 : ℝ) * Complex.I) * (Real.cos (θ / 2) : ℂ) ∧
      (1 / 2 : ℂ) * (1 - e) =
        Complex.exp ((θ / 2 : ℝ) * Complex.I) * (-Complex.I * (Real.sin (θ / 2) : ℂ)) := by
  subst he
  have h := KICKBACK.half_angle θ
  refine ⟨h.1, ?_⟩
  rw [h.2]
  ring

lemma H_ctrl_H (e : ℂ) :
    hadamardMat * ctrlMat e * hadamardMat =
      !![(1 / 2 : ℂ) * (1 + e), (1 / 2 : ℂ) * (1 - e); (1 / 2 : ℂ) * (1 - e), (1 / 2 : ℂ) * (1 + e)] := by
  have hs := inv_sqrt_two_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, ctrlMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 + e) * hs
  · linear_combination (1 - e) * hs
  · linear_combination (1 - e) * hs
  · linear_combination (1 + e) * hs

lemma phase_conj (φ ψ : ℝ) (a b : ℂ) :
    phaseMat φ * !![a, b; b, a] * phaseMat ψ =
      !![a, b * Complex.exp ((ψ : ℂ) * Complex.I);
        Complex.exp ((φ : ℂ) * Complex.I) * b,
        Complex.exp ((φ : ℂ) * Complex.I) * a * Complex.exp ((ψ : ℂ) * Complex.I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The ancilla matrix of the forward step: `R_φ H diag(1, e^{iθ}) H R_{-φ} = e^{iθ/2} R̂_φ(θ)`. -/
lemma step_fwd_mat (φ θ : ℝ) :
    phaseMat φ * hadamardMat * ctrlMat (Complex.exp ((θ : ℂ) * Complex.I)) * hadamardMat *
        phaseMat (-φ) = Complex.exp ((θ / 2 : ℝ) * Complex.I) • rot φ θ := by
  obtain ⟨h1, h2⟩ := half_cos θ _ rfl
  have hn : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = Complex.exp (-((φ : ℂ) * Complex.I)) := by
    congr 1; push_cast; ring
  have hc : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-((φ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [Matrix.mul_assoc (phaseMat φ), Matrix.mul_assoc (phaseMat φ), H_ctrl_H, h1, h2, phase_conj, hn]
  generalize Complex.exp ((θ / 2 : ℝ) * Complex.I) = E
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot, Matrix.smul_apply, smul_eq_mul, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.mk_zero, Fin.mk_one]
  · ring
  · ring
  · generalize Complex.exp ((φ : ℂ) * Complex.I) = p at hc ⊢
    generalize Complex.exp (-((φ : ℂ) * Complex.I)) = p' at hc ⊢
    linear_combination (E * (Real.cos (θ / 2) : ℂ)) * hc

/-- The ancilla matrix of the inverse step:
`R_{φ+π} H diag(1, e^{-iθ}) H R_{-φ-π} = e^{-iθ/2} R̂_φ(θ)`. -/
lemma step_inv_mat (φ θ : ℝ) :
    phaseMat (φ + Real.pi) * hadamardMat * ctrlMat (Complex.exp (-((θ : ℂ) * Complex.I))) *
        hadamardMat * phaseMat (-(φ + Real.pi)) =
      Complex.exp (-((θ / 2 : ℝ) * Complex.I)) • rot φ θ := by
  have hneg : Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  obtain ⟨h1, h2⟩ := half_cos (-θ) _ hneg
  have hexp : Complex.exp (((-θ / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((θ / 2 : ℝ) * Complex.I)) := by
    congr 1; push_cast; ring
  have hcos : Real.cos (-θ / 2) = Real.cos (θ / 2) := by
    rw [neg_div, Real.cos_neg]
  have hsin : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by
    rw [neg_div, Real.sin_neg]
  rw [hexp, hcos] at h1
  rw [hexp, hsin, Complex.ofReal_neg] at h2
  have e1 : Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((φ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have e2 : Complex.exp (((-(φ + Real.pi) : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (-((φ : ℂ) * Complex.I)) := by
    have : ((-(φ + Real.pi) : ℝ) : ℂ) * Complex.I =
        -((φ : ℂ) * Complex.I) + -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_neg ((Real.pi : ℂ) * Complex.I), Complex.exp_pi_mul_I]
    simp
  have hc : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-((φ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [Matrix.mul_assoc (phaseMat _), Matrix.mul_assoc (phaseMat _), H_ctrl_H, h1, h2, phase_conj,
    e1, e2]
  generalize Complex.exp (-((θ / 2 : ℝ) * Complex.I)) = E
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot, Matrix.smul_apply, smul_eq_mul, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.mk_zero, Fin.mk_one]
  · ring
  · ring
  · generalize Complex.exp ((φ : ℂ) * Complex.I) = p at hc ⊢
    generalize Complex.exp (-((φ : ℂ) * Complex.I)) = p' at hc ⊢
    linear_combination (E * (Real.cos (θ / 2) : ℂ)) * hc

variable {u}

lemma evalAt_stepFwd {W : Op k} {θ : Qubits k → ℝ} (h : IsEigenDecomp W u θ) (φ : ℝ) :
    evalAt W (stepFwd k φ) =
      diagSum u fun l => Complex.exp ((θ l / 2 : ℝ) * Complex.I) • rot φ (θ l) := by
  have hc : (BoxSym.ctrl rfl : BoxSym k ⟨true, true⟩ (1 + k)).mat W =
      diagSum u fun l => ctrlMat (Complex.exp ((θ l : ℂ) * Complex.I)) :=
    controlled_of_sum u h
  rw [stepFwd, evalAt_stepWith, hc, Matrix.mul_assoc (anc _ _) (anc _ _), anc_one_mul_diagSum,
    anc_one_mul_diagSum, diagSum_mul_anc_one, diagSum_mul_anc_one]
  simp only [← step_fwd_mat, Matrix.mul_assoc]

lemma evalAt_stepInv {W : Op k} {θ : Qubits k → ℝ} (h : IsEigenDecomp W u θ) (φ : ℝ) :
    evalAt W (stepInv k φ) =
      diagSum u fun l => Complex.exp (-((θ l / 2 : ℝ) * Complex.I)) • rot φ (θ l) := by
  have hc : (BoxSym.ctrlInv rfl rfl : BoxSym k ⟨true, true⟩ (1 + k)).mat W =
      diagSum u fun l => ctrlMat (Complex.exp (-((θ l : ℂ) * Complex.I))) :=
    controlled_of_sum u (conjTranspose_of_decomp u h)
  rw [stepInv, evalAt_stepWith, hc, Matrix.mul_assoc (anc _ _) (anc _ _), anc_one_mul_diagSum,
    anc_one_mul_diagSum, diagSum_mul_anc_one, diagSum_mul_anc_one]
  simp only [← step_inv_mat, Matrix.mul_assoc]

/-- **Eq. (4)**, the claim `Transduction`. -/
theorem transduction : Transduction := by
  intro k W u θ φ h
  refine ⟨?_, ?_⟩
  · rw [evalAt_stepFwd h, diagSum]
    exact Finset.sum_congr rfl fun l _ => anc_smul_left _ _ _
  · rw [evalAt_stepInv h, diagSum]
    exact Finset.sum_congr rfl fun l _ => anc_smul_left _ _ _

/-! ## Eq. (5): the alternating program -/

lemma eval_flatMap {G : ℕ → Type} {n : ℕ} (I : ∀ j, G j → Op j) {α : Type*} (L : List α)
    (f : α → Circuit G n) :
    Circuit.eval I (L.flatMap f) = (L.reverse.map fun j => Circuit.eval I (f j)).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, Circuit.eval_append, ih, List.reverse_cons, List.map_append,
      List.prod_append]
    simp

lemma finRange_reverse_map {α : Type*} (N : ℕ) (g : Fin N → α) :
    (List.finRange N).reverse.map g = List.ofFn fun j => g (Fin.rev j) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange, List.getElem_ofFn]
  congr 1
  ext
  simp [Fin.rev]
  simp at h2
  omega

lemma prod_smul_ofFn {N : ℕ} (c : Fin N → ℂ) (R : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (List.ofFn fun j => c j • R j).prod = (∏ j, c j) • (List.ofFn R).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    rw [ih, smul_mul_smul_comm]

/-- The alternating phases cancel, for even `N`. -/
lemma prod_alt {N : ℕ} (hN : Even N) {e e' : ℂ} (h : e * e' = 1) :
    ∏ j : Fin N, (if Even ((Fin.rev j : Fin N) : ℕ) then e else e') = 1 := by
  have hr : ∏ j : Fin N, (if Even ((Fin.rev j : Fin N) : ℕ) then e else e') =
      ∏ j : Fin N, (if Even (j : ℕ) then e else e') :=
    Equiv.prod_comp Fin.revPerm (fun j : Fin N => if Even (j : ℕ) then e else e')
  rw [hr]
  clear hr
  obtain ⟨m, rfl⟩ := hN
  rw [Fin.prod_univ_eq_prod_range (fun i => if Even i then e else e')]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + (m + 1) = m + m + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, ite_eq_left (Even.add_self m), ite_eq_right (by
        simp [Nat.even_add_one])]
    linear_combination h

lemma hatV_eq {N : ℕ} (θ : Qubits k → ℝ) (φ : Fin N → ℝ) :
    hatV u θ φ = diagSum u fun l => qspSeq φ (θ l) := by
  have : (fun j : Fin N => signalOp u θ (φ (Fin.rev j))) =
      fun j => diagSum u fun l => rot (φ (Fin.rev j)) (θ l) := rfl
  rw [hatV, this, prod_diagSum]
  rfl

/-- **Eqs. (3), (5)**: for even `N`, the alternating program is `V̂`. -/
theorem evalAt_program {N : ℕ} (hN : Even N) {W : Op k} {θ : Qubits k → ℝ}
    (h : IsEigenDecomp W u θ) (φ : Fin N → ℝ) :
    evalAt W (qspProgram k φ) = hatV u θ φ := by
  have hstep : ∀ j : Fin N, evalAt W
      (if Even (j : ℕ) then stepFwd k (φ j) else stepInv k (φ j)) =
      diagSum u fun l => (if Even (j : ℕ) then Complex.exp ((θ l / 2 : ℝ) * Complex.I)
          else Complex.exp (-((θ l / 2 : ℝ) * Complex.I))) • rot (φ j) (θ l) := by
    intro j
    split_ifs
    · exact evalAt_stepFwd h _
    · exact evalAt_stepInv h _
  have h1 : evalAt W (qspProgram k φ) = (List.ofFn fun j : Fin N =>
      diagSum u fun l => (if Even ((Fin.rev j : Fin N) : ℕ)
        then Complex.exp ((θ l / 2 : ℝ) * Complex.I)
        else Complex.exp (-((θ l / 2 : ℝ) * Complex.I))) • rot (φ (Fin.rev j)) (θ l)).prod := by
    rw [evalAt, Program.eval, qspProgram, eval_flatMap, finRange_reverse_map]
    congr 2
    funext j
    exact hstep _
  rw [h1, prod_diagSum, hatV_eq]
  congr 1
  funext l
  rw [prod_smul_ofFn, prod_alt hN, one_smul]
  · rfl
  · rw [← Complex.exp_add]
    simp

/-! ## The cost -/

lemma countP_flatMap_finRange {β : Type*} (N : ℕ) (f : Fin N → List β) (p : β → Bool) :
    List.countP p ((List.finRange N).flatMap f) = ∑ j, List.countP p (f j) := by
  rw [Fin.sum_univ_def, List.countP_flatMap]
  rfl

lemma sum_even_range (m : ℕ) :
    ∑ i ∈ Finset.range (m + m), (if Even i then 1 else 0) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + (m + 1) = m + m + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, ite_eq_left (Even.add_self m), ite_eq_right (by
        simp [Nat.even_add_one])]

lemma sum_odd_range (m : ℕ) :
    ∑ i ∈ Finset.range (m + m), (if Even i then 0 else 1) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + (m + 1) = m + m + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, ite_eq_left (Even.add_self m), ite_eq_right (by
        simp [Nat.even_add_one])]

/-- **The counts**, the claim `Cost`. -/
theorem cost : Cost := by
  intro k N φ hN
  obtain ⟨m, rfl⟩ := hN
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have hfw : ∀ φ : ℝ, Circuit.count (fun _ s => s.isRight) (stepFwd k φ) = 1 := fun _ => rfl
  have hin : ∀ φ : ℝ, Circuit.count (fun _ s => s.isRight) (stepInv k φ) = 1 := fun _ => rfl
  have hc : ∀ (c : Call) (φ : ℝ), (stepFwd k φ).calls () c = if c = Call.ctrl then 1 else 0 := by
    intro c φ
    cases c <;> rfl
  have hi : ∀ (c : Call) (φ : ℝ), (stepInv k φ).calls () c =
      if c = Call.ctrlInv then 1 else 0 := by
    intro c φ
    cases c <;> rfl
  have hcalls : ∀ c : Call, (qspProgram k φ).calls () c =
      ∑ j : Fin (m + m), if Even (j : ℕ) then (stepFwd k (φ j)).calls () c
        else (stepInv k (φ j)).calls () c := by
    intro c
    rw [Program.calls, Circuit.count, qspProgram, countP_flatMap_finRange]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Program.queries, Circuit.count, qspProgram, countP_flatMap_finRange]
    have : ∀ j : Fin (m + m), List.countP (fun i : Instr _ _ => i.gate.isRight)
        (if Even (j : ℕ) then stepFwd k (φ j) else stepInv k (φ j)) = 1 := by
      intro j
      split_ifs
      · exact hfw _
      · exact hin _
    simp [this]
  · rw [hcalls]
    simp only [hc, hi]
    simp only [reduceCtorEq, ite_true, ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun i => if Even i then 1 else 0), sum_even_range]
  · rw [hcalls]
    simp only [hc, hi]
    simp only [reduceCtorEq, ite_true, ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun i => if Even i then 0 else 1), sum_odd_range]
  · rw [hcalls]
    simp only [hc, hi]
    simp
  · rw [hcalls]
    simp only [hc, hi]
    simp
  · rw [Circuit.size, qspProgram, List.length_flatMap, ← Fin.sum_univ_def]
    have : ∀ j : Fin (m + m), List.length
        (if Even (j : ℕ) then stepFwd k (φ j) else stepInv k (φ j)) = 5 := by
      intro j
      split_ifs <;> rfl
    simp only [this]
    simp
    ring

end

end QCertBench.QSP
