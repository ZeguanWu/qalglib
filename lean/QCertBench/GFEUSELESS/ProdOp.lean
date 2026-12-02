import QCertBench.GFEUSELESS.Overlap
import QCertBench.CIRCUIT.Gates

/-!
# GFEUSELESS: product operators and the vector of a branch

On a branch that has measured the qubits `M`, the (unnormalized) vector is `(⊗_q A_q) Ψ` with a
rank-one projection `|v_q⟩⟨v_q|` onto a one-qubit state for `q ∈ M` and `A_q = I` otherwise
(`Branch`). This file proves:
* the algebra of product operators `prodOp A = ⊗_q A_q` (`prodOp_mul`, `prodOp_conjTranspose`,
  `prodOp_one`, linearity in one factor), and that `measOp` is one (`embed_wire1_op1`);
* measuring an unmeasured qubit moves a branch to a branch (`measOp_act_prodOp`,
  `branch_insert`);
* **the branch bound** `‖(⊗_q A_q) Ψ‖² ≤ 2^{n-|M|} · sup_{α ∈ 𝒫} |⟨α|Ψ⟩|²`
  (`norm_sq_branch_le`): split each unmeasured qubit as `|0⟩⟨0| + |1⟩⟨1|` (two orthogonal
  pieces) until every qubit carries a rank-one projection; then the vector is `⟨α|Ψ⟩ |α⟩` for a
  product state `α`, the printed bound `|⟨α|Ψ⟩|² ≤ 2^{-E_g}` of GFE09 p. 2.
-/

namespace QCertBench.GFEUSELESS

open Matrix QCertBench.CIRCUIT QCertBench.QFT
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {n : ℕ}

/-! ## Product operators -/

/-- The product operator `A_0 ⊗ ⋯ ⊗ A_{n-1}`: entry `(x, y)` is `∏_q (A_q)_{x_q y_q}`. -/
def prodOp (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Op n :=
  Matrix.of fun x y => ∏ q, A q (x q) (y q)

lemma prodOp_apply (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (x y : Qubits n) :
    prodOp A x y = ∏ q, A q (x q) (y q) :=
  rfl

lemma prodOp_mul (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp A * prodOp B = prodOp fun q => A q * B q := by
  ext x z
  simp only [Matrix.mul_apply, prodOp_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib.symm

lemma prodOp_conjTranspose (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp A)ᴴ = prodOp fun q => (A q)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, prodOp_apply, star_prod]

lemma prodOp_one : prodOp (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [prodOp_apply, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [funext_iff]

lemma prodOp_eq_zero {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ} {q : Fin n} (h : A q = 0) :
    prodOp A = 0 := by
  ext x y
  rw [prodOp_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [h, Matrix.zero_apply])

lemma prodOp_update_apply (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (q : Fin n)
    (Z : Matrix (Fin 2) (Fin 2) ℂ) (x y : Qubits n) :
    prodOp (Function.update A q Z) x y =
      Z (x q) (y q) * ∏ r ∈ Finset.univ.erase q, A r (x r) (y r) := by
  rw [prodOp_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

lemma prodOp_update_add (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (q : Fin n)
    (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp (Function.update A q (X + Z)) =
      prodOp (Function.update A q X) + prodOp (Function.update A q Z) := by
  ext x y
  rw [Matrix.add_apply, prodOp_update_apply, prodOp_update_apply, prodOp_update_apply,
    Matrix.add_apply, add_mul]

/-- A one-qubit operator on wire `q` is the product operator with that factor on `q`. -/
lemma embed_wire1_op1 (q : Fin n) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    embed (wire1 q) (op1 X) =
      prodOp (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q X) := by
  ext x y
  rw [embed_apply, prodOp_update_apply]
  simp only [Matrix.one_apply, Finset.prod_boole]
  have hA : Agree (wire1 q) x y ↔ ∀ r ∈ Finset.univ.erase q, x r = y r := by
    simp only [Agree, wire1, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h r hr => h r fun _ e => hr e.symm, fun h j hj => h j fun e => hj 0 e.symm⟩
  by_cases h : Agree (wire1 q) x y
  · rw [ite_eq_left h, ite_eq_left (hA.1 h), mul_one]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt hA.2 h), mul_zero]

lemma act_act (U V : Op n) (φ : State n) : act U (act V φ) = act (U * V) φ := by
  rw [act_mul]
  rfl

/-! ## Branches -/

/-- `|v⟩⟨v|` for a vector `v` of `ℂ²`. -/
def vecProj (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- The factors of a branch that has measured the qubits `M`: a rank-one projection onto a
one-qubit state on each qubit of `M`, the identity on the others. -/
def Branch (M : Finset (Fin n)) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ q, q ∉ M → A q = 1) ∧ ∀ q ∈ M, ∃ v, IsQubitState v ∧ A q = vecProj v

lemma branch_empty : Branch (∅ : Finset (Fin n)) fun _ => 1 :=
  ⟨fun _ _ => rfl, fun q h => absurd h (Finset.notMem_empty q)⟩

lemma branch_insert' {M : Finset (Fin n)} {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hA : Branch M A)
    {q : Fin n} (hq : q ∉ M) {w : Fin 2 → ℂ} (hw : IsQubitState w) :
    Branch (insert q M) (Function.update A q (vecProj w)) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hrq : r ≠ q := fun h => hr (h ▸ Finset.mem_insert_self q M)
    rw [Function.update_of_ne hrq]
    exact hA.1 r fun h => hr (Finset.mem_insert_of_mem h)
  · by_cases hrq : r = q
    · subst hrq
      exact ⟨w, hw, by rw [Function.update_self]⟩
    · rw [Function.update_of_ne hrq]
      exact hA.2 r ((Finset.mem_insert.1 hr).resolve_left hrq)

/-- A column of a `2 × 2` unitary is a one-qubit state. -/
lemma isQubitState_col (u : unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    IsQubitState fun i => (u : Matrix (Fin 2) (Fin 2) ℂ) i b := by
  have hu : star (u : Matrix (Fin 2) (Fin 2) ℂ) * u = 1 := Matrix.mem_unitaryGroup_iff'.1 u.2
  have h := congrFun (congrFun hu b) b
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.star_apply, Complex.star_def, Complex.conj_mul'] at h
  rw [IsQubitState]
  exact_mod_cast h

lemma colProj_eq_vecProj (u : unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    colProj u b = vecProj fun i => (u : Matrix (Fin 2) (Fin 2) ℂ) i b :=
  rfl

lemma branch_insert {M : Finset (Fin n)} {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hA : Branch M A)
    {q : Fin n} (hq : q ∉ M) (u : unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    Branch (insert q M) (Function.update A q (colProj u b)) := by
  rw [colProj_eq_vecProj]
  exact branch_insert' hA hq (isQubitState_col u b)

/-- Measuring an unmeasured qubit `q` of a branch's vector with outcome `b` gives the branch
vector with `|u_b⟩⟨u_b|` on `q`. -/
lemma measOp_act_prodOp (q : Fin n) (u : unitaryGroup (Fin 2) ℂ) (b : Fin 2)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hq : A q = 1) (Ψ : State n) :
    measOp q u b (act (prodOp A) Ψ) = act (prodOp (Function.update A q (colProj u b))) Ψ := by
  rw [measOp, embed_wire1_op1, act_act, prodOp_mul]
  congr 3
  funext r
  by_cases hr : r = q
  · subst hr
    simp [hq]
  · simp [Function.update_of_ne hr]

/-! ## The branch bound -/

lemma act_prodOp_vecProj (v : Fin n → Fin 2 → ℂ) (Ψ : State n) :
    act (prodOp fun q => vecProj (v q)) Ψ = ⟪prodState v, Ψ⟫_ℂ • prodState v := by
  ext x
  rw [act_apply, inner_eq_sum, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [prodOp_apply, vecProj, Matrix.of_apply, Finset.prod_mul_distrib, prodState_apply,
    star_prod]
  ring

lemma vecProj_basisVec_add : vecProj (basisVec 0) + vecProj (basisVec 1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecProj, basisVec]

lemma vecProj_basisVec_orth : (vecProj (basisVec 0))ᴴ * vecProj (basisVec 1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecProj, basisVec, Matrix.mul_apply]

/-- Splitting an unmeasured qubit into `|0⟩⟨0| + |1⟩⟨1|`: two orthogonal pieces. -/
lemma norm_sq_split (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (q : Fin n) (hq : A q = 1)
    (Ψ : State n) :
    ‖act (prodOp A) Ψ‖ ^ 2 =
      ‖act (prodOp (Function.update A q (vecProj (basisVec 0)))) Ψ‖ ^ 2 +
        ‖act (prodOp (Function.update A q (vecProj (basisVec 1)))) Ψ‖ ^ 2 := by
  have hA : A = Function.update A q (vecProj (basisVec 0) + vecProj (basisVec 1)) := by
    rw [vecProj_basisVec_add, ← hq, Function.update_eq_self]
  have horth : ⟪act (prodOp (Function.update A q (vecProj (basisVec 0)))) Ψ,
      act (prodOp (Function.update A q (vecProj (basisVec 1)))) Ψ⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_act, act_act, prodOp_conjTranspose, prodOp_mul,
      prodOp_eq_zero (q := q) (by simp only [Function.update_self]; exact vecProj_basisVec_orth),
      act_zero, _root_.zero_apply, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← _root_.add_apply, ← act_add, ← prodOp_update_add, ← hA] at h
  rw [sq, sq, sq, h]

/-- **The branch bound**: `‖(⊗_q A_q) Ψ‖² ≤ 2^m · sup_{α ∈ 𝒫} |⟨α|Ψ⟩|²` for a branch with `m`
unmeasured qubits. -/
theorem norm_sq_branch_le (Ψ : State n) :
    ∀ (m : ℕ) (M : Finset (Fin n)) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      M.card + m = n → Branch M A → ‖act (prodOp A) Ψ‖ ^ 2 ≤ 2 ^ m * maxOverlap Ψ := by
  intro m
  induction m with
  | zero =>
    intro M A hM hA
    have hMu : M = Finset.univ := Finset.eq_univ_of_card M (by simpa using hM)
    have hv : ∀ q, ∃ v, IsQubitState v ∧ A q = vecProj v := fun q =>
      hA.2 q (hMu ▸ Finset.mem_univ q)
    choose v hv hAv using hv
    have hA' : A = fun q => vecProj (v q) := funext hAv
    rw [hA', act_prodOp_vecProj, norm_smul, mul_pow, norm_prodState v hv, one_pow, mul_one,
      pow_zero, one_mul]
    exact le_maxOverlap ⟨v, hv, rfl⟩
  | succ m ih =>
    intro M A hM hA
    obtain ⟨q, hq⟩ : ∃ q, q ∉ M := by
      by_contra h
      have hMu : M = Finset.univ :=
        Finset.eq_univ_of_forall fun q => Classical.byContradiction fun hq => h ⟨q, hq⟩
      rw [hMu, Finset.card_univ, Fintype.card_fin] at hM
      omega
    have hcard : (insert q M).card + m = n := by
      rw [Finset.card_insert_of_notMem hq]
      omega
    have hb : ∀ b : Fin 2,
        ‖act (prodOp (Function.update A q (vecProj (basisVec b)))) Ψ‖ ^ 2 ≤
          2 ^ m * maxOverlap Ψ := fun b =>
      ih (insert q M) _ hcard (branch_insert' hA hq (isQubitState_basisVec b))
    rw [norm_sq_split A q (hA.1 q hq) Ψ, pow_succ (2 : ℝ) m]
    linarith [hb 0, hb 1]

end

end QCertBench.GFEUSELESS
