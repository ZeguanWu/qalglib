import QAlgLib.YZZUSYN.Statement
import QAlgLib.EXACTAMP.Rotations
import QAlgLib.LIUQSVTSIM.Wires

/-!
# YZZUSYN: matrices as operators

Lemma V.2 (item `EXACTAMP`) is about operators on finite-dimensional inner product spaces; the circuits are matrices.
`toC A` is the operator of a matrix `A` between Euclidean spaces, the map that defines the `ℓ²` operator norm of
matrices (`Matrix.l2_opNorm_def`). It turns products into compositions and `Aᴴ` into the adjoint, so:
* `toC_seqOp`: the operator of a sequence of matrices is the sequence of their operators;
* `signalRot_eq_proj`, `toC_signalRot`: the matrix `e^{iφ(2Π−I)}` of item `EXACTAMP` (`signalRot`) is the operator
  `phaseOp (JJ†) φ` of Lemma V.2, with `J = |x⟩ ↦ |x⟩|0^a⟩` — the routine fact that item `EXACTAMP` left to this item;
* `ampOp_toC`: Lemma V.2's `𝒜` for the operators of `W` and `J` is the operator of the matrix sequence (72).
-/

namespace QAlgLib.YZZUSYN

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m]
  [DecidableEq n]

/-- **A matrix as an operator** between Euclidean spaces: the map of `Matrix.l2_opNorm_def`. -/
def toC (A : Matrix m n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

lemma ofLp_toC (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) : (toC A x).ofLp = A *ᵥ x.ofLp :=
  rfl

/-- The norm of the operator is the `ℓ²` operator norm of the matrix. -/
lemma norm_toC (A : Matrix m n ℂ) : ‖toC A‖ = ‖A‖ :=
  rfl

lemma toC_mul (A : Matrix l m ℂ) (B : Matrix m n ℂ) : toC (A * B) = toC A ∘L toC B := by
  ext1 x
  exact WithLp.ofLp_injective 2 (by
    rw [ofLp_toC, ContinuousLinearMap.comp_apply, ofLp_toC, ofLp_toC, mulVec_mulVec])

lemma toC_mul' (A B : Matrix n n ℂ) : toC (A * B) = toC A * toC B :=
  toC_mul A B

lemma toC_one : toC (1 : Matrix n n ℂ) = 1 := by
  ext1 x
  exact WithLp.ofLp_injective 2 (by rw [ofLp_toC, one_mulVec]; rfl)

lemma toC_add (A B : Matrix m n ℂ) : toC (A + B) = toC A + toC B := by
  simp only [toC, map_add]

lemma toC_sub (A B : Matrix m n ℂ) : toC (A - B) = toC A - toC B := by
  simp only [toC, map_sub]

lemma toC_smul (c : ℂ) (A : Matrix m n ℂ) : toC (c • A) = c • toC A := by
  simp only [toC, map_smul]

/-- `Aᴴ` is the adjoint. -/
lemma toC_conjTranspose (A : Matrix m n ℂ) : toC Aᴴ = ContinuousLinearMap.adjoint (toC A) := by
  rw [toC, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

lemma toC_star (A : Matrix n n ℂ) : toC (star A) = star (toC A) := by
  rw [star_eq_conjTranspose, toC_conjTranspose, ContinuousLinearMap.star_eq_adjoint]

/-- A unitary matrix is a unitary operator. -/
lemma toC_mem_unitary {A : Matrix n n ℂ} (hA : A ∈ unitaryGroup n ℂ) :
    toC A ∈ unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
  rw [Unitary.mem_iff, ← toC_star, ← toC_mul', ← toC_mul', Unitary.star_mul_self_of_mem hA,
    Unitary.mul_star_self_of_mem hA, toC_one]
  exact ⟨rfl, rfl⟩

/-- An isometry `Jᴴ J = 1` is an isometry of operators. -/
lemma adjoint_toC_comp_toC {A : Matrix m n ℂ} (hA : Aᴴ * A = 1) :
    ContinuousLinearMap.adjoint (toC A) ∘L toC A = 1 := by
  rw [← toC_conjTranspose, ← toC_mul, hA, toC_one]

/-! ## Sequences -/

/-- **The operator of a sequence** of matrices is the sequence of their operators. -/
theorem toC_seqOp (W : Matrix n n ℂ) (rot : ℝ → Matrix n n ℂ) (w : List EXACTAMP.Letter) :
    toC (EXACTAMP.seqOp W rot w) = EXACTAMP.seqOp (toC W) (fun φ => toC (rot φ)) w := by
  induction w with
  | nil => rw [EXACTAMP.seqOp_nil, EXACTAMP.seqOp_nil, toC_one]
  | cons x w ih =>
    rw [EXACTAMP.seqOp_cons, EXACTAMP.seqOp_cons, toC_mul', ih]
    congr 1
    cases x with
    | W => rfl
    | Wdag => exact toC_star W
    | rot φ => rfl

/-! ## The signal rotation -/

/-- `J Jᴴ` is the projector onto the states whose last `a` qubits are all `0`. -/
lemma JJ_apply (n a : ℕ) (z z' : Qubits (n + a)) :
    (EXACTUNIV.J n a * (EXACTUNIV.J n a)ᴴ) z z' =
      if z = z' ∧ ∀ j : Fin a, z (Fin.natAdd n j) = 0 then 1 else 0 := by
  have hA : Agree (Fin.castAddEmb a) z 0 ↔ ∀ j : Fin a, z (Fin.natAdd n j) = 0 := by
    constructor
    · intro h j
      refine h _ fun i hi => ?_
      have h1 := congrArg Fin.val hi
      have h2 := i.isLt
      simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    · intro h j hj
      induction j using Fin.addCases with
      | left i => exact absurd rfl (hj i)
      | right j => exact h j
  rw [LIUQSVTSIM.J_eq_Jd, LIUQSVTSIM.Jd_mul_conjTranspose_apply]
  simp only [hA]

/-- **The signal rotation `e^{iφ(2Π−I)}` with `Π = JJ†`** is `e^{iφ} Π + e^{−iφ} (I − Π)`. -/
theorem signalRot_eq_proj (n a : ℕ) (φ : ℝ) :
    EXACTAMP.signalRot n a φ =
      Complex.exp ((φ : ℂ) * Complex.I) • (EXACTUNIV.J n a * (EXACTUNIV.J n a)ᴴ) +
        Complex.exp (-((φ : ℂ) * Complex.I)) • (1 - EXACTUNIV.J n a * (EXACTUNIV.J n a)ᴴ) := by
  rw [EXACTAMP.signalRot_eq]
  ext z z'
  rw [diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, JJ_apply, smul_eq_mul, smul_eq_mul]
  by_cases hzz : z = z'
  · subst hzz
    by_cases hP : ∀ j : Fin a, z (Fin.natAdd n j) = 0
    · simp [hP]
    · simp [hP]
  · simp [hzz]

/-- **The routine fact left by item `EXACTAMP`**: the matrix `signalRot n a φ` and the operator
`phaseOp (JJ†) φ` of Lemma V.2 are the same map. -/
theorem toC_signalRot (n a : ℕ) (φ : ℝ) :
    toC (EXACTAMP.signalRot n a φ) =
      QSVT.phaseOp (toC (EXACTUNIV.J n a) ∘L ContinuousLinearMap.adjoint (toC (EXACTUNIV.J n a))) φ := by
  have hJ := adjoint_toC_comp_toC (CTMODEL.J_conj_mul_J n a)
  rw [QSVT.phaseOp_eq _ _ (EXACTAMP.isStarProjection_JJ hJ), signalRot_eq_proj, toC_add, toC_smul,
    toC_smul, toC_sub, toC_one, toC_mul, toC_conjTranspose]

/-- **Lemma V.2's `𝒜` is the matrix sequence (72)**: for `W` on `n + a` qubits and `J = |x⟩ ↦ |x⟩|0^a⟩`,
`ampOp` of their operators is the operator of `seqOp W (signalRot n a) (ampWord Φ)`. -/
theorem ampOp_toC {Q : ℕ} (Φ : Fin Q → ℝ) (n a : ℕ) (W : Op (n + a)) :
    EXACTAMP.ampOp (toC W) (toC (EXACTUNIV.J n a)) Φ =
      toC (EXACTAMP.seqOp W (EXACTAMP.signalRot n a) (EXACTAMP.ampWord Φ)) := by
  rw [toC_seqOp, EXACTAMP.ampOp]
  congr 1
  funext φ
  exact (toC_signalRot n a φ).symm

/-! ## Errors -/

/-- `‖J†WJ − cV‖` for operators is the same norm for matrices. -/
lemma norm_conj_sub_toC {n a : ℕ} (W : Op (n + a)) (V : Op n) (c : ℂ) :
    ‖ContinuousLinearMap.adjoint (toC (EXACTUNIV.J n a)) ∘L toC W ∘L toC (EXACTUNIV.J n a) -
        c • toC V‖ = ‖(EXACTUNIV.J n a)ᴴ * W * EXACTUNIV.J n a - c • V‖ := by
  rw [← norm_toC, toC_sub, toC_smul, toC_mul, toC_mul, toC_conjTranspose,
    ContinuousLinearMap.comp_assoc]

/-- An error bound for operators is Definition II.1's error. -/
lemma implementsWithin_of_toC {n a : ℕ} {X : Op (n + a)} {V : Op n} {ε : ℝ}
    (h : ‖toC X ∘L toC (EXACTUNIV.J n a) - toC (EXACTUNIV.J n a) ∘L toC V‖ ≤ ε) :
    CTMODEL.ImplementsWithin X V ε := by
  rw [CTMODEL.implementsWithin_iff_norm, ← norm_toC, toC_sub, toC_mul, toC_mul]
  exact h

end

end QAlgLib.YZZUSYN
