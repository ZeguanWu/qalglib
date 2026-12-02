import QCertBench.QUBITIZATION.Statement
import QCertBench.LCUEXACT.Basic
import QCertBench.AA.Iterate

/-!
# QUBITIZATION: the signal operator `⟨G|M|G⟩` on vectors

The tools for the proofs. Write `A = ancIn s g = |G⟩ ⊗ I`, a `2^{a+s} × 2^s` matrix, so that
`sig g M = A† M A`. For a unit vector `g`:
* `A v = g ⊗ v` (`mv_ancIn`) and `A†A = I` (`conjTranspose_ancIn_mul_self`);
* `|G⟩⟨G| ⊗ I = AA†` (`onAnc_outer`), so `(2|G⟩⟨G| − I) ⊗ I = 2AA† − I` (`onAnc_reflG`), and
  `A†(2AA† − I) = A†` (`conjTranspose_ancIn_mul_refl`): the reflection does not change `⟨G|`;
* `⟨g ⊗ w|M|g ⊗ v⟩ = ⟨w|⟨G|M|G⟩|v⟩` (`inner_tensor_act`);
* two operators agree if they agree on every unit eigenvector of a Hermitian matrix
  (`op_eq_of_eigen`, block `spectral`: Mathlib's `Matrix.IsHermitian.eigenvectorBasis`).
-/

namespace QCertBench.QUBITIZATION

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open scoped InnerProductSpace ComplexConjugate Kronecker

noncomputable section

variable {a s : ℕ}

/-! ## Matrices on vectors, rectangular ones included -/

/-- `B x` for a matrix `B` (rectangular or not) and a vector `x` of the Euclidean space. -/
def mv {m n : Type*} [Fintype n] (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ m :=
  WithLp.toLp 2 (B *ᵥ WithLp.ofLp x)

lemma mv_apply {m n : Type*} [Fintype n] (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (i : m) :
    mv B x i = ∑ j, B i j * x j :=
  rfl

lemma act_eq_mv {n : ℕ} (U : Op n) (φ : State n) : act U φ = mv U φ :=
  act_eq U φ

lemma mv_mul {l m n : Type*} [Fintype m] [Fintype n] (B : Matrix l m ℂ) (C : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) : mv (B * C) x = mv B (mv C x) := by
  simp only [mv, mulVec_mulVec]

lemma mv_smul {m n : Type*} [Fintype n] (B : Matrix m n ℂ) (c : ℂ) (x : EuclideanSpace ℂ n) :
    mv B (c • x) = c • mv B x := by
  ext i
  simp only [mv_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma inner_mv {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n)
    (y : EuclideanSpace ℂ m) : ⟪mv B x, y⟫_ℂ = ⟪x, mv Bᴴ y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, mv_apply, conjTranspose_apply, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Two matrices with the same action on every vector are equal. -/
lemma mv_ext {m n : Type*} [Fintype n] [DecidableEq n] {B C : Matrix m n ℂ}
    (h : ∀ x, mv B x = mv C x) : B = C := by
  ext i j
  have h' := congrArg (fun φ : EuclideanSpace ℂ m => φ i) (h (EuclideanSpace.single j 1))
  simpa [mv_apply, PiLp.single_apply] using h'

/-! ## Tensor products -/

/-- `⟨u ⊗ v, u' ⊗ v'⟩ = ⟨u, u'⟩⟨v, v'⟩` (as item `QLSP`'s `Sanity.inner_tensor`). -/
lemma inner_tensor {m k : ℕ} (u u' : State m) (v v' : State k) :
    ⟪tensor u v, tensor u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m k).symm _ _ fun z => ?_
  rw [tensor_apply, tensor_apply, Fin.appendEquiv_symm_apply, map_mul]
  ring

lemma inner_self_eq_one {n : ℕ} {g : State n} (hg : ‖g‖ = 1) : ⟪g, g⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hg]
  norm_num

/-- `A ⊗ I` on a product state (item `UNCOMPUTE`'s `act_embed_castAdd_tensor`). -/
lemma act_onAnc_tensor (B : Op a) (u : State a) (w : State s) :
    act (onAnc s B) (tensor u w) = tensor (act B u) w := by
  rw [onAnc, embed_castAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

/-- Every basis state of `a + s` qubits is a product of basis states. -/
lemma ket_eq_tensor (z : Qubits (a + s)) :
    ket z = tensor (ket fun i => z (Fin.castAdd s i)) (ket fun j => z (Fin.natAdd a j)) := by
  rw [tensor_ket, Fin.append_castAdd_natAdd]

/-! ## `A = |G⟩ ⊗ I` -/

lemma mv_ancIn (g : State a) (v : State s) : mv (ancIn s g) v = tensor g v := by
  ext z
  simp only [mv_apply, ancIn_apply, tensor_apply, ket_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [Finset.sum_ite_eq]
  simp

lemma inner_tensor_mv (g : State a) (w : State s) (φ : State (a + s)) :
    ⟪tensor g w, φ⟫_ℂ = ⟪w, mv (ancIn s g)ᴴ φ⟫_ℂ := by
  rw [← mv_ancIn, inner_mv]

/-- `⟨u ⊗ w| ⋅` against `⟨G| ⊗ I`: `(⟨G| ⊗ I)(u ⊗ w) = ⟨G, u⟩ w`. -/
lemma mv_ancIn_conjTranspose_tensor (g u : State a) (w : State s) :
    mv (ancIn s g)ᴴ (tensor u w) = ⟪g, u⟫_ℂ • w := by
  refine ext_inner_left ℂ fun w' => ?_
  rw [← inner_tensor_mv, inner_tensor, inner_smul_right, mul_comm]

lemma conjTranspose_ancIn_mul_self {g : State a} (hg : ‖g‖ = 1) :
    (ancIn s g)ᴴ * ancIn s g = 1 := by
  refine mv_ext fun v => ?_
  rw [mv_mul, mv_ancIn, mv_ancIn_conjTranspose_tensor, inner_self_eq_one hg, one_smul]
  simp [mv, one_mulVec]

lemma mv_ancIn_conjTranspose_tensor_self {g : State a} (hg : ‖g‖ = 1) (v : State s) :
    mv (ancIn s g)ᴴ (tensor g v) = v := by
  rw [mv_ancIn_conjTranspose_tensor, inner_self_eq_one hg, one_smul]

/-- `|G⟩⟨G|` acts as `u ↦ ⟨G, u⟩ G`. -/
lemma act_outer (g u : State a) : act (SVD.outer g g) u = ⟪g, u⟫_ℂ • g := by
  ext x
  simp only [act_apply, SVD.outer, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul, RCLike.star_def]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `|G⟩⟨G| ⊗ I = AA†`. -/
lemma onAnc_outer (g : State a) : onAnc s (SVD.outer g g) = ancIn s g * (ancIn s g)ᴴ := by
  refine AA.op_ext fun z => ?_
  rw [ket_eq_tensor, act_onAnc_tensor, act_outer, act_eq_mv (ancIn s g * (ancIn s g)ᴴ), mv_mul,
    mv_ancIn_conjTranspose_tensor, mv_smul, mv_ancIn, tensor_smul_left]

lemma onAnc_one : onAnc s (1 : Op a) = 1 :=
  embed_one _

lemma onAnc_mul (B C : Op a) : onAnc s (B * C) = onAnc s B * onAnc s C :=
  embed_mul _ B C

/-- `(2|G⟩⟨G| − I) ⊗ I = 2AA† − I`. -/
lemma onAnc_reflG (g : State a) :
    onAnc s (reflG g) = (2 : ℂ) • (ancIn s g * (ancIn s g)ᴴ) - 1 := by
  have h : reflG g = (2 : ℂ) • SVD.outer g g + (-1 : ℂ) • (1 : Op a) := by
    rw [reflG, neg_one_smul, sub_eq_add_neg]
  rw [h, onAnc, embed_add, embed_smul, embed_smul, embed_one, ← onAnc, onAnc_outer, neg_one_smul,
    sub_eq_add_neg]

/-- `A†(2AA† − I) = A†`: the reflection does not change `⟨G| ⊗ I`. -/
lemma conjTranspose_ancIn_mul_refl {g : State a} (hg : ‖g‖ = 1) :
    (ancIn s g)ᴴ * onAnc s (reflG g) = (ancIn s g)ᴴ := by
  rw [onAnc_reflG, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc,
    conjTranspose_ancIn_mul_self hg, Matrix.one_mul, Matrix.mul_one, two_smul, add_sub_cancel_right]

lemma refl_mul_ancIn {g : State a} (hg : ‖g‖ = 1) :
    onAnc s (reflG g) * ancIn s g = ancIn s g := by
  rw [onAnc_reflG, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
    conjTranspose_ancIn_mul_self hg, Matrix.mul_one, Matrix.one_mul, two_smul, add_sub_cancel_right]

lemma onAnc_reflG_conjTranspose (g : State a) :
    (onAnc s (reflG g))ᴴ = onAnc s (reflG g) := by
  rw [onAnc_reflG, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_one]
  congr 2
  simp

lemma onAnc_reflG_mul_self {g : State a} (hg : ‖g‖ = 1) :
    onAnc s (reflG g) * onAnc s (reflG g) = 1 := by
  have h : ancIn s g * (ancIn s g)ᴴ * (ancIn s g * (ancIn s g)ᴴ) = ancIn s g * (ancIn s g)ᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ancIn s g)ᴴ, conjTranspose_ancIn_mul_self hg,
      Matrix.one_mul]
  rw [onAnc_reflG, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, smul_smul]
  module

lemma onAnc_reflG_mem {g : State a} (hg : ‖g‖ = 1) :
    onAnc s (reflG g) ∈ unitaryGroup (Qubits (a + s)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, onAnc_reflG_conjTranspose,
    onAnc_reflG_mul_self hg]

/-! ## `⟨G|M|G⟩` on vectors -/

/-- `⟨G|M|G⟩ v = (⟨G| ⊗ I) M (g ⊗ v)`. -/
lemma act_sig (g : State a) (M : Op (a + s)) (v : State s) :
    act (sig g M) v = mv (ancIn s g)ᴴ (act M (tensor g v)) := by
  rw [act_eq_mv, sig, mv_mul, mv_mul, mv_ancIn, ← act_eq_mv]

/-- `⟨g ⊗ w|M|g ⊗ v⟩ = ⟨w|⟨G|M|G⟩|v⟩`. -/
lemma inner_tensor_act (g : State a) (w : State s) (M : Op (a + s)) (v : State s) :
    ⟪tensor g w, act M (tensor g v)⟫_ℂ = ⟪w, act (sig g M) v⟫_ℂ := by
  rw [inner_tensor_mv, act_sig]

/-- The projection `|G⟩⟨G| ⊗ I` of `M(g ⊗ v)` is `g ⊗ ⟨G|M|G⟩v`. -/
lemma act_onAnc_outer_act (g : State a) (M : Op (a + s)) (v : State s) :
    act (onAnc s (SVD.outer g g)) (act M (tensor g v)) = tensor g (act (sig g M) v) := by
  rw [onAnc_outer, act_eq_mv (ancIn s g * (ancIn s g)ᴴ), mv_mul, act_sig, mv_ancIn]

/-- The reflection acts on `M(g ⊗ v)` as `2 g ⊗ ⟨G|M|G⟩v − M(g ⊗ v)`. -/
lemma act_refl_act (g : State a) (M : Op (a + s)) (v : State s) :
    act (onAnc s (reflG g)) (act M (tensor g v)) =
      (2 : ℂ) • tensor g (act (sig g M) v) - act M (tensor g v) := by
  rw [← act_onAnc_outer_act, onAnc_outer, act_eq_mv (ancIn s g * (ancIn s g)ᴴ), onAnc_reflG,
    AA.act_sub, act_smul, act_one, _root_.sub_apply, _root_.smul_apply,
    act_eq_mv (ancIn s g * (ancIn s g)ᴴ), one_apply_eq_self]

lemma sig_refl_mul {g : State a} (hg : ‖g‖ = 1) (M : Op (a + s)) :
    sig g (onAnc s (reflG g) * M) = sig g M := by
  rw [sig, sig, ← Matrix.mul_assoc, conjTranspose_ancIn_mul_refl hg]

lemma sig_one {g : State a} (hg : ‖g‖ = 1) : sig g (1 : Op (a + s)) = (1 : Op s) := by
  rw [sig, Matrix.mul_one, conjTranspose_ancIn_mul_self hg]

lemma sig_conjTranspose (g : State a) (M : Op (a + s)) : sig g Mᴴ = (sig g M)ᴴ := by
  rw [sig, sig, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-! ## Unit vectors -/

/-- Two unit vectors with inner product `1` are equal. -/
lemma eq_of_inner_eq_one {n : ℕ} {u w : State n} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (h : ⟪u, w⟫_ℂ = 1) : w = u := by
  have h2 : ‖u - w‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, hu, hw, h]
    norm_num
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-- A unit vector `w` with `⟨u, w⟩ = l` real, `|l| ≥ 1`, for a unit `u`, is `l u`. -/
lemma eq_smul_of_inner {n : ℕ} {u w : State n} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {l : ℝ}
    (h : ⟪u, w⟫_ℂ = l) (hl : 1 ≤ |l|) : w = (l : ℂ) • u := by
  have hl2 : 1 ≤ l ^ 2 := by
    have := sq_abs l
    nlinarith [abs_nonneg l]
  have h2 : ‖w - (l : ℂ) • u‖ ^ 2 = 1 - l ^ 2 := by
    rw [@norm_sub_sq ℂ, hw, norm_smul, hu, inner_smul_right, ← inner_conj_symm, h]
    simp only [Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs, Complex.conj_ofReal,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have h3 : ‖w - (l : ℂ) • u‖ ^ 2 = 0 :=
    le_antisymm (by rw [h2]; linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3))

/-! ## Eigenvectors of a Hermitian matrix (block `spectral`) -/

/-- Two operators that agree on every unit eigenvector of a Hermitian `H` are equal: Mathlib's
`Matrix.IsHermitian.eigenvectorBasis` is an orthonormal basis of eigenvectors. -/
lemma op_eq_of_eigen {H M N : Op s} (hH : H.IsHermitian)
    (h : ∀ (l : ℝ) (v : State s), ‖v‖ = 1 → act H v = (l : ℂ) • v → act M v = act N v) :
    M = N := by
  have hb : ∀ j, act M (hH.eigenvectorBasis j) = act N (hH.eigenvectorBasis j) := by
    intro j
    refine h (hH.eigenvalues j) _ (hH.eigenvectorBasis.orthonormal.1 j) ?_
    rw [act_eq, hH.mulVec_eigenvectorBasis j]
    ext x
    simp [RCLike.real_smul_eq_coe_mul]
  refine AA.op_ext fun y => ?_
  rw [← hH.eigenvectorBasis.sum_repr (ket y), map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hb j]

/-- `|⟨u, M u⟩| ≤ 1` for a unit `u` and a unitary `M`: the eigenvalues of `⟨G|M|G⟩` lie in
`[−1, 1]`. -/
lemma norm_inner_act_le {n : ℕ} {M : Op n} (hM : M ∈ unitaryGroup (Qubits n) ℂ) {u : State n}
    (hu : ‖u‖ = 1) : ‖⟪u, act M u⟫_ℂ‖ ≤ 1 := by
  calc ‖⟪u, act M u⟫_ℂ‖ ≤ ‖u‖ * ‖act M u‖ := norm_inner_le_norm u _
    _ = 1 := by rw [AA.norm_act_unitary hM, hu, mul_one]

end

end QCertBench.QUBITIZATION
