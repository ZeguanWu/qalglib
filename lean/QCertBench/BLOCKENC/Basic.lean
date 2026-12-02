import QCertBench.BLOCKENC.Statement
import QCertBench.CIRCUIT.Basic
import QCertBench.HYBRID.Basic

/-!
# BLOCKENC: the top-left block and the two claims

Lemmas about the definitions of `QCertBench.BLOCKENC.Model` that later items can reuse:
* `zeroIn a s` (`|0⟩^{⊗a} ⊗ I`) in coordinates, and `(⟨0|^{⊗a} ⊗ I)(|0⟩^{⊗a} ⊗ I) = I`;
* `block U` is the top-left block, entry `(x, y)` being `U (0^a x) (0^a y)`;
* `‖block U‖ ≤ 1` for a unitary `U` (GSLW's "since `‖U‖ = 1`").

It proves the claims `NormBound` and `Trivial` of `QCertBench.BLOCKENC.Statement`.
-/

namespace QCertBench.BLOCKENC

open Matrix QCertBench.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a s : ℕ}

/-! ## `|0⟩^{⊗a} ⊗ I` and the top-left block -/

lemma ancIn_apply (v : State a) (z : Qubits (a + s)) (y : Qubits s) :
    ancIn s v z y = tensor v (ket y) z :=
  rfl

lemma zeroIn_apply (z : Qubits (a + s)) (y : Qubits s) :
    zeroIn a s z y = if z = Fin.append 0 y then 1 else 0 := by
  rw [zeroIn, ancIn_apply, tensor_ket, ket_apply]

lemma zeroIn_conjTranspose_apply (y : Qubits s) (z : Qubits (a + s)) :
    (zeroIn a s)ᴴ y z = if z = Fin.append 0 y then 1 else 0 := by
  rw [conjTranspose_apply, zeroIn_apply]
  split_ifs <;> simp

lemma mul_zeroIn_apply {ι : Type*} (M : Matrix ι (Qubits (a + s)) ℂ) (i : ι) (y : Qubits s) :
    (M * zeroIn a s) i y = M i (Fin.append 0 y) := by
  simp [mul_apply, zeroIn_apply]

lemma zeroIn_conjTranspose_mul_apply {ι : Type*} [Fintype ι] (M : Matrix (Qubits (a + s)) ι ℂ)
    (y : Qubits s) (j : ι) : ((zeroIn a s)ᴴ * M) y j = M (Fin.append 0 y) j := by
  simp only [mul_apply, zeroIn_conjTranspose_apply]
  simp

/-- The block is the top-left block: entry `(x, y)` is `U` at `|0^a x⟩, |0^a y⟩`. -/
lemma block_apply (U : Op (a + s)) (x y : Qubits s) :
    block U x y = U (Fin.append 0 x) (Fin.append 0 y) := by
  rw [block, mul_zeroIn_apply, zeroIn_conjTranspose_mul_apply]

lemma append_zero_inj (x y : Qubits s) :
    Fin.append (0 : Qubits a) x = Fin.append 0 y ↔ x = y := by
  refine ⟨fun h => funext fun j => ?_, fun h => h ▸ rfl⟩
  have := congrFun h (Fin.natAdd a j)
  rwa [Fin.append_right, Fin.append_right] at this

/-- `(⟨0|^{⊗a} ⊗ I)(|0⟩^{⊗a} ⊗ I) = I`: `|0⟩^{⊗a} ⊗ I` is an isometry. -/
lemma zeroIn_conjTranspose_mul_self : (zeroIn a s)ᴴ * zeroIn a s = 1 := by
  ext x y
  rw [zeroIn_conjTranspose_mul_apply, zeroIn_apply, one_apply]
  simp only [append_zero_inj]

lemma block_one : block (1 : Op (a + s)) = 1 := by
  rw [block, Matrix.mul_one, zeroIn_conjTranspose_mul_self]

/-! ## Norms -/

lemma norm_zeroIn_le : ‖zeroIn a s‖ ≤ 1 := by
  have h : ‖zeroIn a s‖ * ‖zeroIn a s‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, zeroIn_conjTranspose_mul_self]
    exact HYBRID.norm_one_le
  nlinarith [norm_nonneg (zeroIn a s)]

lemma norm_zeroIn_conjTranspose_le : ‖(zeroIn a s)ᴴ‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose]
  exact norm_zeroIn_le

/-- `‖(⟨0|^{⊗a} ⊗ I)M(|0⟩^{⊗a} ⊗ I)‖ ≤ ‖M‖`. -/
lemma norm_block_le_norm (M : Op (a + s)) : ‖block M‖ ≤ ‖M‖ := by
  calc ‖block M‖ ≤ ‖(zeroIn a s)ᴴ * M‖ * ‖zeroIn a s‖ := l2_opNorm_mul _ _
    _ ≤ (‖(zeroIn a s)ᴴ‖ * ‖M‖) * 1 :=
        mul_le_mul (l2_opNorm_mul _ _) norm_zeroIn_le (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (1 * ‖M‖) * 1 := by
        gcongr
        exact norm_zeroIn_conjTranspose_le
    _ = ‖M‖ := by ring

/-- GSLW's "since `‖U‖ = 1`": the block of a unitary has norm at most `1`. -/
lemma norm_block_le_one {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    ‖block U‖ ≤ 1 :=
  (norm_block_le_norm U).trans (HYBRID.norm_le_one_of_mem_unitaryGroup hU)

/-! ## The claims -/

/-- **GSLW p. 41**: `‖A‖ ≤ ‖A − α B‖ + α‖B‖ ≤ ε + α` for the block `B` of `U`. -/
theorem normBound : NormBound := by
  intro s a α ε A U ⟨hU, hα, _, hA⟩
  have hB : ‖(α : ℂ) • block U‖ ≤ α := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    calc α * ‖block U‖ ≤ α * 1 := mul_le_mul_of_nonneg_left (norm_block_le_one hU) hα.le
      _ = α := mul_one α
  calc ‖A‖ = ‖(A - (α : ℂ) • block U) + (α : ℂ) • block U‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - (α : ℂ) • block U‖ + ‖(α : ℂ) • block U‖ := norm_add_le _ _
    _ ≤ α + ε := by linarith

/-- Every wire of `0 + s` qubits is a wire of the system. -/
lemma agree_natAddEmb_zero (x y : Qubits (0 + s)) : Agree (Fin.natAddEmb 0) x y := by
  intro j hj
  exact absurd (Fin.ext (by simp) : Fin.natAddEmb 0 ⟨j.val, by have := j.isLt; omega⟩ = j) (hj _)

/-- The block of the trivial encoding is `U`. -/
lemma block_trivialEnc (U : Op s) : block (trivialEnc U) = U := by
  ext x y
  rw [block_apply, trivialEnc, embed_apply, ite_eq_left (agree_natAddEmb_zero _ _)]
  have h : ∀ v : Qubits s, Fin.append (0 : Qubits 0) v ∘ Fin.natAddEmb 0 = v := fun v =>
    funext fun i => Fin.append_right _ _ i
  rw [h, h]

/-- **GSLW Definition 44**: a unitary is a `(1, 0, 0)`-block-encoding of itself. -/
theorem trivial : Trivial := by
  intro s U hU
  refine ⟨embed_mem_unitaryGroup _ hU, one_pos, le_rfl, ?_⟩
  rw [block_trivialEnc, Complex.ofReal_one, one_smul, sub_self, norm_zero]

end

end QCertBench.BLOCKENC
