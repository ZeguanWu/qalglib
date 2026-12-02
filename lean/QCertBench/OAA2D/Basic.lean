import QCertBench.OAA2D.Statement
import QCertBench.QUBITIZATION.Basic

/-!
# OAA2D: the proof of BCCKS Lemma 3.7

The source's route (arXiv:1312.1414v2, proof of Lemma 3.7, PDF p. 10):
* `act_block_of_split`, `norm_zeroProj_act`, `inner_qOp`: Eq. (13);
* `qOp_eq`: "this holds for a basis of eigenvectors of `Q`, so `Q = p𝟙`", through QUBITIZATION's
  `op_eq_of_eigen` (block `spectral`: Mathlib's `Matrix.IsHermitian.eigenvectorBasis`);
* `inner_complement`: the inner product of Eqs. (10) and (11);
* `act_adjoint_good`, `act_qOp_eq`, `zeroProj_complement`: Eqs. (14) and (15).
-/

namespace QCertBench.OAA2D

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QUBITIZATION
open scoped InnerProductSpace

noncomputable section

variable {μ n : ℕ}

/-! ## `Π` and `⟨0^μ| ⊗ 𝟙` -/

/-- `(⟨0^μ| ⊗ 𝟙)φ`. -/
abbrev down (φ : State (μ + n)) : State n :=
  mv (zeroIn μ n)ᴴ φ

lemma norm_ket_zero {m : ℕ} : ‖(ket 0 : State m)‖ = 1 := by
  simp [ket]

lemma down_add (φ χ : State (μ + n)) : down (φ + χ) = down φ + down χ := by
  ext i
  simp only [mv_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

lemma down_sub (φ χ : State (μ + n)) : down (φ - χ) = down φ - down χ := by
  ext i
  simp only [mv_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma down_smul (c : ℂ) (φ : State (μ + n)) : down (c • φ) = c • down φ :=
  mv_smul _ c φ

lemma down_tensor (ψ : State n) : down (tensor (ket (0 : Qubits μ)) ψ) = ψ :=
  mv_ancIn_conjTranspose_tensor_self norm_ket_zero ψ

/-- `Πφ = |0^μ⟩ ⊗ (⟨0^μ| ⊗ 𝟙)φ`. -/
lemma act_zeroProj (φ : State (μ + n)) :
    act (zeroProj μ n) φ = tensor (ket 0) (down φ) := by
  rw [act_eq_mv, zeroProj, mv_mul]
  exact mv_ancIn _ _

lemma zeroProj_eq_zero_iff (φ : State (μ + n)) : act (zeroProj μ n) φ = 0 ↔ down φ = 0 := by
  rw [act_zeroProj]
  constructor
  · intro h
    have h' := down_tensor (μ := μ) (down φ)
    rw [h] at h'
    rw [← h']
    ext i
    simp [mv_apply]
  · intro h
    rw [h]
    ext z
    simp [tensor_apply]

/-- `|0^μ⟩|w⟩` is orthogonal to `φ` when `Πφ = 0`. -/
lemma inner_tensor_of_zeroProj (w : State n) {φ : State (μ + n)}
    (h : act (zeroProj μ n) φ = 0) : ⟪tensor (ket (0 : Qubits μ)) w, φ⟫_ℂ = 0 := by
  rw [inner_tensor_mv]
  change ⟪w, down φ⟫_ℂ = 0
  rw [(zeroProj_eq_zero_iff φ).1 h, inner_zero_right]

/-- `|0^μ⟩ ⊗ w` is a unit vector when `w` is. -/
lemma norm_tensor_zero {w : State n} (hw : ‖w‖ = 1) : ‖tensor (ket (0 : Qubits μ)) w‖ = 1 := by
  rw [norm_tensor, norm_ket_zero, hw, one_mul]

/-! ## Unitaries -/

lemma adjoint_act_act {m : ℕ} {U : Op m} (hU : U ∈ unitaryGroup (Qubits m) ℂ) (φ : State m) :
    act Uᴴ (act U φ) = φ := by
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  rw [← AA.act_mul_apply, hUU, act_one]
  rfl

lemma act_adjoint_act {m : ℕ} {U : Op m} (hU : U ∈ unitaryGroup (Qubits m) ℂ) (φ : State m) :
    act U (act Uᴴ φ) = φ := by
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hU
  rw [← AA.act_mul_apply, hUU, act_one]
  rfl

/-! ## The amplitudes -/

lemma sqrt_sq_add {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) +
      ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.le,
    Real.mul_self_sqrt (by linarith)]
  push_cast
  ring

/-! ## Eq. (13) and `Q = p𝟙` -/

/-- The top-left block on `ψ` is `(⟨0^μ| ⊗ 𝟙)U|0^μ⟩|ψ⟩`. -/
lemma act_block (U : Op (μ + n)) (ψ : State n) :
    act (block U) ψ = down (act U (tensor (ket 0) ψ)) := by
  have h : mv (zeroIn μ n) ψ = tensor (ket 0) ψ := mv_ancIn _ _
  rw [act_eq_mv, block, mv_mul, mv_mul, act_eq_mv U, h]

/-- `Q = B†B` for the top-left block `B` of `U`. -/
lemma qOp_eq_block (U : Op (μ + n)) : qOp U = (block U)ᴴ * block U := by
  simp only [qOp, block, zeroProj, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- By (8) and `Π|Φ^⊥⟩ = 0`, the top-left block sends `ψ` to `√p V|ψ⟩`. -/
lemma act_block_of_split {U : Op (μ + n)} {V : Op n} {p : ℝ} {ψ : State n} {Φ : State (μ + n)}
    (h : IsSplit U V p ψ Φ) : act (block U) ψ = ((Real.sqrt p : ℝ) : ℂ) • act V ψ := by
  rw [act_block, h.2.2, down_add, down_smul, down_smul, down_tensor,
    (zeroProj_eq_zero_iff Φ).1 h.2.1, smul_zero, add_zero]

/-- `ΠU|0^μ⟩|ψ⟩ = √p |0^μ⟩V|ψ⟩`, the second step of (13) and the third of (14). -/
lemma zeroProj_act_of_split {U : Op (μ + n)} {V : Op n} {p : ℝ} {ψ : State n}
    {Φ : State (μ + n)} (h : IsSplit U V p ψ Φ) :
    act (zeroProj μ n) (act U (tensor (ket 0) ψ)) =
      ((Real.sqrt p : ℝ) : ℂ) • tensor (ket 0) (act V ψ) := by
  rw [act_zeroProj, ← act_block, act_block_of_split h, tensor_smul_right]

/-- The norm in (13). -/
lemma norm_zeroProj_act {U : Op (μ + n)} {V : Op n} {p : ℝ} {ψ : State n} {Φ : State (μ + n)}
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) (hp : 0 < p) (hψ : ‖ψ‖ = 1) (h : IsSplit U V p ψ Φ) :
    ‖act (zeroProj μ n) (act U (tensor (ket 0) ψ))‖ ^ 2 = p := by
  rw [zeroProj_act_of_split h, norm_smul, norm_tensor_zero (by rwa [AA.norm_act_unitary hV]),
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le]

/-- `⟨ψ|Q|ψ⟩ = ‖ΠU|0^μ⟩|ψ⟩‖²`, the first step of (13), with the top-left block for `Π`. -/
lemma inner_qOp_eq (U : Op (μ + n)) (ψ : State n) :
    ⟪ψ, act (qOp U) ψ⟫_ℂ = ((‖act (block U) ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [qOp_eq_block, AA.act_mul_apply, act_eq_mv (block U)ᴴ, ← inner_mv, ← act_eq_mv,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Eq. (13). -/
lemma inner_qOp {U : Op (μ + n)} {V : Op n} {p : ℝ} {ψ : State n} {Φ : State (μ + n)}
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) (hp : 0 < p) (hψ : ‖ψ‖ = 1) (h : IsSplit U V p ψ Φ) :
    ⟪ψ, act (qOp U) ψ⟫_ℂ = (p : ℂ) := by
  rw [inner_qOp_eq, act_block_of_split h, norm_smul, AA.norm_act_unitary hV, hψ, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le]

/-- **"This holds for a basis of eigenvectors of `Q`, so `Q = p𝟙`"** (issue OAA-2). `Q = B†B` is
Hermitian, so it has an orthonormal basis of eigenvectors. For a unit eigenvector `v` with
eigenvalue `l`, `l = ⟨v|Q|v⟩ = p` by (13). So `Q` acts as `p` on the whole basis. -/
theorem qOp_eq {U : Op (μ + n)} {V : Op n} {p : ℝ} (h : Setup U V p) :
    qOp U = (p : ℂ) • (1 : Op n) := by
  obtain ⟨_, hV, hp, _, hsplit⟩ := h
  have hH : (qOp U).IsHermitian := by
    rw [qOp_eq_block]
    exact isHermitian_conjTranspose_mul_self _
  refine op_eq_of_eigen hH fun l v hv hQv => ?_
  obtain ⟨Φ, hΦ⟩ := hsplit v hv
  have hl : (l : ℂ) = (p : ℂ) := by
    have h1 := inner_qOp hV hp hv hΦ
    rwa [hQv, inner_smul_right, inner_self_eq_one hv, mul_one] at h1
  rw [hQv, hl, act_smul, act_one]
  rfl

/-- The block's form: `ΠU†ΠUΠ = pΠ`, the source's `Q = p𝟙` put back on `μ + n` qubits. -/
theorem zeroProj_sandwich {U : Op (μ + n)} {V : Op n} {p : ℝ} (h : Setup U V p) :
    zeroProj μ n * Uᴴ * zeroProj μ n * U * zeroProj μ n = (p : ℂ) • zeroProj μ n := by
  have h1 : zeroProj μ n * Uᴴ * zeroProj μ n * U * zeroProj μ n =
      zeroIn μ n * qOp U * (zeroIn μ n)ᴴ := by
    simp only [zeroProj, qOp, Matrix.mul_assoc]
  rw [h1, qOp_eq h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rfl

/-! ## Eqs. (10) and (11) -/

section Pair

variable {U : Op (μ + n)} {V : Op n} {p : ℝ} {ψ : State n} {Φ Ψ : State (μ + n)}

/-- **`⟨Ψ|Ψ^⊥⟩ = 0`**: "by taking the inner product of these two equations". -/
theorem inner_complement (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ)
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) (hψ : ‖ψ‖ = 1) (h : IsSplit U V p ψ Φ)
    (hΨ : IsComplement U V p ψ Φ Ψ) : ⟪tensor (ket 0) ψ, Ψ⟫_ℂ = 0 := by
  have hgood : ‖tensor (ket (0 : Qubits μ)) (act V ψ)‖ = 1 :=
    norm_tensor_zero (by rwa [AA.norm_act_unitary hV])
  have h1 : ⟪tensor (ket (0 : Qubits μ)) (act V ψ), Φ⟫_ℂ = 0 :=
    inner_tensor_of_zeroProj _ h.2.1
  have h2 : ⟪Φ, tensor (ket (0 : Qubits μ)) (act V ψ)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h1, map_zero]
  rw [← AA.inner_act_unitary hU, h.2.2, hΨ]
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_self_eq_one hgood, inner_self_eq_one h.1, h1, h2, Complex.conj_ofReal]
  ring

/-- `Ψ^⊥` is a state. -/
theorem norm_complement (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ)
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) (hp : 0 < p) (hp1 : p < 1) (hψ : ‖ψ‖ = 1)
    (h : IsSplit U V p ψ Φ) (hΨ : IsComplement U V p ψ Φ Ψ) : ‖Ψ‖ = 1 := by
  have hgood : ‖tensor (ket (0 : Qubits μ)) (act V ψ)‖ = 1 :=
    norm_tensor_zero (by rwa [AA.norm_act_unitary hV])
  have h1 : ⟪tensor (ket (0 : Qubits μ)) (act V ψ), Φ⟫_ℂ = 0 :=
    inner_tensor_of_zeroProj _ h.2.1
  have h2 : ⟪Φ, tensor (ket (0 : Qubits μ)) (act V ψ)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h1, map_zero]
  have h3 : ⟪Ψ, Ψ⟫_ℂ = 1 := by
    rw [← AA.inner_act_unitary hU, hΨ]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_self_eq_one hgood, inner_self_eq_one h.1, h1, h2, Complex.conj_ofReal]
    linear_combination sqrt_sq_add hp hp1
  have h4 : ‖Ψ‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) Ψ, h3]
    simp
  exact (sq_eq_sq₀ (norm_nonneg Ψ) zero_le_one).1 (by rw [h4]; norm_num)

/-- From (10) and (11): `U†|Φ⟩ = √p |Ψ⟩ + √(1 − p) |Ψ^⊥⟩`, where `|Φ⟩ = |0^μ⟩V|ψ⟩`. -/
theorem act_adjoint_good (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) (hp : 0 < p) (hp1 : p < 1)
    (h : IsSplit U V p ψ Φ) (hΨ : IsComplement U V p ψ Φ Ψ) :
    act Uᴴ (tensor (ket 0) (act V ψ)) =
      ((Real.sqrt p : ℝ) : ℂ) • tensor (ket 0) ψ + ((Real.sqrt (1 - p) : ℝ) : ℂ) • Ψ := by
  rw [← adjoint_act_act hU (((Real.sqrt p : ℝ) : ℂ) • tensor (ket 0) ψ +
    ((Real.sqrt (1 - p) : ℝ) : ℂ) • Ψ), map_add, map_smul, map_smul, h.2.2, hΨ]
  congr 1
  have h1 := sqrt_sq_add hp hp1
  ext z
  have h2 := congrArg (fun c : ℂ => c * tensor (ket (0 : Qubits μ)) (act V ψ) z) h1
  simp only [one_mul, add_mul] at h2
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -h2

/-- From (10) and (11): `U†|Φ^⊥⟩ = √(1 − p) |Ψ⟩ − √p |Ψ^⊥⟩`. -/
theorem act_adjoint_perp (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) (hp : 0 < p) (hp1 : p < 1)
    (h : IsSplit U V p ψ Φ) (hΨ : IsComplement U V p ψ Φ Ψ) :
    act Uᴴ Φ =
      ((Real.sqrt (1 - p) : ℝ) : ℂ) • tensor (ket 0) ψ - ((Real.sqrt p : ℝ) : ℂ) • Ψ := by
  rw [← adjoint_act_act hU (((Real.sqrt (1 - p) : ℝ) : ℂ) • tensor (ket 0) ψ -
    ((Real.sqrt p : ℝ) : ℂ) • Ψ), map_sub, map_smul, map_smul, h.2.2, hΨ]
  congr 1
  have h1 := sqrt_sq_add hp hp1
  ext z
  have h2 := congrArg (fun c : ℂ => c * Φ z) h1
  simp only [one_mul, add_mul] at h2
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -h2

/-- The first steps of (14): `Q|ψ⟩ = (⟨0^μ| ⊗ 𝟙)U†ΠU|Ψ⟩ = √p (⟨0^μ| ⊗ 𝟙)U†|Φ⟩`. -/
lemma act_qOp_eq (h : IsSplit U V p ψ Φ) :
    act (qOp U) ψ =
      ((Real.sqrt p : ℝ) : ℂ) • down (act Uᴴ (tensor (ket 0) (act V ψ))) := by
  have h0 : mv (zeroIn μ n) ψ = tensor (ket 0) ψ := mv_ancIn _ _
  have h1 : act (qOp U) ψ =
      down (act Uᴴ (act (zeroProj μ n) (act U (tensor (ket 0) ψ)))) := by
    rw [act_eq_mv, qOp, mv_mul, mv_mul, mv_mul, mv_mul, h0, act_eq_mv Uᴴ, act_eq_mv (zeroProj μ n),
      act_eq_mv U]
  rw [h1, zeroProj_act_of_split h, map_smul, down_smul]

/-- **`Π|Ψ^⊥⟩ = 0`**: Eqs. (14) and (15). -/
theorem zeroProj_complement (hS : Setup U V p) (h : IsSplit U V p ψ Φ)
    (hΨ : IsComplement U V p ψ Φ Ψ) : act (zeroProj μ n) Ψ = 0 := by
  obtain ⟨hU, _, hp, hp1, _⟩ := id hS
  rw [zeroProj_eq_zero_iff]
  have h14 := act_qOp_eq h
  rw [qOp_eq hS, act_smul, act_one, act_adjoint_good hU hp hp1 h hΨ, down_add, down_smul,
    down_smul, down_tensor] at h14
  have hsq : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
  have h15 : (((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ)) • down Ψ = 0 := by
    have h2 : (p : ℂ) • ψ = (p : ℂ) • ψ +
        (((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ)) • down Ψ := by
      calc (p : ℂ) • ψ = _ := h14
        _ = _ := by rw [smul_add, smul_smul, smul_smul, hsq]
    exact add_eq_left.1 h2.symm
  have hne : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact_mod_cast (Real.sqrt_pos.2 hp).ne'
    · exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  exact (smul_eq_zero.1 h15).resolve_left hne

/-- `Ψ^⊥` exists and is unique, since `U` is invertible. -/
theorem existsUnique_complement (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) :
    ∃! Ψ : State (μ + n), IsComplement U V p ψ Φ Ψ := by
  refine ⟨act Uᴴ (((Real.sqrt (1 - p) : ℝ) : ℂ) • tensor (ket 0) (act V ψ) -
    ((Real.sqrt p : ℝ) : ℂ) • Φ), act_adjoint_act hU _, fun Ψ' hΨ' => ?_⟩
  rw [← hΨ', adjoint_act_act hU]

end Pair

end

end QCertBench.OAA2D
