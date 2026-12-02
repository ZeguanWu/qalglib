import QCertBench.OAA.Main
import QCertBench.OAA2D.Sanity
import QCertBench.ROT2.Rotation

/-!
# OAA: sanity checks

1. **The hypotheses hold together** (`setup_holds`): for every `μ = 1 + k`, every `n`, every
   `θ ∈ (0, π/2)` and every unitary `V` there is a unitary `U` with `Setup U V θ`.
2. **`μ = 0` is empty** (`not_setup_zero`), as in item `OAA2D`.
3. **`Φ^⊥` being a state narrows nothing** (`norm_of_split`): it follows from (6) and `Π|Φ^⊥⟩ = 0`.
4. **`R` and `S`** (`reflR_eq_reflection`, `iterS_inv`, `iterS_zpow_neg`): `R` is Mathlib's reflection
   in the range of `Π` (block `refl`); `S⁻¹ = S†`, so `S^ℓ` for negative `ℓ` is what the source means.
5. **The same rotation as in ordinary amplification** (`same_rotation`, block `rot2`): on the plane,
   `S` is ROT2's iterate.
6. **The case the source uses** (`exact_of_angle`, `one_round`): `(2ℓ + 1)θ = π/2` performs `V`
   exactly; the proof of Lemma 3.2 has `sin²θ = 1/4` and `ℓ = 1`.
7. **"For any state" is essential** (`forall_needed`, issue OAA-1): (6) for one state does not give
   (7).
-/

namespace QCertBench.OAA

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QUBITIZATION
open scoped InnerProductSpace

noncomputable section

variable {μ n : ℕ}

/-! ## 1. The hypotheses hold together -/

/-- For every `μ = 1 + k`, `n`, `θ ∈ (0, π/2)` and unitary `V`, the hypotheses of Lemma 3.6 hold for
some unitary `U`: item `OAA2D`'s operator with `p = sin²θ`. -/
theorem setup_holds (k n : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) {V : Op n}
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) : ∃ U : Op ((1 + k) + n), Setup U V θ := by
  obtain ⟨U, hU⟩ := OAA2D.setup_holds k n (sq_sin_pos h0 h1) (sq_sin_lt_one h0 h1) hV
  exact ⟨U, (setup_iff h0 h1).2 hU⟩

/-! ## 2. No ancilla -/

/-- With `μ = 0` the hypotheses cannot hold, as in item `OAA2D`. -/
theorem not_setup_zero {U : Op (0 + n)} {V : Op n} {θ : ℝ} : ¬ Setup U V θ := fun h =>
  OAA2D.not_setup_zero ((setup_iff h.2.2.1 h.2.2.2.1).1 h)

/-! ## 3. The unit norm of `Φ^⊥` -/

/-- The unit norm of `Φ^⊥` follows from (6) and `Π|Φ^⊥⟩ = 0`. -/
theorem norm_of_split {U : Op (μ + n)} {V : Op n} {θ : ℝ} {ψ : State n} {Φ : State (μ + n)}
    (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) (hV : V ∈ unitaryGroup (Qubits n) ℂ) (h0 : 0 < θ)
    (h1 : θ < Real.pi / 2) (hψ : ‖ψ‖ = 1) (hΦ : act (zeroProj μ n) Φ = 0)
    (h : act U (tensor (ket 0) ψ) =
      ((Real.sin θ : ℝ) : ℂ) • tensor (ket 0) (act V ψ) + ((Real.cos θ : ℝ) : ℂ) • Φ) :
    ‖Φ‖ = 1 :=
  OAA2D.norm_of_split hU hV (sq_sin_pos h0 h1) (sq_sin_lt_one h0 h1) hψ hΦ (by
    rw [sqrt_p h0 h1, sqrt_one_sub_p h0 h1]
    exact h)

/-! ## 4. `R` and `S` -/

/-- The range of `Π`: the states with the ancilla in `|0^μ⟩`. -/
def ancZero (μ n : ℕ) : Submodule ℂ (State (μ + n)) :=
  LinearMap.range (act (zeroProj μ n)).toLinearMap

lemma act_mem_ancZero (φ : State (μ + n)) : act (zeroProj μ n) φ ∈ ancZero μ n :=
  LinearMap.mem_range.2 ⟨φ, rfl⟩

lemma tensor_mem_ancZero (w : State n) : tensor (ket (0 : Qubits μ)) w ∈ ancZero μ n := by
  have h := act_mem_ancZero (tensor (ket (0 : Qubits μ)) w)
  rwa [OAA2D.act_zeroProj, OAA2D.down_tensor] at h

lemma mem_orthogonal_of_zeroProj {χ : State (μ + n)} (h : act (zeroProj μ n) χ = 0) :
    χ ∈ (ancZero μ n)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
  change ⟪act (zeroProj μ n) y, χ⟫_ℂ = 0
  rw [OAA2D.act_zeroProj]
  exact OAA2D.inner_tensor_of_zeroProj _ h

/-- `Π` is the orthogonal projection onto its range. -/
lemma starProjection_ancZero (φ : State (μ + n)) :
    (ancZero μ n).starProjection φ = act (zeroProj μ n) φ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (act_mem_ancZero φ) fun w hw => ?_
  refine Submodule.inner_left_of_mem_orthogonal hw (mem_orthogonal_of_zeroProj ?_)
  rw [map_sub, ← AA.act_mul_apply, zeroProj_isProjector.1, sub_self]

/-- **Block `refl`.** `R` is Mathlib's reflection in the range of `Π`: it reflects about the ancilla
state only. -/
theorem reflR_eq_reflection (φ : State (μ + n)) :
    act (reflR μ n) φ = (ancZero μ n).reflection φ := by
  rw [Submodule.reflection_apply, starProjection_ancZero, act_reflR, two_smul, two_smul]

/-- `S⁻¹ = S†`: the integer powers in (7) are powers of the true inverse. -/
theorem iterS_inv {U : Op (μ + n)} (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) :
    (iterS U)⁻¹ = (iterS U)ᴴ :=
  inv_eq_left_inv (iterS_adjoint_mul hU)

/-- `S^{-k} = (S†)^k`. -/
theorem iterS_zpow_neg {U : Op (μ + n)} (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) (k : ℕ) :
    iterS U ^ (-(k : ℤ)) = ((iterS U)ᴴ) ^ k := by
  rw [Matrix.zpow_neg_natCast, ← Matrix.inv_pow', iterS_inv hU]

/-! ## 5. The same rotation as in ordinary amplification (block `rot2`) -/

/-- On the plane, `S` is ROT2's iterate `−R_{U|Ψ⟩} R_K`, for `K` the range of `Π` and
`U|Ψ⟩ = sin θ|Φ⟩ + cos θ|Φ^⊥⟩`. ROT2's reflects about the state `U|Ψ⟩`; `S` does not, and agrees with
it on this plane only. -/
theorem same_rotation {U : Op (μ + n)} {V : Op n} {θ : ℝ} {ψ : State n} {Φ : State (μ + n)}
    (hS : Setup U V θ) (hψ : ‖ψ‖ = 1) (h : IsSplit U V θ ψ Φ) (φ : ℝ) :
    act (iterS U) (planeVec (tensor (ket 0) (act V ψ)) Φ φ) =
      ROT2.iter (ancZero μ n) (act U (tensor (ket 0) ψ))
        (planeVec (tensor (ket 0) (act V ψ)) Φ φ) := by
  rw [rotation hS hψ h, h.2.2]
  exact (ROT2.rotation_step (𝕜 := ℂ) (ancZero μ n) θ φ (tensor_mem_ancZero _)
    (mem_orthogonal_of_zeroProj h.2.1)
    (OAA2D.norm_tensor_zero (by rwa [AA.norm_act_unitary hS.2.1])) h.1).symm

/-! ## 6. The case the source uses -/

/-- When `(2ℓ + 1)θ = π/2`, (7) performs `V` exactly. -/
theorem exact_of_angle {U : Op (μ + n)} {V : Op n} {θ : ℝ} (hS : Setup U V θ) {ψ : State n}
    {Φ : State (μ + n)} (hψ : ‖ψ‖ = 1) (h : IsSplit U V θ ψ Φ) {ℓ : ℤ}
    (hℓ : (2 * (ℓ : ℝ) + 1) * θ = Real.pi / 2) :
    act (iterS U ^ ℓ) (act U (tensor (ket 0) ψ)) = tensor (ket 0) (act V ψ) := by
  rw [lemma36 μ n U V θ hS ψ Φ hψ h ℓ, hℓ, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp

/-- The source's use in the proof of Lemma 3.2: with `sin²θ = 1/4`, one application of `S` performs
`V` exactly. -/
theorem one_round {U : Op (μ + n)} {V : Op n} (hS : Setup U V (Real.pi / 6)) {ψ : State n}
    (hψ : ‖ψ‖ = 1) :
    Real.sin (Real.pi / 6) ^ 2 = 1 / 4 ∧
      act (iterS U) (act U (tensor (ket 0) ψ)) = tensor (ket 0) (act V ψ) := by
  obtain ⟨Φ, hΦ⟩ := hS.2.2.2.2 ψ hψ
  refine ⟨by rw [Real.sin_pi_div_six]; norm_num, ?_⟩
  have h := exact_of_angle hS hψ hΦ (ℓ := 1) (by push_cast; ring)
  rwa [zpow_one] at h

/-! ## 7. "For any state" is essential (issue OAA-1) -/

section ForallNeeded

/-- `|a⟩|b⟩` on `1 + 1` qubits. -/
abbrev kk (a b : Fin 2) : State (1 + 1) := tensor (ket ![a]) (ket ![b])

lemma norm_kk (a b : Fin 2) : ‖kk a b‖ = 1 := by
  rw [norm_tensor, OAA2D.norm_ket_label, OAA2D.norm_ket_label]
  norm_num

lemma comb_good {E : Type*} [AddCommGroup E] [Module ℂ E] {s c : ℂ} (hc : s * s + c * c = 1)
    (g b : E) : s • (s • g + c • b) - c • ((-c) • g + s • b) = g := by
  have h : s • (s • g + c • b) - c • ((-c) • g + s • b) = (s * s + c * c) • g := by module
  rw [h, hc, one_smul]

lemma comb_bad {E : Type*} [AddCommGroup E] [Module ℂ E] {s c : ℂ} (hc : s * s + c * c = 1)
    (g b : E) : c • (s • g + c • b) + s • ((-c) • g + s • b) = b := by
  have h : c • (s • g + c • b) + s • ((-c) • g + s • b) = (s * s + c * c) • b := by module
  rw [h, hc, one_smul]

/-- **"For any state" cannot be weakened to one state.** For every `θ ∈ (0, π/2)`, item `OAA2D`'s
counterexample `U = (R ⊗ 𝟙)·SWAP` and `V = 𝟙` satisfy (6) with `Π|Φ^⊥⟩ = 0` for the state `|0⟩`, and
(7) fails at `ℓ = 1`: here `S` acts on the plane as `|Φ⟩ ↦ −|Φ⟩`, `|Φ^⊥⟩ ↦ |Φ^⊥⟩`. -/
theorem forall_needed {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    OAA2D.swapRot (Real.sin θ ^ 2) ∈ unitaryGroup (Qubits (1 + 1)) ℂ ∧
    ∃ (ψ : State 1) (Φ : State (1 + 1)), ‖ψ‖ = 1 ∧
      IsSplit (OAA2D.swapRot (Real.sin θ ^ 2)) 1 θ ψ Φ ∧
      act (iterS (OAA2D.swapRot (Real.sin θ ^ 2)) ^ (1 : ℤ))
          (act (OAA2D.swapRot (Real.sin θ ^ 2)) (tensor (ket 0) ψ)) ≠
        ((Real.sin ((2 * ((1 : ℤ) : ℝ) + 1) * θ) : ℝ) : ℂ) • tensor (ket 0) (act (1 : Op 1) ψ) +
          ((Real.cos ((2 * ((1 : ℤ) : ℝ) + 1) * θ) : ℝ) : ℂ) • Φ := by
  have hp := sq_sin_pos h0 h1
  have hp1 := sq_sin_lt_one h0 h1
  have hs := sin_pos_of_mem h0 h1
  have hU : OAA2D.swapRot (Real.sin θ ^ 2) ∈ unitaryGroup (Qubits (1 + 1)) ℂ :=
    (OAA2D.forall_needed hp hp1).1
  generalize hUdef : OAA2D.swapRot (Real.sin θ ^ 2) = U at hU ⊢
  obtain ⟨s, hsdef⟩ : ∃ s : ℂ, s = ((Real.sin θ : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = ((Real.cos θ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsc : s * s + c * c = 1 := by
    rw [hsdef, hcdef, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← sq, ← sq, Real.sin_sq_add_cos_sq, Complex.ofReal_one]
  have h00 : (ket 0 : State 1) = ket ![0] := by
    congr 1
    funext i
    fin_cases i
    rfl
  -- `U` on `|0⟩|0⟩` and `|0⟩|1⟩`.
  have hU0 : act U (kk 0 0) = s • kk 0 0 + c • kk 1 0 := by
    rw [← hUdef, kk, OAA2D.swapRot, AA.act_mul_apply, OAA2D.swap_ket, act_onAnc_tensor,
      OAA2D.act_rotOp_zero hp hp1, sqrt_p h0 h1, sqrt_one_sub_p h0 h1, tensor_add_left,
      tensor_smul_left, tensor_smul_left, hsdef, hcdef]
  have hU1 : act U (kk 0 1) = (-c) • kk 0 0 + s • kk 1 0 := by
    rw [← hUdef, kk, OAA2D.swapRot, AA.act_mul_apply, OAA2D.swap_ket, act_onAnc_tensor,
      OAA2D.act_rotOp_one hp hp1, sqrt_p h0 h1, sqrt_one_sub_p h0 h1, tensor_add_left,
      tensor_smul_left, tensor_smul_left, hsdef, hcdef]
  -- `U†` on `|0⟩|0⟩` and `|1⟩|0⟩`.
  have hUg : act U (s • kk 0 0 - c • kk 0 1) = kk 0 0 := by
    rw [map_sub, map_smul, map_smul, hU0, hU1]
    exact comb_good hsc _ _
  have hUb : act U (c • kk 0 0 + s • kk 0 1) = kk 1 0 := by
    rw [map_add, map_smul, map_smul, hU0, hU1]
    exact comb_bad hsc _ _
  have hAg : act Uᴴ (kk 0 0) = s • kk 0 0 - c • kk 0 1 := by
    have := OAA2D.adjoint_act_act hU (s • kk 0 0 - c • kk 0 1)
    rwa [hUg] at this
  have hAb : act Uᴴ (kk 1 0) = c • kk 0 0 + s • kk 0 1 := by
    have := OAA2D.adjoint_act_act hU (c • kk 0 0 + s • kk 0 1)
    rwa [hUb] at this
  -- `R`.
  have hR0 : ∀ b : Fin 2, act (reflR 1 1) (kk 0 b) = kk 0 b := fun b => by
    have := act_reflR_tensor (μ := 1) (n := 1) (ket ![b])
    rwa [h00] at this
  have hP1 : act (zeroProj 1 1) (kk 1 0) = 0 := by
    rw [OAA2D.zeroProj_eq_zero_iff]
    change mv (ancIn 1 (ket 0))ᴴ _ = 0
    rw [mv_ancIn_conjTranspose_tensor, h00]
    simp [ket, EuclideanSpace.inner_single_left]
  have hR1 : act (reflR 1 1) (kk 1 0) = -kk 1 0 := act_reflR_of_zeroProj hP1
  -- `S` on the plane.
  have hSg : act (iterS U) (kk 0 0) = -kk 0 0 := by
    rw [act_iterS, hR0, hAg, map_sub, map_smul, map_smul, hR0, hR0, hUg]
  have hSb : act (iterS U) (kk 1 0) = kk 1 0 := by
    rw [act_iterS, hR1, map_neg, hAb, map_neg, map_add, map_smul, map_smul, hR0, hR0, map_neg, hUb,
      neg_neg]
  have hψ1 : act (1 : Op 1) (ket ![0]) = ket ![0] := by
    rw [act_one]
    rfl
  refine ⟨hU, ket ![0], kk 1 0, OAA2D.norm_ket_label _, ⟨norm_kk _ _, hP1, ?_⟩, fun H => ?_⟩
  · rw [hψ1, h00, ← hsdef, ← hcdef]
    exact hU0
  · rw [hψ1, h00, zpow_one, hU0, map_add, map_smul, map_smul, hSg, hSb] at H
    have hgg : ⟪kk 0 0, kk 0 0⟫_ℂ = 1 := inner_self_eq_one (norm_kk _ _)
    have hgb : ⟪kk 0 0, kk 1 0⟫_ℂ = 0 := by
      rw [kk, kk, inner_tensor]
      have : ⟪(ket ![0] : State 1), ket ![1]⟫_ℂ = 0 := by
        simp [ket, EuclideanSpace.inner_single_left]
      rw [this, zero_mul]
    have hi := congrArg (fun χ : State (1 + 1) => ⟪kk 0 0, χ⟫_ℂ) H
    simp only [inner_add_right, inner_smul_right, inner_neg_right, hgg, hgb, mul_zero, add_zero,
      mul_one, mul_neg] at hi
    have hr : -Real.sin θ = Real.sin ((2 * ((1 : ℤ) : ℝ) + 1) * θ) := by
      rw [hsdef] at hi
      exact_mod_cast hi
    have h3 : (2 * ((1 : ℤ) : ℝ) + 1) * θ = 3 * θ := by
      push_cast
      ring
    rw [h3, Real.sin_three_mul] at hr
    have hz : Real.sin θ * (1 - Real.sin θ ^ 2) = 0 := by
      linear_combination -hr / 4
    exact (mul_pos hs (by linarith)).ne' hz

end ForallNeeded

end

end QCertBench.OAA
