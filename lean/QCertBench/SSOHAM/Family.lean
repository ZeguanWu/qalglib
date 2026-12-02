import QCertBench.SSOHAM.Statement
import QCertBench.LTQLSP.Spectral

/-!
# SSOHAM: the facts `Spectral M c g` for any Hermitian `M` with `√g‖v‖ ≤ ‖Mv‖` and `‖M‖ ≤ 1`

The block's (2)–(4) for `H = M P^⊥_c M`, `H′ = σ⁺ ⊗ MP^⊥_c + σ⁻ ⊗ P^⊥_c M` and `x = M⁻¹c/‖M⁻¹c‖`, used for both
families (`M = A(s)`, `c = |b̄⟩`, and `M = (1 − s)1 + sA`, `c = |b⟩`).
* `SigmaPM`: `σ^± = (X ± iY)/2` are LTQLSP's `σ₊`, `σ₋`, so `Ham' M c = LTQLSP.Hgen M (Qb c)`;
* (2): `H = (P^⊥M)†(P^⊥M) ⪰ 0` (Supp. p. 6), `‖H‖ ≤ ‖M‖²‖P^⊥‖`, `Hx = 0` (13), the kernel from the injectivity of
  `M`, and the gap (14) by SSO19's Supp. p. 7 argument (issue SSO-5): for `Hφ = γφ`, `γ ≠ 0`, the vector
  `w = P^⊥Mφ ≠ 0` has `P^⊥w = w` and `P^⊥M²w = γw`, so `γ‖w‖² = ⟨w, M²w⟩ = ‖Mw‖² ≥ g‖w‖²`;
* (3): Hermitian, the norm by the two parts of a vector, (11) on the two parts, the kernel and the gap by LTQLSP's
  `ker_Hgen` and `gap_Hgen`;
* (4): `V = {|1⟩c}^⊥` contains `|0⟩x`, `ker H′ ∩ V = span{|0⟩x}`, and `V` is invariant under `H′`, because
  `H′` is Hermitian and `H′|1⟩c = |0⟩MP^⊥c = 0` (issue SSO-3).
-/

namespace QCertBench.SSOHAM

open Matrix Set QCertBench.CIRCUIT
open QCertBench.DENSITY (kron)
open QCertBench.LTQLSP (Qb sigmaPlus sigmaMinus Hgen top bot decomp act_Hgen act_Hgen_bot act_Qb
  act_Qb_self act_Qb_Qb Qb_isHermitian inner_act_conj act_kron tensor_zero_right inner_tensor01 tensor01_ne_zero
  finrank_span_pair ker_Hgen gap_Hgen Hgen_isHermitian injective_of_ge isUnit_of_ge b_ne_zero inner_self_one
  zero_ne_one_q1)
open QCertBench.QLSP (solState)
open QCertBench.ADIABATIC (realSpectrum)
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

noncomputable section

variable {N : ℕ}

/-! ### `σ^±` -/

theorem sigmaP_eq : sigmaP = sigmaPlus := by
  rw [sigmaP, sigmaPlus]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, PAULI.pauliYMat]
  ring_nf

theorem sigmaM_eq : sigmaM = sigmaMinus := by
  rw [sigmaM, sigmaMinus]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, PAULI.pauliYMat]
  ring_nf

/-- **`SigmaPM`**. -/
theorem sigmaPM : SigmaPM :=
  ⟨sigmaP_eq, sigmaM_eq⟩

theorem Ham'_eq (M : Op N) (c : State N) : Ham' M c = Hgen M (Qb c) := by
  rw [Ham', sigmaP_eq, sigmaM_eq]
  rfl

/-! ### Tools -/

theorem op_ext {M M' : Op N} (h : ∀ v, act M v = act M' v) : M = M' :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits N)).injective (ContinuousLinearMap.ext h)

theorem act_mul_apply (A B : Op N) (v : State N) : act (A * B) v = act A (act B v) := by
  rw [act_mul]
  rfl

theorem norm_act_le (M : Op N) (v : State N) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ :=
  ADIABATIC.norm_op_apply_le M v

theorem norm_act_le_of_le {M : Op N} (hM : ‖M‖ ≤ 1) (v : State N) : ‖act M v‖ ≤ ‖v‖ :=
  (norm_act_le M v).trans (by nlinarith [norm_nonneg v])

theorem norm_sq_parts (u v : State N) :
    ‖tensor (ket (0 : Qubits 1)) u + tensor (ket 1) v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_tensor01, norm_tensor, norm_tensor, norm_ket, norm_ket]
  simp

theorem Qb_mul_Qb {c : State N} (hc : ‖c‖ = 1) : Qb c * Qb c = Qb c :=
  op_ext fun v => by
    rw [act_mul]
    exact act_Qb_Qb hc v

theorem norm_Qb_le {c : State N} (hc : ‖c‖ = 1) : ‖Qb c‖ ≤ 1 :=
  ADIABATIC.norm_le_one_of_proj (Qb_isHermitian c).eq (Qb_mul_Qb hc)

/-- `⟨a, Ub⟩ = ⟨Ua, b⟩` for Hermitian `U`. -/
theorem inner_act_herm {U : Op N} (hU : U.IsHermitian) (a b : State N) :
    ⟪a, act U b⟫_ℂ = ⟪act U a, b⟫_ℂ := by
  have h := inner_act_conj U a b
  rwa [hU.eq] at h

theorem act_ham (M : Op N) (c v : State N) : act (Ham M c) v = act M (act (Qb c) (act M v)) := by
  rw [Ham, act_mul, act_mul]
  rfl

theorem act_M_solState {M : Op N} (hU : IsUnit M) (c : State N) :
    act M (solState M c) = ((‖act M⁻¹ c‖ : ℂ))⁻¹ • c := by
  rw [solState, map_smul, QLSP.act_act_inv hU]

theorem norm_ofReal_inv_ne {M : Op N} (hU : IsUnit M) {c : State N} (hc : c ≠ 0) :
    ((‖act M⁻¹ c‖ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (QLSP.act_inv_ne_zero hU hc))

section Family

variable {M : Op N} {c : State N} {g : ℝ}

/-! ### (2): `H = M P^⊥_c M` -/

theorem ham_eq_conj (hc : ‖c‖ = 1) (hM : M.IsHermitian) : Ham M c = (Qb c * M)ᴴ * (Qb c * M) := by
  rw [Ham, conjTranspose_mul, hM.eq, (Qb_isHermitian c).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (Qb c) (Qb c) M, Qb_mul_Qb hc]

theorem posSemidef_ham (hc : ‖c‖ = 1) (hM : M.IsHermitian) : (Ham M c).PosSemidef := by
  rw [ham_eq_conj hc hM]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem norm_ham_le (hc : ‖c‖ = 1) (hup : ‖M‖ ≤ 1) : ‖Ham M c‖ ≤ 1 := by
  rw [Ham]
  calc ‖M * Qb c * M‖ ≤ ‖M * Qb c‖ * ‖M‖ := norm_mul_le _ _
    _ ≤ (‖M‖ * ‖Qb c‖) * ‖M‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 :=
        mul_le_mul (mul_le_mul hup (norm_Qb_le hc) (norm_nonneg _) zero_le_one) hup (norm_nonneg _)
          (by norm_num)
    _ = 1 := by norm_num

theorem ham_solState (hc : ‖c‖ = 1) (hU : IsUnit M) : act (Ham M c) (solState M c) = 0 := by
  rw [act_ham, act_M_solState hU, map_smul, act_Qb_self hc, smul_zero, map_zero]

theorem ker_ham (hc : ‖c‖ = 1) (hU : IsUnit M) (hinj : Function.Injective (act M)) :
    LinearMap.ker (act (Ham M c) : State N →ₗ[ℂ] State N) = Submodule.span ℂ {solState M c} := by
  apply le_antisymm
  · intro ψ hψ
    rw [LinearMap.mem_ker] at hψ
    change act (Ham M c) ψ = 0 at hψ
    rw [act_ham] at hψ
    have h1 : act (Qb c) (act M ψ) = 0 := hinj (hψ.trans (map_zero _).symm)
    rw [act_Qb, sub_eq_zero] at h1
    rw [Submodule.mem_span_singleton]
    refine ⟨⟪c, act M ψ⟫_ℂ * (‖act M⁻¹ c‖ : ℂ), ?_⟩
    apply hinj
    rw [map_smul, act_M_solState hU, smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_ofReal_inv_ne hU (b_ne_zero hc)), mul_one]
    exact h1.symm
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    exact ham_solState hc hU

/-- **The gap (14)** by SSO19's Supp. p. 7 argument (issue SSO-5). -/
theorem gap_ham (hc : ‖c‖ = 1) (hM : M.IsHermitian) (hg : 0 ≤ g)
    (hlow : ∀ v, Real.sqrt g * ‖v‖ ≤ ‖act M v‖) {γ : ℝ} (hγ : γ ∈ realSpectrum (Ham M c)) (hγ0 : γ ≠ 0) :
    g ≤ γ := by
  have hH : (Ham M c).IsHermitian := (posSemidef_ham hc hM).isHermitian
  obtain ⟨j, hj⟩ := (ADIABATIC.mem_realSpectrum_iff hH).1 hγ
  set φ : State N := hH.eigenvectorBasis j
  have hφ1 : ‖φ‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have hφ : act (Ham M c) φ = (γ : ℂ) • φ := by
    rw [act_eq, hH.mulVec_eigenvectorBasis j, hj]
    rfl
  rw [act_ham] at hφ
  set w := act (Qb c) (act M φ) with hw
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ0
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hφ
    have h2 := congrArg norm hφ.symm
    rw [norm_smul, hφ1, mul_one, norm_zero] at h2
    exact hγc (norm_eq_zero.1 h2)
  have hQw : act (Qb c) w = w := act_Qb_Qb hc _
  have hMMw : act (Qb c) (act M (act M w)) = (γ : ℂ) • w := by
    rw [hφ, map_smul, map_smul]
  have e1 : ⟪w, act (Qb c) (act M (act M w))⟫_ℂ = ⟪act M w, act M w⟫_ℂ := by
    rw [inner_act_herm (Qb_isHermitian c), hQw, inner_act_herm hM]
  rw [hMMw, inner_smul_right] at e1
  have hre := congrArg Complex.re e1
  rw [Complex.re_ofReal_mul] at hre
  have e3 : γ * ‖w‖ ^ 2 = ‖act M w‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact hre
  have hsq : g * ‖w‖ ^ 2 ≤ ‖act M w‖ ^ 2 := by
    have h0 : 0 ≤ Real.sqrt g * ‖w‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have h1 : (Real.sqrt g * ‖w‖) ^ 2 ≤ ‖act M w‖ ^ 2 := pow_le_pow_left₀ h0 (hlow w) 2
    rwa [mul_pow, Real.sq_sqrt hg] at h1
  have hwpos : 0 < ‖w‖ ^ 2 := by
    have := norm_pos_iff.2 hw0
    positivity
  exact le_of_mul_le_mul_right (by rw [e3]; exact hsq) hwpos

/-! ### (3): `H′ = σ⁺ ⊗ MP^⊥_c + σ⁻ ⊗ P^⊥_c M` -/

theorem ham'_isHermitian (hM : M.IsHermitian) : (Ham' M c).IsHermitian := by
  rw [Ham'_eq]
  exact Hgen_isHermitian hM (Qb_isHermitian c)

theorem norm_ham'_le (hc : ‖c‖ = 1) (hup : ‖M‖ ≤ 1) : ‖Ham' M c‖ ≤ 1 := by
  have hMQ : ‖M * Qb c‖ ≤ 1 := (norm_mul_le _ _).trans (by
    nlinarith [norm_Qb_le hc, norm_nonneg M, norm_nonneg (Qb c)])
  have hQM : ‖Qb c * M‖ ≤ 1 := (norm_mul_le _ _).trans (by
    nlinarith [norm_Qb_le hc, norm_nonneg M, norm_nonneg (Qb c)])
  refine ADIABATIC.norm_le_of_forall_apply zero_le_one fun ψ => ?_
  change ‖act (Ham' M c) ψ‖ ≤ 1 * ‖ψ‖
  rw [one_mul, Ham'_eq, decomp ψ, act_Hgen]
  have h1 := norm_act_le_of_le hMQ (bot ψ)
  have h2 := norm_act_le_of_le hQM (top ψ)
  have hsq : ‖tensor (ket (0 : Qubits 1)) (act (M * Qb c) (bot ψ)) +
      tensor (ket 1) (act (Qb c * M) (top ψ))‖ ^ 2 ≤
      ‖tensor (ket (0 : Qubits 1)) (top ψ) + tensor (ket 1) (bot ψ)‖ ^ 2 := by
    rw [norm_sq_parts, norm_sq_parts]
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

theorem act_proj0_ket0 : act (proj (0 : Qubits 1)) (ket 0) = ket 0 := by
  simp [act_proj_ket]

theorem act_proj0_ket1 : act (proj (0 : Qubits 1)) (ket 1) = 0 := by
  simp [act_proj_ket, zero_ne_one_q1.symm]

theorem act_proj1_ket0 : act (proj (1 : Qubits 1)) (ket 0) = 0 := by
  simp [act_proj_ket, zero_ne_one_q1]

theorem act_proj1_ket1 : act (proj (1 : Qubits 1)) (ket 1) = ket 1 := by
  simp [act_proj_ket]

/-- **Eq. (11)**. -/
theorem ham'_sq (hc : ‖c‖ = 1) :
    Ham' M c * Ham' M c =
      kron (proj (0 : Qubits 1)) (Ham M c) + kron (proj (1 : Qubits 1)) (Qb c * (M * M) * Qb c) := by
  apply op_ext
  intro ψ
  rw [act_mul_apply, Ham'_eq, decomp ψ, act_Hgen, act_Hgen, act_add,
    _root_.add_apply, map_add, map_add, act_kron, act_kron, act_kron, act_kron, act_proj0_ket0,
    act_proj0_ket1, act_proj1_ket0, act_proj1_ket1, tensor_zero_left, tensor_zero_left, add_zero, zero_add]
  congr 2
  · rw [act_mul, act_mul, Ham, act_mul, act_mul]
    change act M (act (Qb c) (act (Qb c) (act M (top ψ)))) = act M (act (Qb c) (act M (top ψ)))
    rw [act_Qb_Qb hc]
  · rw [act_mul, act_mul, act_mul, act_mul, act_mul]
    rfl

theorem x_ne_zero (hc : ‖c‖ = 1) (hU : IsUnit M) : solState M c ≠ 0 :=
  b_ne_zero (QLSP.targetUnit N M c hU (b_ne_zero hc))

theorem QM_solState (hc : ‖c‖ = 1) (hU : IsUnit M) : act (Qb c * M) (solState M c) = 0 := by
  rw [act_mul]
  change act (Qb c) (act M (solState M c)) = 0
  rw [act_M_solState hU, map_smul, act_Qb_self hc, smul_zero]

theorem ker_ham' (hc : ‖c‖ = 1) (hU : IsUnit M) (hinj : Function.Injective (act M)) :
    LinearMap.ker (act (Ham' M c) : State (1 + N) →ₗ[ℂ] State (1 + N)) =
      Submodule.span ℂ {tensor (ket (0 : Qubits 1)) (solState M c), tensor (ket (1 : Qubits 1)) c} := by
  rw [Ham'_eq]
  exact ker_Hgen hc hinj (x_ne_zero hc hU) (QM_solState hc hU)

theorem gap_ham' (hc : ‖c‖ = 1) (hM : M.IsHermitian) (hlow : ∀ v, Real.sqrt g * ‖v‖ ≤ ‖act M v‖)
    {μ : ℝ} (hμ : μ ∈ realSpectrum (Ham' M c)) (hμ0 : μ ≠ 0) : Real.sqrt g ≤ |μ| := by
  rw [Ham'_eq] at hμ
  exact gap_Hgen hc hM hlow hμ hμ0

/-! ### (4): the subspace `V` -/

theorem mem_Vsub {ψ : State (1 + N)} : ψ ∈ Vsub c ↔ ⟪tensor (ket (1 : Qubits 1)) c, ψ⟫_ℂ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

theorem tensor0_mem_Vsub (w : State N) : tensor (ket (0 : Qubits 1)) w ∈ Vsub c := by
  rw [mem_Vsub]
  exact inner_eq_zero_symm.1 (inner_tensor01 w c)

/-- **`V` is invariant under `H′`** (issue SSO-3): the range of `H′` is orthogonal to `|1⟩c ∈ ker H′`. -/
theorem Vsub_invariant (hc : ‖c‖ = 1) (hM : M.IsHermitian) (ψ : State (1 + N)) :
    act (Ham' M c) ψ ∈ Vsub c := by
  rw [mem_Vsub]
  rw [inner_act_herm (ham'_isHermitian hM), Ham'_eq, act_Hgen_bot, act_mul]
  change ⟪tensor (ket (0 : Qubits 1)) (act M (act (Qb c) c)), ψ⟫_ℂ = 0
  rw [act_Qb_self hc, map_zero, tensor_zero_right, inner_zero_left]

theorem ker_inf_Vsub (hc : ‖c‖ = 1) (hU : IsUnit M) (hinj : Function.Injective (act M)) :
    LinearMap.ker (act (Ham' M c) : State (1 + N) →ₗ[ℂ] State (1 + N)) ⊓ Vsub c =
      Submodule.span ℂ {tensor (ket (0 : Qubits 1)) (solState M c)} := by
  rw [ker_ham' hc hU hinj]
  have hc1 : ‖tensor (ket (1 : Qubits 1)) c‖ = 1 := by rw [norm_tensor, norm_ket, hc, one_mul]
  apply le_antisymm
  · intro ψ hψ
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hψ
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 h1
    rw [mem_Vsub, inner_add_right, inner_smul_right, inner_smul_right,
      inner_eq_zero_symm.1 (inner_tensor01 (solState M c) c), mul_zero, zero_add, inner_self_one hc1,
      mul_one] at h2
    rw [h2, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Submodule.mem_inf.2 ⟨Submodule.subset_span (Or.inl rfl), tensor0_mem_Vsub _⟩

/-! ### The bundle -/

/-- **`Spectral M c g`** for Hermitian `M` with `√g‖v‖ ≤ ‖Mv‖`, `‖M‖ ≤ 1`, `g > 0`, and a unit `c`. -/
theorem spectral_of (hM : M.IsHermitian) (hg : 0 < g) (hlow : ∀ v, Real.sqrt g * ‖v‖ ≤ ‖act M v‖)
    (hup : ‖M‖ ≤ 1) (hc : ‖c‖ = 1) : Spectral M c g := by
  have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  have hinj := injective_of_ge hsg hlow
  have hU := isUnit_of_ge hsg hlow
  have hx : ‖solState M c‖ = 1 := QLSP.targetUnit N M c hU (b_ne_zero hc)
  refine ⟨hx, posSemidef_ham hc hM, norm_ham_le hc hup, ham_solState hc hU, ker_ham hc hU hinj,
    fun γ hγ hγ0 => gap_ham hc hM hg.le hlow hγ hγ0, ham'_isHermitian hM, norm_ham'_le hc hup, ham'_sq hc,
    ker_ham' hc hU hinj, ?_, fun μ hμ hμ0 => gap_ham' hc hM hlow hμ hμ0, tensor0_mem_Vsub _,
    ker_inf_Vsub hc hU hinj⟩
  rw [ker_ham' hc hU hinj]
  exact finrank_span_pair (tensor01_ne_zero (b_ne_zero hx) 0) (tensor01_ne_zero (b_ne_zero hc) 1)
    (inner_tensor01 _ _)

end Family

end

end QCertBench.SSOHAM
