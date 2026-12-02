import QCertBench.QSP.Block

/-!
# QSP: every unitary has an eigendecomposition (block `spectral`)

The source opens with "an arbitrary input unitary `Ŵ = ∑_λ e^{iθ_λ}|u_λ⟩⟨u_λ|`". Mathlib v4.35.0
has the spectral theorem for Hermitian matrices (`Matrix.IsHermitian.spectral_theorem`) and not for
unitary ones, so it is proved here by the textbook induction: an eigenvector `x` exists over `ℂ`,
and `T` preserves `xᗮ` because it preserves inner products and its eigenvalue is a phase.
-/

namespace QCertBench.QSP

open Matrix QCertBench.CIRCUIT Module
open scoped InnerProductSpace

noncomputable section

/-- An inner-product-preserving linear map has an orthonormal eigenbasis, as a family of
`finrank` vectors. -/
theorem exists_eigenfamily (n : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (T : E →ₗ[ℂ] E), finrank ℂ E = n → (∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) →
      ∃ (v : Fin n → E) (c : Fin n → ℂ), Orthonormal ℂ v ∧ (∀ i, ‖c i‖ = 1) ∧
        ∀ i, T (v i) = c i • v i := by
  induction n with
  | zero =>
    intro E _ _ _ T _ _
    exact ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ n ih =>
    intro E _ _ _ T hE hT
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨x0, hx0⟩ := hμ.exists_hasEigenvector
    have hx0ne : x0 ≠ 0 := hx0.2
    set x : E := ((‖x0‖ : ℂ))⁻¹ • x0 with hx
    have hxn : ‖x‖ = 1 := by
      rw [hx, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0ne)]
    have hTx : T x = μ • x := by
      rw [hx, map_smul, hx0.apply_eq_smul, smul_comm]
    have hμn : ‖μ‖ = 1 := by
      have h := hT x x
      rw [hTx, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hxn] at h
      have h2 : (starRingEnd ℂ) μ * μ = 1 := by simpa using h
      have h3 : ‖μ‖ ^ 2 = 1 := by
        have := congrArg norm h2
        rw [norm_mul, RCLike.norm_conj, norm_one] at this
        nlinarith
      nlinarith [norm_nonneg μ]
    have hμ0 : (starRingEnd ℂ) μ ≠ 0 := by
      intro h0
      have : ‖(starRingEnd ℂ) μ‖ = 1 := by rw [RCLike.norm_conj, hμn]
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    set K : Submodule ℂ E := (ℂ ∙ x)ᗮ with hK
    have hmem : ∀ y, y ∈ K ↔ ⟪x, y⟫_ℂ = 0 := fun y => Submodule.mem_orthogonal_singleton_iff_inner_right
    have hKinv : ∀ y ∈ K, T y ∈ K := by
      intro y hy
      rw [hmem] at hy ⊢
      have h := hT x y
      rw [hTx, inner_smul_left, hy] at h
      exact (mul_eq_zero.mp h).resolve_left hμ0
    have hfin : finrank ℂ K = n := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ x)
      have hxne : x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hxn
        exact zero_ne_one hxn
      rw [finrank_span_singleton hxne, hE] at h1
      have h2 : finrank ℂ K = finrank ℂ ↥(ℂ ∙ x)ᗮ := rfl
      omega
    obtain ⟨w, c, hw, hc, hwc⟩ := ih K (T.restrict hKinv) hfin (fun a b => by
      simpa using hT a b)
    refine ⟨Fin.cons x fun i => (w i : E), Fin.cons μ c, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      have hwo := (orthonormal_iff_ite.mp hw)
      have hwK : ∀ i, ⟪x, (w i : E)⟫_ℂ = 0 := fun i => (hmem _).mp (w i).2
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [inner_self_eq_norm_sq_to_K, hxn]
      · simp [hwK j', (Fin.succ_ne_zero j').symm]
      · have : ⟪(w i' : E), x⟫_ℂ = 0 := by
          rw [← inner_conj_symm, hwK i', map_zero]
        simp [this, Fin.succ_ne_zero]
      · have := hwo i' j'
        simpa [Submodule.coe_inner, Fin.succ_inj] using this
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hμn
      · simpa using hc i'
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa using hTx
      · have := congrArg (fun z : K => (z : E)) (hwc i')
        simpa using this

/-- **Block `spectral`**, the claim `Spectral`: every unitary is `∑_λ e^{iθ_λ}|u_λ⟩⟨u_λ|`. -/
theorem spectral : Spectral := by
  intro k W hW
  have hWW : Wᴴ * W = 1 := by
    have := (mem_unitaryGroup_iff'.mp hW)
    simpa [star_eq_conjTranspose] using this
  let T : State k →ₗ[ℂ] State k := (act W).toLinearMap
  have hT : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    change ⟪act W x, act W y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_act]
    have : act Wᴴ (act W y) = y := by
      rw [← KICKBACK.act_mul_apply, hWW, act_one]
      rfl
    rw [this]
  have hE : finrank ℂ (State k) = Fintype.card (Qubits k) := finrank_euclideanSpace
  obtain ⟨v, c, hv, hc, hvc⟩ := exists_eigenfamily _ (State k) T hE hT
  let e := Fintype.equivFin (Qubits k)
  have hon : Orthonormal ℂ (v ∘ e) := hv.comp _ e.injective
  let b := basisOfOrthonormalOfCardEqFinrank hon hE.symm
  let u : OrthonormalBasis (Qubits k) ℂ (State k) := b.toOrthonormalBasis (by
    simpa [b] using hon)
  have hu : ∀ l, u l = v (e l) := fun l => by
    simp [u, b]
  refine ⟨u, fun l => Complex.arg (c (e l)), ?_⟩
  have hphase : ∀ l, Complex.exp ((Complex.arg (c (e l)) : ℂ) * Complex.I) = c (e l) := by
    intro l
    have := Complex.norm_mul_exp_arg_mul_I (c (e l))
    rw [hc, Complex.ofReal_one, one_mul] at this
    exact this
  apply Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits k) |>.injective
  apply ContinuousLinearMap.ext
  intro ψ
  change act W ψ = act _ ψ
  have hA := act_sum_outer u (fun l => Complex.exp ((Complex.arg (c (e l)) : ℂ) * Complex.I)) ψ
  rw [hA]
  conv_lhs => rw [← u.sum_repr' ψ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, hphase, mul_comm, ← smul_smul]
  congr 1
  rw [hu]
  exact hvc (e l)

end

end QCertBench.QSP
