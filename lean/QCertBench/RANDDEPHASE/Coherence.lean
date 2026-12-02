import QCertBench.RANDDEPHASE.Dephase
import QCertBench.SVD.Basic

/-!
# RANDDEPHASE: claim (c), the coherence is contracted on the range of `Q`

CXS14 App. C, Eq. (C1), with the supremum form of `ε'` (issue SSO-12), on the range of an orthogonal
projector `Q` that commutes with `H` (issue SSO-3).

Proof. `Q` commutes with `e^{−itH}`, so `Q R(ρ) Q = R(ρ)` for `ρ = QρQ`. For the contraction, put
`P = 1 − |ψ⟩⟨ψ|` and `M = QP`, the orthogonal projector onto `ran Q ∩ ψ^⊥`, which commutes with `H`.
Since `e^{itH}ψ = e^{itE}ψ` and `P` commutes with `e^{−itH}`,
`P R(ρ) ψ = (1/τ) ∫₀^τ e^{itE} e^{−itH} w dt` with `w = Pρψ`. Now `Mw = w`, so in an orthonormal
eigenbasis `(b_i, λ_i)` of `H`, `w = Σ_i c_i M b_i` with `c_i = ⟨b_i, w⟩`, and each `M b_i` is `0`
or an eigenvector of `H` in `ran Q ∩ ψ^⊥` with eigenvalue `λ_i`. Hence
`P R(ρ) ψ = M Σ_i c_i Φ_τ(E − λ_i) b_i`, and `c_i ≠ 0` forces `M b_i ≠ 0`, so `|λ_i − E| ≥ Δ` and
`|Φ_τ(E − λ_i)| ≤ ε'`. Since `‖M x‖ ≤ ‖x‖`, Parseval gives
`‖P R(ρ) ψ‖² ≤ Σ_i |c_i|² |Φ_τ(E − λ_i)|² ≤ ε'² Σ_i |c_i|² = ε'² ‖w‖²`.
-/

namespace QCertBench.RANDDEPHASE

open Matrix MeasureTheory QCertBench.DENSITY QCertBench.SCHROD
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Projectors -/

lemma mv_sub (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : mv (A - B) x = mv A x - mv B x := by
  rw [mv, map_sub]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma ketbra_eq_outer (ψ : EuclideanSpace ℂ ι) : ketbra ψ = SVD.outer ψ ψ := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma outer_smul_left (a : ℂ) (u v : EuclideanSpace ℂ ι) :
    SVD.outer (a • u) v = a • SVD.outer u v := by
  ext i j
  simp only [SVD.outer, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma outer_smul_right (b : ℂ) (u v : EuclideanSpace ℂ ι) :
    SVD.outer u (b • v) = star b • SVD.outer u v := by
  ext i j
  simp only [SVD.outer, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  ring

/-- `|ψ⟩⟨ψ|` commutes with `H` when `ψ` is an eigenvector of the Hermitian `H`. -/
lemma ketbra_mul_comm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι} {E : ℝ}
    (hψ : mv H ψ = (E : ℂ) • ψ) : ketbra ψ * H = H * ketbra ψ := by
  rw [ketbra_eq_outer, outer_mul, mul_outer, hH.eq, hψ, outer_smul_left, outer_smul_right,
    Complex.star_def, Complex.conj_ofReal]

/-- `Q|ψ⟩⟨ψ| = |ψ⟩⟨ψ|` for `Qψ = ψ`. -/
lemma mul_ketbra_of_mv {Q : Matrix ι ι ℂ} {ψ : EuclideanSpace ℂ ι} (hQψ : mv Q ψ = ψ) :
    Q * ketbra ψ = ketbra ψ := by
  rw [ketbra_eq_outer, mul_outer, hQψ]

/-- `|ψ⟩⟨ψ|Q = |ψ⟩⟨ψ|` for Hermitian `Q` with `Qψ = ψ`. -/
lemma ketbra_mul_of_mv {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) {ψ : EuclideanSpace ℂ ι}
    (hQψ : mv Q ψ = ψ) : ketbra ψ * Q = ketbra ψ := by
  rw [ketbra_eq_outer, outer_mul, hQ.eq, hQψ]

omit [Fintype ι] in
/-- `P = 1 − |ψ⟩⟨ψ|` is Hermitian. -/
lemma isHermitian_perp (ψ : EuclideanSpace ℂ ι) : (1 - ketbra ψ).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_one, ketbra_eq_outer, SVD.conjTranspose_outer]

/-- `P² = P` for a unit `ψ`. -/
lemma perp_mul_perp {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    (1 - ketbra ψ) * (1 - ketbra ψ) = 1 - ketbra ψ := by
  have hK : ketbra ψ * ketbra ψ = ketbra ψ := by
    rw [ketbra_eq_outer, SVD.outer_mul_outer, inner_self_eq_norm_sq_to_K, hψ]
    simp
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hK]
  abel

/-- `Pψ = 0` for a unit `ψ`. -/
lemma mv_perp_self {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) : mv (1 - ketbra ψ) ψ = 0 := by
  rw [mv_sub, mv_one, mv_ketbra, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-! ## The contraction -/

/-- **The coherence bound** of (c), for `Qρ = ρ`. -/
lemma coherence_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {τ : ℝ}
    {ψ : EuclideanSpace ℂ ι} {E : ℝ} (hψn : ‖ψ‖ = 1) (hψ : mv H ψ = (E : ℂ) • ψ)
    {Q : Matrix ι ι ℂ} (hQh : Q.IsHermitian) (hQQ : Q * Q = Q) (hQH : Q * H = H * Q)
    (hQψ : mv Q ψ = ψ) {Δ : ℝ}
    (hgap : ∀ (E' : ℝ) (φ : EuclideanSpace ℂ ι), φ ≠ 0 → mv H φ = (E' : ℂ) • φ →
      mv Q φ = φ → ⟪ψ, φ⟫_ℂ = 0 → Δ ≤ |E' - E|)
    {ε' : ℝ} (hε : ∀ ω : ℝ, Δ ≤ |ω| → ‖uniformCharFun τ ω‖ ≤ ε') (hε0 : 0 ≤ ε')
    {ρ : Matrix ι ι ℂ} (hQρ : Q * ρ = ρ) :
    ‖mv (1 - ketbra ψ) (mv (randEvol H τ ρ) ψ)‖ ≤ ε' * ‖mv (1 - ketbra ψ) (mv ρ ψ)‖ := by
  set P : Matrix ι ι ℂ := 1 - ketbra ψ with hPdef
  set M : Matrix ι ι ℂ := Q * P with hMdef
  -- `P` and `M`
  have hPH : P * H = H * P := by
    rw [hPdef, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, ketbra_mul_comm hH hψ]
  have hQP : Q * P = P * Q := by
    rw [hPdef, mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one, mul_ketbra_of_mv hQψ,
      ketbra_mul_of_mv hQh hQψ]
  have hPP : P * P = P := perp_mul_perp hψn
  have hPh : P.IsHermitian := isHermitian_perp ψ
  have hMh : M.IsHermitian := by
    rw [IsHermitian, hMdef, conjTranspose_mul, hPh.eq, hQh.eq, hQP]
  have hMM : M * M = M := by
    rw [hMdef, Matrix.mul_assoc, ← Matrix.mul_assoc P, ← hQP, Matrix.mul_assoc, hPP,
      ← Matrix.mul_assoc, hQQ]
  have hMH : M * H = H * M := by
    rw [hMdef, Matrix.mul_assoc, hPH, ← Matrix.mul_assoc, hQH, Matrix.mul_assoc]
  have hQM : Q * M = M := by rw [hMdef, ← Matrix.mul_assoc, hQQ]
  have hMψ : mv M ψ = 0 := by rw [hMdef, mv_mul, mv_perp_self hψn, map_zero]
  -- `w = Pρψ` and `Mw = w`
  set w : EuclideanSpace ℂ ι := mv P (mv ρ ψ) with hwdef
  have hMw : mv M w = w := by
    rw [hwdef, hMdef, mv_mul, ← mv_mul P P, hPP, ← mv_mul Q P, hQP, mv_mul, ← mv_mul Q ρ, hQρ]
  -- the eigenbasis of `H`
  set b := hH.eigenvectorBasis with hbdef
  set lam := hH.eigenvalues with hlamdef
  have hb : ∀ i, mv H (b i) = ((lam i : ℝ) : ℂ) • b i := fun i => by
    apply WithLp.ofLp_injective 2
    rw [mv_eq, WithLp.ofLp_toLp, hH.mulVec_eigenvectorBasis, WithLp.ofLp_smul, Complex.coe_smul]
  have hMb : ∀ i, mv H (mv M (b i)) = ((lam i : ℝ) : ℂ) • mv M (b i) := fun i => by
    rw [← mv_mul, ← hMH, mv_mul, hb, map_smul]
  set c : ι → ℂ := fun i => ⟪b i, w⟫_ℂ with hcdef
  have hwexp : w = ∑ i, c i • mv M (b i) := by
    conv_lhs => rw [← hMw, ← b.sum_repr' w]
    rw [map_sum]
    simp only [map_smul, hcdef]
  -- `c_i ≠ 0` forces the gap
  have hgap' : ∀ i, c i ≠ 0 → ‖uniformCharFun τ (E - lam i)‖ ≤ ε' := by
    intro i hci
    have hc : c i = ⟪mv M (b i), w⟫_ℂ := by
      rw [hcdef]
      dsimp only
      rw [inner_mv_of_isHermitian hMh, hMw]
    have hφ : mv M (b i) ≠ 0 := by
      intro h0
      rw [hc, h0, inner_zero_left] at hci
      exact hci rfl
    have hQφ : mv Q (mv M (b i)) = mv M (b i) := by rw [← mv_mul, hQM]
    have hψφ : ⟪ψ, mv M (b i)⟫_ℂ = 0 := by
      rw [← inner_mv_of_isHermitian hMh, hMψ, inner_zero_left]
    have hg := hgap (lam i) (mv M (b i)) hφ (hMb i) hQφ hψφ
    exact hε _ (by rwa [abs_sub_comm])
  -- `P R(ρ) ψ = M Σ_i c_i Φ_τ(E − λ_i) b_i`
  set Φ : ι → ℂ := fun i => uniformCharFun τ (E - lam i) with hΦdef
  have hA : mv P (mv (randEvol H τ ρ) ψ) = mv M (∑ i, (c i * Φ i) • b i) := by
    have hpt : ∀ t : ℝ, mv P (mv (DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) ψ) =
        ∑ i, (c i * Complex.exp (Complex.I * ((E - lam i : ℝ) : ℂ) * t)) • mv M (b i) := by
      intro t
      rw [mv_mul, mv_mul, mv_evol_eigen hψ, map_smul, map_smul, map_smul,
        ← mv_mul P (DUHAMEL.evol H t), commute_evol_of_commute hPH t, mv_mul, ← hwdef, hwexp,
        map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mv_evol_eigen (hMb i), smul_smul, smul_smul]
      congr 1
      rw [mul_comm (Complex.exp _) (c i), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hint : ∀ i ∈ (Finset.univ : Finset ι), IntervalIntegrable
        (fun t : ℝ => (c i * Complex.exp (Complex.I * ((E - lam i : ℝ) : ℂ) * t)) • mv M (b i))
        volume 0 τ := fun i _ =>
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).smul continuous_const).intervalIntegrable
        0 τ
    rw [mv_randEvol, map_smul,
      ← (mv P).intervalIntegral_comp_comm (intervalIntegrable_mv_conjEvol H ρ ψ 0 τ)]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum hint, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, map_smul,
      smul_smul]
    congr 1
    rw [hΦdef]
    dsimp only
    rw [uniformCharFun]
    push_cast
    ring
  -- norms
  have hnormw : ‖w‖ = √(∑ i, ‖c i‖ ^ 2) := by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_eq]
    simp only [b.repr_apply_apply, hcdef]
  have hnormsum : ‖∑ i, (c i * Φ i) • b i‖ = √(∑ i, ‖c i * Φ i‖ ^ 2) := by
    have h := b.sum_repr_symm (WithLp.toLp 2 fun i => c i * Φ i)
    simp only at h
    rw [h, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
  have hterm : ∀ i, ‖c i * Φ i‖ ^ 2 ≤ ε' ^ 2 * ‖c i‖ ^ 2 := by
    intro i
    rw [norm_mul, mul_pow, mul_comm (‖c i‖ ^ 2)]
    by_cases hci : c i = 0
    · simp [hci]
    · have h := hgap' i hci
      gcongr
  calc ‖mv P (mv (randEvol H τ ρ) ψ)‖ = ‖mv M (∑ i, (c i * Φ i) • b i)‖ := by rw [hA]
    _ ≤ ‖∑ i, (c i * Φ i) • b i‖ := norm_mv_le_of_proj hMh hMM _
    _ = √(∑ i, ‖c i * Φ i‖ ^ 2) := hnormsum
    _ ≤ √(ε' ^ 2 * ∑ i, ‖c i‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hterm i
    _ = ε' * √(∑ i, ‖c i‖ ^ 2) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε0]
    _ = ε' * ‖w‖ := by rw [hnormw]

/-- **(c)** of block `randdephase`. -/
theorem coherence : Coherence ι := by
  intro H τ hH hτ ψ E hψn hψ Q hQh hQQ hQH hQψ Δ hΔ hgap ε' hε ρ _ hQρQ
  have hQρ : Q * ρ = ρ := by
    calc Q * ρ = Q * (Q * ρ * Q) := by rw [hQρQ]
      _ = Q * ρ * Q := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
      _ = ρ := hQρQ
  have hε0 : 0 ≤ ε' := le_trans (norm_nonneg _) (hε Δ (by rw [abs_of_pos hΔ]))
  refine ⟨?_, coherence_bound hH hψn hψ hQh hQQ hQH hQψ hgap hε hε0 hQρ⟩
  have hpt : ∀ t : ℝ, Q * (DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) * Q =
      DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t) := by
    intro t
    have h1 := commute_evol_of_commute hQH t
    have h2 := commute_evol_of_commute hQH (-t)
    calc Q * (DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)) * Q
        = (Q * DUHAMEL.evol H t) * ρ * (DUHAMEL.evol H (-t) * Q) := by
          simp only [Matrix.mul_assoc]
      _ = DUHAMEL.evol H t * (Q * ρ * Q) * DUHAMEL.evol H (-t) := by
          rw [h1, ← h2]
          simp only [Matrix.mul_assoc]
      _ = DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t) := by rw [hQρQ]
  unfold randEvol
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_integral_mul (intervalIntegrable_conjEvol H ρ 0 τ)]
  simp_rw [hpt]

end

end QCertBench.RANDDEPHASE
