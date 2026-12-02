import QCertBench.KODIST.Rot
import QCertBench.KODIST.Weights
import QCertBench.AA.Iterate

/-!
# KODIST: the eigenphases of `𝒰` concentrate (KO Theorem 3.18)

For an orthogonal eigendecomposition `|1⟩ = ∑_k u_k` of `𝒰`, `𝒰 u_k = e^{iθ_k} u_k`, take the
inner product of Proposition 3.15 with `u_k`:
`((1 − e^{iθ_k})/2) ⟨u_k|1 + iy⟩ = iμ ‖u_k‖²` (`inner_eigen_prop315`), and
`|(1 − e^{iθ})/2| = |sin(θ/2)|`. With `a_k = |⟨u_k|1 + iy⟩|` and `q_k = ‖u_k‖²` this is (H3) of
`Weights.lean`; (H1) is the triangle inequality on `⟨1|1 + iy⟩ = 1 + iμ`, (H2) is Bessel's
inequality for the normalized `u_k` with `‖|1 + iy⟩‖² = 1 + s²` (Fact 3.10), and `|μ| ≤ s` is
Cauchy–Schwarz. `concentration` is the claim `Concentration`.

This replaces KO's spectral-projection argument (Lemma 3.17, Theorem 3.21 on the spectral measure)
by the same computation on one decomposition; the numeric steps are those of Corollary 3.23 with
`t = 1` (see `Weights.lean`).
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT QCertBench.CODEACCESS Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {a g : ℕ}

/-! ## `𝒰` is unitary -/

/-- A diagonal matrix with entries of modulus one is unitary. -/
lemma diag_mem_unitaryGroup {W : Type*} [Fintype W] [DecidableEq W] {d : W → ℂ}
    (hd : ∀ w, ‖d w‖ = 1) : Matrix.diagonal d ∈ Matrix.unitaryGroup W ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext w
  simp only [Pi.star_apply, Complex.star_def]
  rw [Complex.conj_mul', hd]
  simp

/-- `2|0⃗⟩⟨0⃗| − 𝟙` is the diagonal `±1`. -/
lemma reflCore_eq :
    ((2 : ℂ) • proj (0 : Qubits (a + g)) - 1 : Op (a + g)) =
      Matrix.diagonal fun x => if x = 0 then 1 else -1 := by
  ext x y
  rw [Matrix.sub_apply, Matrix.smul_apply, proj, Matrix.single_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = 0
    · subst hx
      norm_num
    · simp [hx, Ne.symm hx]
  · have h0 : ¬ ((0 : Qubits (a + g)) = x ∧ (0 : Qubits (a + g)) = y) :=
      fun h => hxy (h.1.symm.trans h.2)
    simp [hxy, h0]

/-- `𝒰 = REFL_p · ROT_y` is unitary for unitary `𝒫`. -/
lemma koU_mem_unitaryGroup {P : Op (a + g)} (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ)
    (y : Qubits a → ℝ) : koU P y ∈ unitaryGroup (Qubits (a + g)) ℂ := by
  have hPd : Pᴴ ∈ unitaryGroup (Qubits (a + g)) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hP
  have hD : ((2 : ℂ) • proj (0 : Qubits (a + g)) - 1 : Op (a + g)) ∈
      unitaryGroup (Qubits (a + g)) ℂ := by
    rw [reflCore_eq]
    exact diag_mem_unitaryGroup fun x => by by_cases hx : x = 0 <;> simp [hx]
  have hR : rot (g := g) y ∈ unitaryGroup (Qubits (a + g)) ℂ :=
    diag_mem_unitaryGroup fun x => Complex.norm_exp_ofReal_mul_I _
  exact mul_mem (mul_mem (mul_mem hP hD) hPd) hR

/-- For a unitary `U` and an eigenvector `U u = e^{iθ} u`: `⟨u|U w⟩ = e^{iθ} ⟨u|w⟩`. -/
lemma inner_eigen_act {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) {u : State n}
    {θ : ℝ} (hu : act U u = Complex.exp ((θ : ℂ) * Complex.I) • u) (w : State n) :
    ⟪u, act U w⟫_ℂ = Complex.exp ((θ : ℂ) * Complex.I) * ⟪u, w⟫_ℂ := by
  have h := AA.inner_act_unitary hU u w
  rw [hu, inner_smul_left] at h
  have he : Complex.exp ((θ : ℂ) * Complex.I) * conj (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
    rw [mul_comm, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    simp
  calc ⟪u, act U w⟫_ℂ =
        (Complex.exp ((θ : ℂ) * Complex.I) * conj (Complex.exp ((θ : ℂ) * Complex.I))) *
          ⟪u, act U w⟫_ℂ := by rw [he, one_mul]
    _ = Complex.exp ((θ : ℂ) * Complex.I) * ⟪u, w⟫_ℂ := by rw [mul_assoc, h]

/-- `|(1 − e^{iθ})/2| = |sin(θ/2)|`. -/
lemma norm_one_sub_exp_div_two (θ : ℝ) :
    ‖(1 - Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ = |Real.sin (θ / 2)| := by
  have hsplit : Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have key : (1 - Complex.exp ((θ : ℂ) * Complex.I)) / 2 =
      (-Complex.I * (Real.sin (θ / 2) : ℂ)) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [hsplit, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination (-1 / 2 : ℂ) * hcs +
      ((Real.sin (θ / 2) : ℂ) ^ 2 / 2) * Complex.I_mul_I
  rw [key, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I]
  ring

/-! ## The facts (H1)–(H4) and Theorem 3.18 -/

/-- **KO Theorem 3.18** (the claim `Concentration`). -/
theorem concentration : Concentration := by
  intro a g P p garb y h hs2 ι S u θ heig hθ horth hsum
  have h315 := prop315 a g P p garb y h
  obtain ⟨hP, hp, hp1, hg, -⟩ := h
  have hU := koU_mem_unitaryGroup hP y
  obtain ⟨w, hw⟩ : ∃ w, w = zvec p garb (fun ℓ => 1 + (y ℓ : ℂ) * Complex.I) := ⟨_, rfl⟩
  rw [← hw] at h315
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = mean p y := ⟨_, rfl⟩
  rw [← hμ] at h315 ⊢
  -- `s = √(𝐄[y²])`
  have hsm0 : 0 ≤ secondMoment p y :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (hp ℓ) (sq_nonneg _)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (secondMoment p y) := ⟨_, rfl⟩
  have hs2' : s ^ 2 = secondMoment p y := by rw [hs]; exact Real.sq_sqrt hsm0
  have hs16 : s ≤ 1 / 16 := by
    rw [hs]
    calc Real.sqrt (secondMoment p y) ≤ Real.sqrt ((1 / 16) ^ 2) := Real.sqrt_le_sqrt hs2
      _ = 1 / 16 := Real.sqrt_sq (by norm_num)
  -- `|μ| ≤ s` (Cauchy–Schwarz)
  have hμs : |μ| ≤ s := by
    rw [hs]
    apply Real.abs_le_sqrt
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ℓ => Real.sqrt (p ℓ))
      (fun ℓ => Real.sqrt (p ℓ) * y ℓ)
    have e1 : ∑ ℓ, Real.sqrt (p ℓ) * (Real.sqrt (p ℓ) * y ℓ) = μ := by
      rw [hμ, mean]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp ℓ)]
    have e2 : ∑ ℓ, Real.sqrt (p ℓ) ^ 2 = 1 := by
      rw [← hp1]
      exact Finset.sum_congr rfl fun ℓ _ => Real.sq_sqrt (hp ℓ)
    have e3 : ∑ ℓ, (Real.sqrt (p ℓ) * y ℓ) ^ 2 = secondMoment p y := by
      rw [secondMoment]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [mul_pow, Real.sq_sqrt (hp ℓ)]
    rw [e1, e2, e3, one_mul] at h
    exact h
  -- `‖|1 + iy⟩‖² = 1 + s²` (Fact 3.10)
  have hww : ‖w‖ ^ 2 = 1 + s ^ 2 := by
    have h1 := inner_zvec p garb hp hg (fun ℓ => 1 + (y ℓ : ℂ) * Complex.I)
      (fun ℓ => 1 + (y ℓ : ℂ) * Complex.I)
    beta_reduce at h1
    rw [← hw, inner_self_eq_norm_sq_to_K] at h1
    have hterm : ∀ ℓ, (p ℓ : ℂ) * (conj (1 + (y ℓ : ℂ) * Complex.I) *
        (1 + (y ℓ : ℂ) * Complex.I)) = ((p ℓ + p ℓ * y ℓ ^ 2 : ℝ) : ℂ) := by
      intro ℓ
      simp only [map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination (-(p ℓ : ℂ) * (y ℓ : ℂ) ^ 2) * Complex.I_mul_I
    rw [Finset.sum_congr rfl fun ℓ _ => hterm ℓ, ← Complex.ofReal_sum, Finset.sum_add_distrib,
      hp1] at h1
    have h3 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ((1 + ∑ ℓ, p ℓ * y ℓ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact h1
    rw [Complex.ofReal_injective h3, hs2', secondMoment]
  -- `⟨u_k|1⟩ = ‖u_k‖²` (orthogonality)
  have hin1 : ∀ k ∈ S, ⟪u k, zvec p garb 1⟫_ℂ = ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
    intro k hk
    rw [← hsum, inner_sum, Finset.sum_eq_single k
      (fun j hj hjk => horth k hk j hj (Ne.symm hjk)) (fun h => absurd hk h),
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  -- (*): `((1 − e^{iθ_k})/2) ⟨u_k|1 + iy⟩ = iμ ‖u_k‖²`
  have hstar : ∀ k ∈ S, ((1 - Complex.exp ((θ k : ℂ) * Complex.I)) / 2) * ⟪u k, w⟫_ℂ =
      ((μ : ℂ) * Complex.I) * ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
    intro k hk
    have h := congrArg (fun v => ⟪u k, v⟫_ℂ) h315
    simp only [inner_smul_right, inner_sub_right] at h
    rw [inner_eigen_act hU (heig k hk), hin1 k hk] at h
    linear_combination h
  -- (H1)
  have H1 : 1 ≤ ∑ k ∈ S, ‖⟪u k, w⟫_ℂ‖ := by
    have hre : (⟪zvec p garb 1, w⟫_ℂ).re = 1 := by
      rw [hw, inner_one_zvec p garb hp hg, Complex.re_sum]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.one_re, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re,
        Complex.I_im]
      simp only [mul_zero, sub_zero, mul_one, zero_mul, add_zero]
      rw [← hp1]
    calc (1 : ℝ) = (⟪zvec p garb 1, w⟫_ℂ).re := hre.symm
      _ ≤ ‖⟪zvec p garb 1, w⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖∑ k ∈ S, ⟪u k, w⟫_ℂ‖ := by rw [← hsum, sum_inner]
      _ ≤ ∑ k ∈ S, ‖⟪u k, w⟫_ℂ‖ := norm_sum_le _ _
  -- (H2): Bessel
  have H2 : ∑ k ∈ S.filter (fun k => 0 < ‖u k‖ ^ 2), ‖⟪u k, w⟫_ℂ‖ ^ 2 / ‖u k‖ ^ 2 ≤
      1 + s ^ 2 := by
    let v : S.filter (fun k => 0 < ‖u k‖ ^ 2) → State (a + g) :=
      fun k => ((‖u k.1‖⁻¹ : ℝ) : ℂ) • u k.1
    have hpos : ∀ k : S.filter (fun k => 0 < ‖u k‖ ^ 2), ‖u k.1‖ ≠ 0 := by
      intro k hk
      have := (Finset.mem_filter.1 k.2).2
      rw [hk] at this
      norm_num at this
    have hv : Orthonormal ℂ v := by
      classical
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
        have hn : ‖v i‖ = 1 := by
          simp only [v]
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (hpos i)]
        rw [inner_self_eq_norm_sq_to_K, hn]
        simp
      · rw [ite_eq_right_iff.2 (fun h => absurd h hij)]
        have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp only [v, inner_smul_left, inner_smul_right,
          horth i.1 (Finset.mem_filter.1 i.2).1 j.1 (Finset.mem_filter.1 j.2).1 hne, mul_zero]
    have hB := Orthonormal.sum_inner_products_le (x := w)
      (s := (Finset.univ : Finset (S.filter (fun k => 0 < ‖u k‖ ^ 2)))) hv
    rw [← hww]
    refine le_trans (le_of_eq ?_) hB
    rw [← Finset.sum_coe_sort (S.filter (fun k => 0 < ‖u k‖ ^ 2))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [v, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg (u k.1)))]
    rw [mul_pow, inv_pow, div_eq_inv_mul]
  -- (H3)
  have H3 : ∀ k ∈ S, |Real.sin (θ k / 2)| * ‖⟪u k, w⟫_ℂ‖ = |μ| * ‖u k‖ ^ 2 := by
    intro k hk
    have h := congrArg norm (hstar k hk)
    rw [norm_mul, norm_mul, norm_mul, norm_one_sub_exp_div_two, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_nonneg (sq_nonneg ‖u k‖)] at h
    exact h
  -- (H4)
  have H4 : ∀ k ∈ S, ‖u k‖ ^ 2 = 0 → ‖⟪u k, w⟫_ℂ‖ = 0 := by
    intro k _ hk
    have hu : u k = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hk)
    rw [hu, inner_zero_left, norm_zero]
  -- `∑ ‖u_k‖² = ⟨1|1⟩ = 1`
  have hq1 : ∑ k ∈ S, ‖u k‖ ^ 2 = 1 := by
    have h1 : ∑ k ∈ S, ⟪u k, zvec p garb 1⟫_ℂ = 1 := by
      rw [← sum_inner, hsum, inner_one_zvec p garb hp hg]
      simp only [Pi.one_apply, mul_one]
      exact_mod_cast hp1
    rw [Finset.sum_congr rfl hin1, ← Complex.ofReal_sum] at h1
    exact_mod_cast h1
  exact weights_window S (fun k => ‖u k‖ ^ 2) (fun k => ‖⟪u k, w⟫_ℂ‖) θ μ s
    (fun k _ => sq_nonneg _) hq1 hθ hs16 hμs H1 H2 H3 H4

end

end QCertBench.KODIST
