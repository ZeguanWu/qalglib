import QCertBench.APPROXREFL.Statement
import QCertBench.SZEGEDYSPEC.Main
import QCertBench.MARKOV.Search

/-!
# APPROXREFL: the unique 1-eigenvector of the walk (MNRS p. 9)

For an ergodic chain `P`, reversible with respect to its stationary `π`:
* `statState_mem_inf`: `|π⟩ = ∑_x √π_x |x⟩|p_x⟩ = ∑_y √π_y |p*_y⟩|y⟩` lies in `A ∩ B`;
* `inf_le_span`: every vector of `A ∩ B` is a multiple of `|π⟩`. If `∑_x a_x|x⟩|p_x⟩ = ∑_y b_y|p*_y⟩|y⟩`,
  then `a_x/√π_x = b_y/√π_y` whenever `p_xy > 0` (reversibility); along a path of length `k` the two
  ratio functions agree or swap with the parity of `k` (`parity`); an odd return time (aperiodicity)
  and irreducibility make them constant. This replaces MNRS's appeal to Perron–Frobenius (R9);
* with item SZEGEDYSPEC's `eigOn 1 = A ∩ B`, the 1-eigenvectors of `W(P)` in `A + B` are the
  multiples of `|π⟩` (`eigOn_one_eq`);
* `phaseGap_pos`: if no angle qualified, `D(P)†D(P)` would have the eigenvalue `1` only, hence be
  `I`, and `dim (A ∩ B)` (SZEGEDYSPEC's `SingularForm`) would be `n ≥ 2`.
-/

namespace QCertBench.APPROXREFL

open Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB walkOp spanOf phaseGap halfDiscr IsSingularValue svMult
  discrBlock eigOn)
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ} {π : X → ℝ}

lemma ChainHyps.pos (h : ChainHyps P π) (x : X) : 0 < π x :=
  MARKOV.pi_pos h.stochastic h.ergodic.1 h.stationary x

lemma ChainHyps.entry_nonneg (h : ChainHyps P π) (k : ℕ) (x y : X) : 0 ≤ (P ^ k) x y :=
  (mem_rowStochastic_iff_sum.1 (pow_mem h.stochastic k)).1 x y

lemma ChainHyps.nonempty (h : ChainHyps P π) : Nonempty X :=
  Fintype.card_pos_iff.1 (by have := h.two_le; omega)

/-! ## `|π⟩` -/

lemma statState_apply (P : Matrix X X ℝ) (π : X → ℝ) (a b : X) :
    statState P π (a, b) = (Real.sqrt (π a) : ℂ) * (Real.sqrt (P a b) : ℂ) := by
  simp only [statState]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [SZEGEDYSPEC.walkA_apply, ite_eq_left rfl]
  · intro x _ hx
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [SZEGEDYSPEC.walkA_apply, ite_eq_right (Ne.symm hx), mul_zero]
  · simp

/-- Reversibility: `√π_a √p_ab = √π_b √p_ba`. -/
lemma sqrt_rev (h : ChainHyps P π) (a b : X) :
    Real.sqrt (π a) * Real.sqrt (P a b) = Real.sqrt (π b) * Real.sqrt (P b a) := by
  rw [← Real.sqrt_mul (h.pos a).le, ← Real.sqrt_mul (h.pos b).le, h.reversible a b]

/-- `|π⟩ = ∑_y √π_y |p*_y⟩|y⟩` (MNRS p. 8), for a reversible chain. -/
lemma statState_eq_walkB (h : ChainHyps P π) :
    statState P π = ∑ y, ((Real.sqrt (π y) : ℝ) : ℂ) • walkB P y := by
  ext ⟨a, b⟩
  rw [statState_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single b]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [SZEGEDYSPEC.walkB_apply, ite_eq_left rfl]
    exact_mod_cast sqrt_rev h a b
  · intro y _ hy
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [SZEGEDYSPEC.walkB_apply, ite_eq_right (Ne.symm hy), mul_zero]
  · simp

lemma sum_mem_span {ι : Type} [Fintype ι] (v : ι → EuclideanSpace ℂ (X × X)) (c : ι → ℂ) :
    ∑ i, c i • v i ∈ spanOf v :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma statState_mem_inf (h : ChainHyps P π) :
    statState P π ∈ spanOf (walkA P) ⊓ spanOf (walkB P) := by
  refine ⟨sum_mem_span _ _, ?_⟩
  rw [statState_eq_walkB h]
  exact sum_mem_span _ _

lemma norm_statState (h : ChainHyps P π) : ‖statState P π‖ = 1 := by
  have ho := SZEGEDYSPEC.orthonormal_walkA h.stochastic
  have hi : ⟪statState P π, statState P π⟫_ℂ = 1 := by
    rw [statState, ho.inner_sum]
    have : ∑ x, (starRingEnd ℂ) ((Real.sqrt (π x) : ℝ) : ℂ) * ((Real.sqrt (π x) : ℝ) : ℂ) =
        ((∑ x, π x : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (h.pos x).le]
    rw [this, h.stationary.sum_eq_one, Complex.ofReal_one]
  have h2 : ‖statState P π‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hi]
    simp
  nlinarith [norm_nonneg (statState P π), sq_nonneg (‖statState P π‖ - 1)]

lemma statState_ne_zero (h : ChainHyps P π) : statState P π ≠ 0 := by
  intro h0
  have := norm_statState h
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-! ## `A ∩ B` is the line of `|π⟩` -/

/-- Coordinates of a vector of `A ∩ B`: `a_x √p_xy = b_y √p_yx`. -/
lemma coord_eq {a b : X → ℂ}
    (hab : ∑ x, a x • walkA P x = ∑ y, b y • walkB P y) (x y : X) :
    a x * (Real.sqrt (P x y) : ℂ) = b y * (Real.sqrt (P y x) : ℂ) := by
  have h := congrArg (fun v : EuclideanSpace ℂ (X × X) => v (x, y)) hab
  simp only at h
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x, WithLp.ofLp_sum,
    Finset.sum_apply, Finset.sum_eq_single y] at h
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h
    rwa [SZEGEDYSPEC.walkA_apply, ite_eq_left rfl, SZEGEDYSPEC.walkB_apply, ite_eq_left rfl] at h
  · intro y' _ hy
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [SZEGEDYSPEC.walkB_apply, ite_eq_right (Ne.symm hy), mul_zero]
  · simp
  · intro x' _ hx
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [SZEGEDYSPEC.walkA_apply, ite_eq_right (Ne.symm hx), mul_zero]
  · simp

lemma rev_pos (h : ChainHyps P π) {x y : X} (hxy : 0 < P x y) : 0 < P y x := by
  have h1 := h.reversible x y
  have h2 : 0 < π y * P y x := by rw [← h1]; exact mul_pos (h.pos x) hxy
  exact pos_of_mul_pos_right h2 (h.pos y).le

/-- One step: if `p_xy > 0`, then `a_x/√π_x = b_y/√π_y`. -/
lemma ratio_step (h : ChainHyps P π) {a b : X → ℂ}
    (hab : ∑ x, a x • walkA P x = ∑ y, b y • walkB P y) {x y : X} (hxy : 0 < P x y) :
    a x / (Real.sqrt (π x) : ℂ) = b y / (Real.sqrt (π y) : ℂ) := by
  have hc := coord_eq hab x y
  have hpx : (Real.sqrt (π x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (h.pos x)).ne'
  have hpy : (Real.sqrt (π y) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (h.pos y)).ne'
  have hpxy : (Real.sqrt (P x y) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hxy).ne'
  have hr : (Real.sqrt (π x) : ℂ) * (Real.sqrt (P x y) : ℂ) =
      (Real.sqrt (π y) : ℂ) * (Real.sqrt (P y x) : ℂ) := by exact_mod_cast sqrt_rev h x y
  have hpyx : (Real.sqrt (P y x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (rev_pos h hxy)).ne'
  rw [div_eq_div_iff hpx hpy]
  have e1 : a x * (Real.sqrt (π y) : ℂ) * (Real.sqrt (P y x) : ℂ) =
      b y * (Real.sqrt (π x) : ℂ) * (Real.sqrt (P y x) : ℂ) := by
    linear_combination (Real.sqrt (π x) : ℂ) * hc - a x * hr
  exact mul_right_cancel₀ hpyx e1

lemma exists_step {k : ℕ} (h : ChainHyps P π) {x y : X} (hk : 0 < (P ^ (k + 1)) x y) :
    ∃ z, 0 < (P ^ k) x z ∧ 0 < P z y := by
  rw [pow_succ, Matrix.mul_apply] at hk
  by_contra hcon
  push_neg at hcon
  have : ∑ z, (P ^ k) x z * P z y ≤ 0 := by
    refine Finset.sum_nonpos fun z _ => ?_
    by_cases hz : 0 < (P ^ k) x z
    · exact mul_nonpos_of_nonneg_of_nonpos (h.entry_nonneg k x z) (by
        have := hcon z hz
        have h0 : 0 ≤ P z y := by simpa using h.entry_nonneg 1 z y
        linarith)
    · have h0 : (P ^ k) x z = 0 := le_antisymm (not_lt.1 hz) (h.entry_nonneg k x z)
      rw [h0, zero_mul]
  linarith

/-- **Parity**: along a path of length `k`, `f = a/√π` and `g = b/√π` agree (`k` even) or swap
(`k` odd). -/
lemma parity (h : ChainHyps P π) {a b : X → ℂ}
    (hab : ∑ x, a x • walkA P x = ∑ y, b y • walkB P y) :
    ∀ (k : ℕ) (x y : X), 0 < (P ^ k) x y →
      (a x / (Real.sqrt (π x) : ℂ) =
          if Even k then a y / (Real.sqrt (π y) : ℂ) else b y / (Real.sqrt (π y) : ℂ)) ∧
      (b x / (Real.sqrt (π x) : ℂ) =
          if Even k then b y / (Real.sqrt (π y) : ℂ) else a y / (Real.sqrt (π y) : ℂ))
  | 0, x, y, hk => by
    rw [pow_zero, Matrix.one_apply] at hk
    have hxy : x = y := by
      by_contra hne
      rw [ite_eq_right hne] at hk
      exact lt_irrefl _ hk
    subst hxy
    simp
  | k + 1, x, y, hk => by
    obtain ⟨z, hxz, hzy⟩ := exists_step h hk
    obtain ⟨ih1, ih2⟩ := parity h hab k x z hxz
    have e1 := ratio_step h hab hzy
    have e2 := ratio_step h hab (rev_pos h hzy)
    by_cases hev : Even k
    · have hodd : ¬Even (k + 1) := Nat.even_add_one.not.2 (not_not.2 hev)
      rw [ite_eq_left hev] at ih1 ih2
      rw [ite_eq_right hodd, ite_eq_right hodd, ih1, ih2]
      exact ⟨e1, e2.symm⟩
    · have hev' : Even (k + 1) := Nat.even_add_one.2 hev
      rw [ite_eq_right hev] at ih1 ih2
      rw [ite_eq_left hev', ite_eq_left hev', ih1, ih2]
      exact ⟨e2.symm, e1⟩

/-- **`A ∩ B` is the line of `|π⟩`** (MNRS p. 9, proved here without Perron–Frobenius, R9). -/
theorem inf_le_span (h : ChainHyps P π) :
    spanOf (walkA P) ⊓ spanOf (walkB P) ≤ Submodule.span ℂ {statState P π} := by
  intro v ⟨hA, hB⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hA
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hB
  have hab : ∑ x, a x • walkA P x = ∑ y, b y • walkB P y := ha.trans hb.symm
  haveI := h.nonempty
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => by simpa using h.entry_nonneg 1 i j
  -- an odd return time at `x₀`
  obtain ⟨k₀, hk₀, hodd⟩ : ∃ k, 0 < (P ^ k) x₀ x₀ ∧ ¬Even k := by
    by_contra hcon
    push_neg at hcon
    have h2 := h.ergodic.2 x₀ 2 fun k hk => even_iff_two_dvd.1 (hcon k hk)
    omega
  have hc := (parity h hab k₀ x₀ x₀ hk₀).1
  rw [ite_eq_right hodd] at hc
  -- the common value
  set c := a x₀ / (Real.sqrt (π x₀) : ℂ) with hcdef
  have hall : ∀ y, a y = c * (Real.sqrt (π y) : ℂ) := by
    intro y
    obtain ⟨k, -, hk⟩ := ((Matrix.isIrreducible_iff_exists_pow_pos hP0).1 h.ergodic.1) x₀ y
    obtain ⟨p1, p2⟩ := parity h hab k x₀ y hk
    have hpy : (Real.sqrt (π y) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (h.pos y)).ne'
    have hfy : a y / (Real.sqrt (π y) : ℂ) = c := by
      by_cases hev : Even k
      · rw [ite_eq_left hev] at p1
        exact p1.symm
      · rw [ite_eq_right hev] at p2
        rw [← p2, ← hc]
    rw [div_eq_iff hpy] at hfy
    exact hfy
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  rw [← ha, statState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul, hall y]

/-- **The 1-eigenvectors of `W(P)` in `A + B` are the multiples of `|π⟩`.** -/
theorem eigOn_one_eq (h : ChainHyps P π) :
    eigOn (walkA P) (walkB P) 1 = Submodule.span ℂ {statState P π} := by
  rw [SZEGEDYSPEC.eigOn_one (SZEGEDYSPEC.orthonormal_walkA h.stochastic)
    (SZEGEDYSPEC.orthonormal_walkB h.stochastic)]
  refine le_antisymm (inf_le_span h) ?_
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact statState_mem_inf h

/-- `W(P)|π⟩ = |π⟩`. -/
theorem mu_statState (h : ChainHyps P π) :
    SZEGEDYDETECT.mu P (statState P π) = statState P π := by
  have hm : statState P π ∈ eigOn (walkA P) (walkB P) 1 := by
    rw [SZEGEDYSPEC.eigOn_one (SZEGEDYSPEC.orthonormal_walkA h.stochastic)
      (SZEGEDYSPEC.orthonormal_walkB h.stochastic)]
    exact statState_mem_inf h
  have h1 := Module.End.mem_eigenspace_iff.1 hm.1
  rw [one_smul] at h1
  exact h1

/-! ## The phase gap -/

/-- `dim (A ∩ B) = 1`. -/
lemma finrank_inf (h : ChainHyps P π) :
    Module.finrank ℂ (spanOf (walkA P) ⊓ spanOf (walkB P) : Submodule ℂ _) = 1 := by
  have he : spanOf (walkA P) ⊓ spanOf (walkB P) = Submodule.span ℂ {statState P π} := by
    refine le_antisymm (inf_le_span h) ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact statState_mem_inf h
  rw [he, finrank_span_singleton (statState_ne_zero h)]

/-- The multiplicity of the singular value `1` of `D(P)` is `1`. -/
lemma svMult_one (h : ChainHyps P π) : svMult (halfDiscr P) 1 = 1 := by
  have hv := SZEGEDYSPEC.orthonormal_walkA h.stochastic
  have hw := SZEGEDYSPEC.orthonormal_walkB h.stochastic
  have hs := (SZEGEDYSPEC.singularForm hv hw).2.1
  rw [SZEGEDYSPEC.discrBlock_walk h.stochastic, finrank_inf h] at hs
  exact hs.symm

/-- `D(P)†D(P)` has an eigenvalue other than `1`. -/
lemma exists_eigenvalue_ne_one (h : ChainHyps P π) :
    ∃ i, (isHermitian_conjTranspose_mul_self (halfDiscr P)).eigenvalues i ≠ 1 := by
  by_contra hcon
  push_neg at hcon
  set hA := isHermitian_conjTranspose_mul_self (halfDiscr P)
  have hI : (halfDiscr P)ᴴ * halfDiscr P = 1 := by
    rw [hA.spectral_theorem]
    have hd : diagonal (RCLike.ofReal ∘ hA.eigenvalues) = (1 : Matrix X X ℂ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [hcon i]
    rw [hd, map_one]
  have hs := svMult_one h
  rw [svMult, hI, Matrix.toLin'_one] at hs
  have htop : Module.End.eigenspace (LinearMap.id : (X → ℂ) →ₗ[ℂ] X → ℂ) (((1 : ℝ) : ℂ) ^ 2) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [Module.End.mem_eigenspace_iff]
    simp
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hs
  have := h.two_le
  omega

/-- A singular value of `D(P)` below `1`. -/
lemma exists_singular_lt_one (h : ChainHyps P π) :
    ∃ σ, IsSingularValue (halfDiscr P) σ ∧ σ < 1 := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_ne_one h
  set hA := isHermitian_conjTranspose_mul_self (halfDiscr P)
  have hμ : 0 ≤ hA.eigenvalues i := (posSemidef_conjTranspose_mul_self (halfDiscr P)).eigenvalues_nonneg i
  set σ := Real.sqrt (hA.eigenvalues i)
  have hσ2 : ((σ : ℂ)) ^ 2 = (hA.eigenvalues i : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hμ]
  have hsv : IsSingularValue (halfDiscr P) σ := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [hσ2]
    have hb := hA.mulVec_eigenvectorBasis i
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⇑(hA.eigenvectorBasis i)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hb]
      rfl
    · intro h0
      have hn := (hA.eigenvectorBasis.orthonormal).1 i
      have : hA.eigenvectorBasis i = 0 := by
        ext j
        exact congrFun h0 j
      rw [this, norm_zero] at hn
      exact zero_ne_one hn
  have hle := SZEGEDYSPEC.singular_le_one h.stochastic hsv
  refine ⟨σ, hsv, lt_of_le_of_ne hle fun h1 => hi ?_⟩
  have := Real.sq_sqrt hμ
  rw [← this]
  change σ ^ 2 = 1
  rw [h1, one_pow]

/-- The set of angles in the definition of `Δ(P)`. -/
abbrev angles (P : Matrix X X ℝ) : Set ℝ :=
  {θ : ℝ | θ ∈ Set.Ioc 0 (Real.pi / 2) ∧ IsSingularValue (halfDiscr P) (Real.cos θ)}

lemma angles_nonempty (h : ChainHyps P π) : (angles P).Nonempty := by
  obtain ⟨σ, hsv, hlt⟩ := exists_singular_lt_one h
  refine ⟨Real.arccos σ, ⟨Real.arccos_pos.2 hlt, Real.arccos_le_pi_div_two.2 hsv.1⟩, ?_⟩
  rw [Real.cos_arccos (by linarith [hsv.1]) hlt.le]
  exact hsv

lemma angles_finite (P : Matrix X X ℝ) : (angles P).Finite := by
  set E := {μ : ℂ | Module.End.HasEigenvalue (Matrix.toLin' ((halfDiscr P)ᴴ * halfDiscr P)) μ}
  have hE : E.Finite := Module.End.finite_hasEigenvalue _
  have hT : {σ : ℝ | IsSingularValue (halfDiscr P) σ} ⊆ (fun μ : ℂ => Real.sqrt μ.re) '' E := by
    intro σ hσ
    refine ⟨(σ : ℂ) ^ 2, hσ.2, ?_⟩
    simp only
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hσ.1]
  have hTf := (hE.image _).subset hT
  refine (hTf.image Real.arccos).subset ?_
  intro θ ⟨⟨h0, h1⟩, hs⟩
  refine ⟨Real.cos θ, hs, ?_⟩
  exact Real.arccos_cos h0.le (by linarith [Real.pi_pos])

/-- **`0 < Δ(P) ≤ π`.** -/
theorem phaseGap_pos_le (h : ChainHyps P π) : 0 < phaseGap P ∧ phaseGap P ≤ Real.pi := by
  have hmem := (angles_nonempty h).csInf_mem (angles_finite P)
  have hS : phaseGap P = 2 * sInf (angles P) := rfl
  rw [hS]
  obtain ⟨⟨h0, h1⟩, -⟩ := hmem
  constructor <;> linarith

end

end QCertBench.APPROXREFL
