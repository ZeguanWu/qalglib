import QCertBench.APPROXREFL.Ergodic
import QCertBench.SZEGEDYDETECT.Sanity

/-!
# APPROXREFL: eigenvectors of the walk

For a linear isometry `L` of a finite-dimensional complex inner product space (the walk `W(P)`):
* `maxGen_le_eigen`: generalized eigenvectors are eigenvectors (if `(L − μ)²x = 0`, then
  `u = (L − μ)x` has `‖u‖² = ⟨u, Lx⟩ − μ⟨u, x⟩ = 0`, since `⟨u, Lx⟩ = μ⟨u, x⟩` by isometry);
* `inner_eq_zero_of_ne`: eigenvectors for different eigenvalues are orthogonal;
* `exists_decomp`: every vector is a finite sum of eigenvectors (Mathlib's generalized eigenspaces
  span, over `ℂ`).
For the walk (`walk_decomp`): a vector of `A + B` orthogonal to `|π⟩` is a sum of pairwise
orthogonal eigenvectors whose eigenvalues are `e^{iφ}` with `Δ(P) ≤ φ ≤ 2π − Δ(P)` (MNRS p. 10,
"a linear combination of eigenvectors of `W(P)` whose eigenvalues are of the form `e^{±2iθ}`"): its
component for the eigenvalue `1` is orthogonal to it, because the 1-eigenvectors of `W(P)` are the
multiples of `|π⟩` plus vectors of `(A + B)^⊥`.
-/

namespace QCertBench.APPROXREFL

open Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB walkOp spanOf phaseGap eigOn)
open scoped InnerProductSpace

noncomputable section

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L : E →ₗᵢ[ℂ] E)

lemma norm_eigval {x : E} {μ : ℂ} (hx : L x = μ • x) (h0 : x ≠ 0) : ‖μ‖ = 1 := by
  have h := L.norm_map x
  rw [hx, norm_smul] at h
  have hn : 0 < ‖x‖ := norm_pos_iff.2 h0
  nlinarith

lemma conj_mul_self {μ : ℂ} (hμ : ‖μ‖ = 1) : (starRingEnd ℂ) μ * μ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]
  simp

/-- `L u = μ u` and `L` an isometry give `⟨u, Lx⟩ = μ⟨u, x⟩`. -/
lemma inner_eigvec_map {u x : E} {μ : ℂ} (hu : L u = μ • u) (hμ : ‖μ‖ = 1) :
    ⟪u, L x⟫_ℂ = μ * ⟪u, x⟫_ℂ := by
  have h := L.inner_map_map u x
  rw [hu, inner_smul_left] at h
  rw [← h, ← mul_assoc, mul_comm μ, conj_mul_self hμ, one_mul]

/-- The key step: `(L − μ)²x = 0` implies `(L − μ)x = 0`. -/
lemma sq_ker {x : E} {μ : ℂ} (h : L (L x - μ • x) - μ • (L x - μ • x) = 0) :
    L x - μ • x = 0 := by
  set u := L x - μ • x with hudef
  have hu : L u = μ • u := sub_eq_zero.1 h
  by_contra hne
  have hμ := norm_eigval L hu hne
  have hin : ⟪u, u⟫_ℂ = 0 := by
    conv_lhs => rw [hudef]
    rw [inner_sub_right, inner_smul_right, inner_eigvec_map L hu hμ, ← hudef, sub_self]
  exact hne (inner_self_eq_zero.1 hin)

/-- **Generalized eigenvectors of an isometry are eigenvectors.** -/
theorem maxGen_le_eigen (μ : ℂ) :
    Module.End.maxGenEigenspace (L.toLinearMap : Module.End ℂ E) μ ≤
      Module.End.eigenspace (L.toLinearMap : Module.End ℂ E) μ := by
  set T := (L.toLinearMap : Module.End ℂ E) - μ • (1 : Module.End ℂ E) with hT
  have hTx : ∀ x, T x = L x - μ • x := fun x => by simp [hT]
  have key : ∀ (k : ℕ) (x : E), (T ^ (k + 1)) x = 0 → T x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have h1 : (T ^ (k + 1)) (T x) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hx
      have h2 := ih (T x) h1
      rw [hTx, hTx] at h2
      rw [hTx]
      exact sq_ker L h2
  intro x hx
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ μ x).1 hx
  rw [Module.End.mem_eigenspace_iff]
  cases k with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hk
    rw [hk, map_zero, smul_zero]
  | succ k =>
    have := key k x hk
    rw [hTx] at this
    exact sub_eq_zero.1 this

/-- Eigenvectors of an isometry for different eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_ne {x y : E} {μ ν : ℂ} (hx : L x = μ • x) (hy : L y = ν • y)
    (hne : μ ≠ ν) : ⟪x, y⟫_ℂ = 0 := by
  by_cases hy0 : y = 0
  · rw [hy0, inner_zero_right]
  have hν := norm_eigval L hy hy0
  have h := L.inner_map_map x y
  rw [hx, hy, inner_smul_left, inner_smul_right] at h
  by_contra hxy
  have h2 : (starRingEnd ℂ) μ * ν = 1 := by
    have h' : ((starRingEnd ℂ) μ * ν) * ⟪x, y⟫_ℂ = 1 * ⟪x, y⟫_ℂ := by
      rw [mul_assoc, one_mul]
      exact h
    exact mul_right_cancel₀ hxy h'
  apply hne
  have h3 : (starRingEnd ℂ) ν * ν = 1 := conj_mul_self hν
  have h4 : (starRingEnd ℂ) μ = (starRingEnd ℂ) ν := by
    have hν0 : ν ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hν
      exact zero_ne_one hν
    exact mul_right_cancel₀ hν0 (h2.trans h3.symm)
  exact (starRingEnd ℂ).injective h4

variable [FiniteDimensional ℂ E]

/-- **Every vector is a finite sum of eigenvectors of the isometry.** -/
theorem exists_decomp (v : E) :
    ∃ f : ℂ →₀ E, (∀ z, L (f z) = z • f z) ∧ (f.sum fun _ x => x) = v := by
  have htop := Module.End.iSup_maxGenEigenspace_eq_top (L.toLinearMap : Module.End ℂ E)
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace (L.toLinearMap : Module.End ℂ E) μ := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1 hv
  refine ⟨f, fun z => ?_, hsum⟩
  have := Module.End.mem_eigenspace_iff.1 (maxGen_le_eigen L z (hf z))
  exact this

end Isometry

/-! ## The walk -/

variable {X : Type} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ} {π : X → ℝ}

lemma norm_walk (hP : P ∈ rowStochastic ℝ X) (x : EuclideanSpace ℂ (X × X)) :
    ‖SZEGEDYDETECT.mu P x‖ = ‖x‖ := by
  change ‖JORDANROT.refl (SZEGEDYSPEC.proj (walkB P)) (JORDANROT.refl (SZEGEDYSPEC.proj (walkA P)) x)‖
    = ‖x‖
  rw [SZEGEDYDETECT.Sanity.norm_refl_proj (SZEGEDYSPEC.orthonormal_walkB hP),
    SZEGEDYDETECT.Sanity.norm_refl_proj (SZEGEDYSPEC.orthonormal_walkA hP)]

/-- `W(P)` as a linear isometry. -/
def walkL (hP : P ∈ rowStochastic ℝ X) :
    EuclideanSpace ℂ (X × X) →ₗᵢ[ℂ] EuclideanSpace ℂ (X × X) :=
  ⟨(SZEGEDYDETECT.mu P : EuclideanSpace ℂ (X × X) →ₗ[ℂ] EuclideanSpace ℂ (X × X)), norm_walk hP⟩

@[simp] lemma walkL_apply (hP : P ∈ rowStochastic ℝ X) (x : EuclideanSpace ℂ (X × X)) :
    walkL hP x = SZEGEDYDETECT.mu P x := rfl

/-- A 1-eigenvector of `W(P)` is orthogonal to every vector of `A + B` orthogonal to `|π⟩`. -/
lemma inner_fixed_eq_zero (h : ChainHyps P π) {e v : EuclideanSpace ℂ (X × X)}
    (he : SZEGEDYDETECT.mu P e = e) (hv : v ∈ spanOf (walkA P) ⊔ spanOf (walkB P))
    (hvπ : ⟪statState P π, v⟫_ℂ = 0) : ⟪e, v⟫_ℂ = 0 := by
  set K := spanOf (walkA P) ⊔ spanOf (walkB P)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) e
  -- `W` is the identity on `K^⊥`, the idle subspace
  have hb' : b ∈ (spanOf (walkA P))ᗮ ⊓ (spanOf (walkB P))ᗮ := by
    rw [Submodule.inf_orthogonal]
    exact hb
  have hv5 := SZEGEDYSPEC.section5 (SZEGEDYSPEC.orthonormal_walkA h.stochastic)
    (SZEGEDYSPEC.orthonormal_walkB h.stochastic)
  have hWb : SZEGEDYDETECT.mu P b = b := hv5.2.2.2.2.2.2.2.2.1 b hb'
  have hWa : SZEGEDYDETECT.mu P a = a := by
    have h1 := he
    rw [hab, map_add, hWb] at h1
    exact add_right_cancel h1
  have haE : a ∈ eigOn (walkA P) (walkB P) 1 := by
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, ha⟩
    rw [one_smul]
    exact hWa
  rw [eigOn_one_eq h, Submodule.mem_span_singleton] at haE
  obtain ⟨c, hc⟩ := haE
  rw [hab, inner_add_left, ← hc, inner_smul_left, hvπ, mul_zero, zero_add]
  exact Submodule.inner_left_of_mem_orthogonal hv hb

/-- **The eigen-decomposition of a vector of `A + B` orthogonal to `|π⟩`**: a finite sum of
pairwise orthogonal eigenvectors `u_z` of `W(P)`, `W(P)u_z = z u_z`, and every `z` with `u_z ≠ 0`
is `e^{iφ}` with `Δ(P) ≤ φ ≤ 2π − Δ(P)`. -/
theorem walk_decomp (h : ChainHyps P π) {v : EuclideanSpace ℂ (X × X)}
    (hv : v ∈ spanOf (walkA P) ⊔ spanOf (walkB P)) (hvπ : ⟪statState P π, v⟫_ℂ = 0) :
    ∃ (s : Finset ℂ) (u : ℂ → EuclideanSpace ℂ (X × X)),
      v = ∑ z ∈ s, u z ∧ (∀ z, SZEGEDYDETECT.mu P (u z) = z • u z) ∧
      (∀ z ∈ s, ∀ z' ∈ s, z ≠ z' → ⟪u z, u z'⟫_ℂ = 0) ∧
      (∀ z ∈ s, u z ≠ 0 →
        ∃ φ ∈ Set.Icc (phaseGap P) (2 * Real.pi - phaseGap P),
          z = Complex.exp ((φ : ℂ) * Complex.I)) := by
  obtain ⟨f, hf, hsum⟩ := exists_decomp (walkL h.stochastic) v
  have hf' : ∀ z, SZEGEDYDETECT.mu P (f z) = z • f z := fun z => hf z
  have horth : ∀ z ∈ f.support, ∀ z' ∈ f.support, z ≠ z' → ⟪f z, f z'⟫_ℂ = 0 :=
    fun z _ z' _ hne => inner_eq_zero_of_ne (walkL h.stochastic) (hf z) (hf z') hne
  have hv' : v = ∑ z ∈ f.support, f z := hsum.symm
  -- the component for the eigenvalue `1` is zero
  have h1 : f 1 = 0 := by
    by_cases hs : (1 : ℂ) ∈ f.support
    · have hfix : SZEGEDYDETECT.mu P (f 1) = f 1 := by rw [hf' 1, one_smul]
      have h0 := inner_fixed_eq_zero h hfix hv hvπ
      rw [hv', inner_sum, Finset.sum_eq_single (1 : ℂ)] at h0
      · exact inner_self_eq_zero.1 h0
      · intro z hz hz1
        exact horth 1 hs z hz (Ne.symm hz1)
      · intro hn
        exact absurd hs hn
    · exact Finsupp.notMem_support_iff.1 hs
  refine ⟨f.support, f, hv', hf', horth, fun z hz hne => ?_⟩
  have hz1 : z ≠ 1 := by
    rintro rfl
    exact hne h1
  have hev : Module.End.HasEigenvalue
      ((walkOp (walkA P) (walkB P) : _ →L[ℂ] _) : EuclideanSpace ℂ (X × X) →ₗ[ℂ] _) z :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hf' z), hne⟩
  exact (SZEGEDYSPEC.markovWalk X P h.stochastic).2.2.2.2 z hev hz1

end

end QCertBench.APPROXREFL
