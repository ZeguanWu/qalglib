import QCertBench.SZEGEDYDETECT.Statement
import QCertBench.MARKOV.Sanity
import QCertBench.SZEGEDYSPEC.Markov
import QCertBench.BACKTRACK.Sanity

/-!
# SZEGEDYDETECT: sanity checks of the statement

Nothing here uses the main theorem. The checks:
* `symmetricHyps_iff`: item MARKOV's `SymmetricHyps` is `DetectHyps` with the promise of Sze04 §7
  ("`G` is either the empty set or `|G| ≥ εn`").
* `detectHyps_family`: the hypotheses hold on the whole parameter range: every nonempty `X`, every
  `δ ∈ (0, 1]` and every `ε ∈ (0, 1]` (`eigGap ≤ 1` always).
* `szegedyGap_of_detectHyps`, `detectHyps_of_szegedyGap`: for a symmetric chain and `0 < δ ≤ 1`,
  `DetectHyps` holds exactly when `P` contracts by `1 − δ` on the orthogonal complement of the uniform
  vector, the form of "eigenvalue gap at least `δ`" that the proof of Lemma 2 uses (R2).
* `exists_walkBox`: for every chain, marked set and encoding, a box for `ν` exists.
* `twoState_marked`, `twoState_empty`: Sze04's setting with two states and one marked state, and
  with no marked state: all hypotheses hold together, with a box.
* `perturbedWalk_differs`: issue SZD-1. On that example, `2C' − I` maps `|1⟩|0⟩` to `−|1⟩|0⟩`,
  where §7's PerturbedWalk ("If `g(i) = 0` apply `(2C − I)`") leaves it unchanged.
-/

namespace QCertBench.SZEGEDYDETECT.Sanity

open scoped InnerProductSpace
open Matrix QCertBench.CIRCUIT
open QCertBench.SZEGEDYSPEC (walkA walkB walkOp proj halfDiscr)
open QCertBench.JORDANROT (refl)

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The hypotheses -/

/-- MARKOV's `SymmetricHyps` is `DetectHyps` together with Sze04 §7's promise on `G`. -/
theorem symmetricHyps_iff {P : Matrix X X ℝ} {δ ε : ℝ} {G : Finset X} :
    MARKOV.SymmetricHyps P δ ε G ↔
      DetectHyps P δ ε ∧ (G.Nonempty → ε ≤ (G.card : ℝ) / (Fintype.card X : ℝ)) :=
  ⟨fun h => ⟨⟨h.stochastic, h.symmetric, h.ergodic, h.δ_pos, h.δ_le, h.ε_pos, h.ε_le⟩, h.mass⟩,
    fun h => ⟨h.1.stochastic, h.1.ergodic, h.1.symmetric, h.1.δ_pos, h.1.δ_le, h.1.ε_pos,
      h.1.ε_le, h.2⟩⟩

/-- `δ ≤ 1` follows from the hypotheses. -/
theorem δ_le_one {P : Matrix X X ℝ} {δ ε : ℝ} (h : DetectHyps P δ ε) : δ ≤ 1 :=
  h.δ_le.trans (MARKOV.eigGap_le_one P)

/-- **The whole parameter range**: for every nonempty `X`, `δ ∈ (0, 1]` and `ε ∈ (0, 1]`, MARKOV's
chain `family` with the uniform distribution (stay with probability `1 − δ`, else jump to a uniform
state) satisfies the hypotheses. -/
theorem detectHyps_family [Nonempty X] {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    DetectHyps (MARKOV.Sanity.family (fun _ : X => 1 / (Fintype.card X : ℝ)) δ) δ ε := by
  have h := MARKOV.Sanity.symmetricHyps_family (X := X) hδ hδ1 (M := Finset.univ)
    Finset.univ_nonempty
  exact ⟨h.stochastic, h.symmetric, h.ergodic, hδ, h.δ_le, hε, hε1⟩

/-! ## The reading of "eigenvalue gap" (R2) -/

/-- Sze04's use of "the eigenvalue gap of `P` is at least `δ`" (proof of Lemma 2): every
eigenvector `a_k ⊥ a` of the symmetric `P` has `|λ_k| ≤ 1 − δ`, that is, `P` contracts by `1 − δ`
on the orthogonal complement of the uniform vector `a`. -/
def SzegedyGap (P : Matrix X X ℝ) (δ : ℝ) : Prop :=
  ∀ f : X → ℝ, ∑ x, f x = 0 → ∑ x, (P *ᵥ f) x ^ 2 ≤ (1 - δ) ^ 2 * ∑ x, f x ^ 2

omit [DecidableEq X] in
lemma card_pos' [Nonempty X] : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos

/-- Column sums of a symmetric chain. -/
lemma col_sum {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (hsym : Pᵀ = P) (y : X) :
    ∑ x, P x y = 1 := by
  have h := (mem_rowStochastic_iff_sum.1 hP).2 y
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hsym, Matrix.transpose_apply, hsym]

lemma uniform_stationary [Nonempty X] {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (hsym : Pᵀ = P) : MARKOV.IsStationary (fun _ : X => 1 / (Fintype.card X : ℝ)) P := by
  have hn := card_pos' (X := X)
  refine ⟨fun _ => by positivity, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · funext y
    simp only [vecMul, dotProduct]
    rw [← Finset.mul_sum, col_sum hP hsym, mul_one]

omit [DecidableEq X] in
lemma uniform_reversible {P : Matrix X X ℝ} (hsym : Pᵀ = P) :
    MARKOV.IsReversible (fun _ : X => 1 / (Fintype.card X : ℝ)) P := by
  intro x y
  rw [← hsym, Matrix.transpose_apply, hsym]

omit [DecidableEq X] in
lemma disc_uniform [Nonempty X] (P : Matrix X X ℝ) :
    MARKOV.disc (fun _ : X => 1 / (Fintype.card X : ℝ)) P = P := by
  have hn := card_pos' (X := X)
  have hs : Real.sqrt (1 / (Fintype.card X : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  ext x y
  rw [MARKOV.disc_apply]
  field_simp

/-- **`DetectHyps` gives Szegedy's form of the gap.** -/
theorem szegedyGap_of_detectHyps [Nonempty X] {P : Matrix X X ℝ} {δ ε : ℝ}
    (h : DetectHyps P δ ε) : SzegedyGap P δ := by
  intro f hf
  have hn := card_pos' (X := X)
  have hπ : ∀ _ : X, (0 : ℝ) < 1 / (Fintype.card X : ℝ) := fun _ => by positivity
  have hf' : ∑ x, Real.sqrt (1 / (Fintype.card X : ℝ)) * f x = 0 := by
    rw [← Finset.mul_sum, hf, mul_zero]
  have := MARKOV.disc_bound hπ (uniform_stationary h.stochastic h.symmetric)
    (uniform_reversible h.symmetric) h.stochastic h.ergodic.1 h.δ_le hf'
  rwa [disc_uniform] at this

/-- An eigenvector for every point of the spectrum of a complex matrix. -/
lemma exists_eigvec {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {z : ℂ}
    (hz : z ∈ spectrum ℂ A) : ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  refine ⟨v, hv0, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hv
  exact hv.symm

/-- A real matrix acts on the real and imaginary parts separately. -/
lemma normSq_mulVec_map {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℂ)
    (x : ι) :
    Complex.normSq ((A.map (algebraMap ℝ ℂ) *ᵥ v) x) =
      (A *ᵥ fun y => (v y).re) x ^ 2 + (A *ᵥ fun y => (v y).im) x ^ 2 := by
  have hre : ((A.map (algebraMap ℝ ℂ) *ᵥ v) x).re = (A *ᵥ fun y => (v y).re) x := by
    simp [mulVec, dotProduct, Complex.re_sum]
  have him : ((A.map (algebraMap ℝ ℂ) *ᵥ v) x).im = (A *ᵥ fun y => (v y).im) x := by
    simp [mulVec, dotProduct, Complex.im_sum]
  rw [Complex.normSq_apply, hre, him]
  ring

/-- **An eigenvalue bound from a real quadratic bound**: if `‖Af‖² ≤ c‖f‖²` for every real `f`
with `S f`, then every eigenvalue `z` of `A` (as a complex matrix) with an eigenvector whose real
and imaginary parts satisfy `S` has `|z|² ≤ c`. -/
lemma normSq_le_of_real_bound {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {c : ℝ}
    {S : (ι → ℝ) → Prop}
    (hA : ∀ f : ι → ℝ, S f → ∑ x, (A *ᵥ f) x ^ 2 ≤ c * ∑ x, f x ^ 2)
    {v : ι → ℂ} (hv0 : v ≠ 0) {z : ℂ} (hv : A.map (algebraMap ℝ ℂ) *ᵥ v = z • v)
    (hre : S fun y => (v y).re) (him : S fun y => (v y).im) : Complex.normSq z ≤ c := by
  have hpos : 0 < ∑ x, Complex.normSq (v x) := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hv0
    exact Finset.sum_pos' (fun y _ => Complex.normSq_nonneg _)
      ⟨x, Finset.mem_univ _, Complex.normSq_pos.2 hx⟩
  have hsplit : ∀ x, Complex.normSq (v x) = (v x).re ^ 2 + (v x).im ^ 2 := fun x => by
    rw [Complex.normSq_apply]; ring
  have h1 : ∑ x, Complex.normSq ((A.map (algebraMap ℝ ℂ) *ᵥ v) x) ≤
      c * ∑ x, Complex.normSq (v x) := by
    simp_rw [normSq_mulVec_map, Finset.sum_add_distrib, hsplit, Finset.sum_add_distrib, mul_add]
    exact add_le_add (hA _ hre) (hA _ him)
  have h2 : ∑ x, Complex.normSq ((A.map (algebraMap ℝ ℂ) *ᵥ v) x) =
      Complex.normSq z * ∑ x, Complex.normSq (v x) := by
    rw [hv, Finset.mul_sum]
    simp [Complex.normSq_mul]
  rw [h2] at h1
  exact le_of_mul_le_mul_right h1 hpos

/-- A symmetric chain whose `P^k` approach the uniform matrix: `|P^k_xy − 1/n| ≤ (1 − δ)^k`. -/
lemma pow_entry_bound [Nonempty X] {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (hsym : Pᵀ = P) {δ : ℝ} (hδ1 : δ ≤ 1) (hgap : SzegedyGap P δ) (k : ℕ)
    (x y : X) : 1 / (Fintype.card X : ℝ) - (1 - δ) ^ k ≤ (P ^ k) x y := by
  have hn := card_pos' (X := X)
  have hone : P *ᵥ (fun _ : X => (1 : ℝ)) = fun _ => 1 := (mem_rowStochastic.1 hP).2
  set f : X → ℝ := fun z => (if z = y then 1 else 0) - 1 / (Fintype.card X : ℝ) with hf
  have hfsum : ∑ z, (1 : ℝ) * f z = 0 := by
    simp only [one_mul, hf, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hr : ∀ g : X → ℝ, ∑ z, (1 : ℝ) * g z = 0 →
      ∑ z, (P *ᵥ g) z ^ 2 ≤ (1 - δ) ^ 2 * ∑ z, g z ^ 2 := fun g hg =>
    hgap g (by simpa using hg)
  have hb := MARKOV.pow_bound hsym hone hr k hfsum
  have hfsq : ∑ z, f z ^ 2 ≤ 1 := by
    have : ∀ z, f z ^ 2 = (if z = y then 1 else 0) - 2 / (Fintype.card X : ℝ) *
        (if z = y then 1 else 0) + (1 / (Fintype.card X : ℝ)) ^ 2 := fun z => by
      simp only [hf]; split_ifs <;> ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have : (Fintype.card X : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 2 = 1 / Fintype.card X := by
      field_simp
    rw [this]
    have h3 : 0 ≤ (Fintype.card X : ℝ)⁻¹ := by positivity
    ring_nf
    linarith
  have hentry : ((P ^ k) *ᵥ f) x = (P ^ k) x y - 1 / (Fintype.card X : ℝ) := by
    have h1 : f = (fun z => if z = y then (1 : ℝ) else 0) - (1 / (Fintype.card X : ℝ)) •
        (fun _ => (1 : ℝ)) := by
      funext z; simp [hf]
    rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, MARKOV.pow_fix hone]
    simp [mulVec, dotProduct]
  have hx : ((P ^ k) *ᵥ f) x ^ 2 ≤ ((1 - δ) ^ k) ^ 2 := by
    calc ((P ^ k) *ᵥ f) x ^ 2 ≤ ∑ z, ((P ^ k) *ᵥ f) z ^ 2 :=
          Finset.single_le_sum (f := fun z => ((P ^ k) *ᵥ f) z ^ 2) (fun z _ => sq_nonneg _)
            (Finset.mem_univ x)
      _ ≤ ((1 - δ) ^ k) ^ 2 * ∑ z, f z ^ 2 := hb
      _ ≤ ((1 - δ) ^ k) ^ 2 * 1 := mul_le_mul_of_nonneg_left hfsq (sq_nonneg _)
      _ = _ := mul_one _
  rw [hentry] at hx
  have hk : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k
  nlinarith [hx, hk]

/-- **Szegedy's form of the gap gives `DetectHyps`**: the chain is ergodic and `δ ≤ eigGap P`. -/
theorem detectHyps_of_szegedyGap [Nonempty X] {P : Matrix X X ℝ} {δ ε : ℝ}
    (hP : P ∈ rowStochastic ℝ X) (hsym : Pᵀ = P) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hgap : SzegedyGap P δ) : DetectHyps P δ ε := by
  have hn := card_pos' (X := X)
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / Fintype.card X by positivity)
    (show 1 - δ < 1 by linarith)
  have hposk : ∀ m, k₀ ≤ m → ∀ x y, 0 < (P ^ m) x y := by
    intro m hm x y
    have h1 := pow_entry_bound hP hsym hδ1 hgap m x y
    have h2 : (1 - δ) ^ m ≤ (1 - δ) ^ k₀ :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hm
    linarith
  have hirr : P.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos (mem_rowStochastic.1 hP).1).2 fun x y =>
      ⟨k₀ + 1, Nat.succ_pos _, hposk _ (Nat.le_succ _) x y⟩
  refine ⟨hP, hsym, ⟨hirr, ?_⟩, hδ, ?_, hε, hε1⟩
  · intro x d hd
    have h1 := hd (k₀ + 1) (hposk _ (by omega) x x)
    have h2 := hd (k₀ + 2) (hposk _ (by omega) x x)
    have : d ∣ 1 := by
      have := (Nat.dvd_add_right h1).1 (show d ∣ (k₀ + 1) + 1 from h2)
      exact this
    exact Nat.dvd_one.1 this
  · rw [MARKOV.eigGap]
    suffices hl : MARKOV.lam P ≤ 1 - δ by linarith
    refine Real.sSup_le ?_ (by linarith)
    rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    obtain ⟨v, hv0, hv⟩ := exists_eigvec hz
    -- the eigenvector is orthogonal to the uniform vector
    have hsumv : ∑ x, v x = 0 := by
      have h1 : ∑ x, (P.map (algebraMap ℝ ℂ) *ᵥ v) x = ∑ y, v y := by
        simp only [mulVec, dotProduct, Matrix.map_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul]
        have : ∑ x, (algebraMap ℝ ℂ) (P x y) = 1 := by
          rw [← map_sum, col_sum hP hsym, map_one]
        rw [this, one_mul]
      rw [hv] at h1
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
      have h2 : (z - 1) * ∑ y, v y = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd (sub_eq_zero.1 h) hz1
      · exact h
    have hre : ∑ x, (v x).re = 0 := by rw [← Complex.re_sum, hsumv, Complex.zero_re]
    have him : ∑ x, (v x).im = 0 := by rw [← Complex.im_sum, hsumv, Complex.zero_im]
    have hns := normSq_le_of_real_bound (S := fun f => ∑ x, f x = 0) (fun f hf => hgap f hf)
      hv0 hv hre him
    show ‖z‖ ≤ 1 - δ
    have h0 : 0 ≤ 1 - δ := by linarith
    have h3 : ‖z‖ ^ 2 ≤ (1 - δ) ^ 2 := by rw [← Complex.normSq_eq_norm_sq]; exact hns
    exact (pow_le_pow_iff_left₀ (norm_nonneg z) h0 two_ne_zero).1 h3

/-! ## The walk and the box -/

section Walk

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι]

/-- A reflection `2C − I` of an orthonormal system is an isometry. -/
theorem norm_refl_proj {u : ι → H} (hu : Orthonormal ℂ u) (x : H) :
    ‖refl (proj u) x‖ = ‖x‖ := by
  rw [SZEGEDYSPEC.refl_proj_eq]
  have hpp : ⟪proj u x, proj u x⟫_ℂ = ⟪x, proj u x⟫_ℂ := by
    rw [SZEGEDYSPEC.inner_proj_left, SZEGEDYSPEC.proj_proj hu]
  have hpx : ⟪proj u x, x⟫_ℂ = ⟪x, proj u x⟫_ℂ := SZEGEDYSPEC.inner_proj_left u x x
  have h : ‖(2 : ℂ) • proj u x - x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hpp, hpx]
    have : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    rw [this]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

end Walk

/-- `P'` is a Markov chain. -/
theorem absorb_stochastic {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (G : Finset X) :
    absorb P G ∈ rowStochastic ℝ X := by
  obtain ⟨h0, h1⟩ := mem_rowStochastic_iff_sum.1 hP
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [absorb, Matrix.of_apply]
    split_ifs
    · norm_num
    · norm_num
    · exact h0 i j
  · simp only [absorb, Matrix.of_apply]
    split_ifs
    · simp
    · exact h1 i

/-- `ν` is an isometry. -/
theorem norm_nu {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (G : Finset X)
    (x : EuclideanSpace ℂ (X × X)) : ‖nu P G x‖ = ‖x‖ := by
  have hP' := absorb_stochastic hP G
  change ‖refl (proj (walkB (absorb P G))) (refl (proj (walkA (absorb P G))) x)‖ = ‖x‖
  rw [norm_refl_proj (SZEGEDYSPEC.orthonormal_walkB hP'),
    norm_refl_proj (SZEGEDYSPEC.orthonormal_walkA hP')]

/-- `ν` as a linear isometry. -/
def nuL {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (G : Finset X) :
    EuclideanSpace ℂ (X × X) →ₗᵢ[ℂ] EuclideanSpace ℂ (X × X) :=
  ⟨(nu P G : EuclideanSpace ℂ (X × X) →ₗ[ℂ] EuclideanSpace ℂ (X × X)), norm_nu hP G⟩

/-- **A box exists**: for every chain, every marked set and every encoding, a unitary acting as `ν`
on the encoded walk register (the identity on unused codes). -/
theorem exists_walkBox {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (G : Finset X) {q : ℕ}
    (enc : X × X ↪ Qubits q) : ∃ U, IsWalkBox P G enc U := by
  obtain ⟨U, hU, hE⟩ := BACKTRACK.Sanity.exists_box_of_isometry enc (nuL hP G)
  exact ⟨U, hU, fun v => hE v⟩

/-- Every walk register has an encoding. -/
theorem exists_enc (X : Type*) [Fintype X] : ∃ q, Nonempty (X × X ↪ Qubits q) :=
  BACKTRACK.Sanity.exists_enc (X × X)

/-! ## Two states, one marked state; and no marked state -/

/-- The two-state chain with every entry `1/2` (MARKOV's `family` at `δ = 1`). -/
def twoState : Matrix (Fin 2) (Fin 2) ℝ :=
  MARKOV.Sanity.family (fun _ : Fin 2 => 1 / (Fintype.card (Fin 2) : ℝ)) 1

lemma twoState_apply (i j : Fin 2) : twoState i j = 1 / 2 := by
  rw [twoState, MARKOV.Sanity.family_apply]
  simp

lemma twoState_hyps : DetectHyps twoState 1 (1 / 2) :=
  detectHyps_family (X := Fin 2) one_pos le_rfl (by norm_num) (by norm_num)

/-- **Two states, one marked**: the hypotheses of Theorem 2 with `|G| ≥ εn` (`n = 2`, `G = {1}`,
`δ = 1`, `ε = 1/2`) hold together, and for every encoding a box for `ν` exists. -/
theorem twoState_marked :
    DetectHyps twoState 1 (1 / 2) ∧
      (1 / 2 : ℝ) * Fintype.card (Fin 2) ≤ (({1} : Finset (Fin 2)).card : ℝ) ∧
      ∀ (q : ℕ) (enc : Fin 2 × Fin 2 ↪ Qubits q), ∃ U, IsWalkBox twoState {1} enc U := by
  refine ⟨twoState_hyps, by norm_num, fun _ enc => exists_walkBox twoState_hyps.stochastic _ enc⟩

/-- **No marked state**: the hypotheses of Theorem 2 with `G = ∅` hold, with a box. -/
theorem twoState_empty :
    DetectHyps twoState 1 (1 / 2) ∧
      ∀ (q : ℕ) (enc : Fin 2 × Fin 2 ↪ Qubits q), ∃ U, IsWalkBox twoState ∅ enc U :=
  ⟨twoState_hyps, fun _ enc => exists_walkBox twoState_hyps.stochastic _ enc⟩

/-- **Issue SZD-1.** For the two-state chain with `G = {1}`, `2C' − I` (the reflection of the walk
of `P'`) maps `|1⟩|0⟩` to `−|1⟩|0⟩`. §7's PerturbedWalk applies `2C − I` only when `g(i) = 0`, so it
leaves `|1⟩|0⟩` (`i = 1 ∈ G`) unchanged: it is not `2C' − I`. -/
theorem perturbedWalk_differs :
    refl (proj (walkA (absorb twoState {1}))) (EuclideanSpace.single ((1 : Fin 2), (0 : Fin 2)) 1)
      = -EuclideanSpace.single ((1 : Fin 2), (0 : Fin 2)) (1 : ℂ) := by
  have hz : proj (walkA (absorb twoState {1}))
      (EuclideanSpace.single ((1 : Fin 2), (0 : Fin 2)) 1) = 0 := by
    rw [SZEGEDYSPEC.proj_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ⟪walkA (absorb twoState {1}) i,
        EuclideanSpace.single ((1 : Fin 2), (0 : Fin 2)) (1 : ℂ)⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_right, SZEGEDYSPEC.walkA_apply]
      fin_cases i <;> simp [absorb]
    rw [this, zero_smul]
  rw [SZEGEDYSPEC.refl_proj_eq, hz, smul_zero, zero_sub]

end

end QCertBench.SZEGEDYDETECT.Sanity
