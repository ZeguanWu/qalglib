import QCertBench.SHADOWS.Statement
import QCertBench.DENSITY.Basic

/-!
# SHADOWS: the general framework (HKP Supplementary (S1)–(S7), Lemma 1)

For a finite ensemble `(U, w)`:
* `chan U w` is linear, trace preserving, commutes with `ᴴ`, and is self-adjoint for
  `(A, B) ↦ tr(AB)`; it depends only on the measured diagonals `⟨b|U_i X U_i†|b⟩`.
* Tomographic completeness makes it injective (a local derivation of HKP's "Tomographic completeness
  ensures that `M` … has a unique inverse"), hence bijective; conversely an injective channel is
  tomographically complete.
* With a bijective channel, `chanInv` is its linear inverse, the shadows have unit trace and mean `ρ`,
  `tr(O ρ̂) = ⟨b|U_i M⁻¹(O) U_i†|b⟩`, and `𝔼[ô] = tr(Oρ)` (S5).
* Lemma 1: `Var[ô] ≤ ‖O − tr(O)/2^n I‖²_shadow`, by HKP's proof (S8)–(S10).
-/

namespace QCertBench.SHADOWS

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI
open scoped ComplexOrder

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] (U : ι → Op n) (w : ι → ℝ)

/-! ## Unitaries -/

lemma unitary_mul_conj {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) : V * Vᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).1 hV

lemma unitary_conj_mul {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) : Vᴴ * V = 1 := by
  rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').1 hV

lemma sum_diag_conj {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) (X : Op n) :
    ∑ b, (V * X * Vᴴ) b b = X.trace := by
  show (V * X * Vᴴ).trace = X.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conj_mul hV, Matrix.one_mul]

lemma star_diag_conj (V X : Op n) (b : Qubits n) :
    star ((V * X * Vᴴ) b b) = (V * Xᴴ * Vᴴ) b b := by
  have h : (V * X * Vᴴ)ᴴ = V * Xᴴ * Vᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← h, conjTranspose_apply]

lemma trace_one_op : (1 : Op n).trace = 2 ^ n := by
  rw [Matrix.trace_one]; simp

/-! ## Linearity of the channel -/

lemma chan_add (X Y : Op n) : chan U w (X + Y) = chan U w X + chan U w Y := by
  simp only [chan, Matrix.add_mul, Matrix.add_apply, mul_add, add_smul,
    Finset.sum_add_distrib]

lemma chan_smul (c : ℂ) (X : Op n) : chan U w (c • X) = c • chan U w X := by
  simp only [chan, Finset.smul_sum, smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; ring

/-- The channel as a linear map. -/
def chanL : Op n →ₗ[ℂ] Op n where
  toFun := chan U w
  map_add' := chan_add U w
  map_smul' := chan_smul U w

lemma chanL_apply (X : Op n) : chanL U w X = chan U w X := rfl

lemma chan_zero : chan U w 0 = 0 := (chanL U w).map_zero

lemma chan_sub (X Y : Op n) : chan U w (X - Y) = chan U w X - chan U w Y :=
  (chanL U w).map_sub X Y

lemma chan_sum {κ : Type*} (s : Finset κ) (X : κ → Op n) :
    chan U w (∑ k ∈ s, X k) = ∑ k ∈ s, chan U w (X k) :=
  map_sum (chanL U w) X s

/-! ## The channel depends only on the measured diagonals -/

lemma chan_congr {X Y : Op n} (h : ∀ i b, (U i * X * (U i)ᴴ) b b = (U i * Y * (U i)ᴴ) b b) :
    chan U w X = chan U w Y := by
  unfold chan
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by rw [h i b]

/-- An injective channel makes the ensemble tomographically complete. -/
lemma tomoComplete_of_injective (h : Function.Injective (chan U w)) : TomoComplete U := by
  intro σ ρ _ _ hne
  by_contra hall
  push Not at hall
  exact hne (h (chan_congr U w hall))

/-! ## Snapshots -/

omit [Fintype ι] in
lemma trace_mul_snap (A : Op n) (i : ι) (b : Qubits n) :
    (A * snap U i b).trace = (U i * A * (U i)ᴴ) b b := by
  rw [show A * snap U i b = (A * (U i)ᴴ) * (proj b * U i) by simp only [snap, Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show proj b * U i * (A * (U i)ᴴ) = proj b * (U i * A * (U i)ᴴ) by
      simp only [Matrix.mul_assoc],
    proj, trace_single_mul']

omit [Fintype ι] in
lemma trace_snap (hU : ∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) (i : ι) (b : Qubits n) :
    (snap U i b).trace = 1 := by
  have h := trace_mul_snap U (1 : Op n) i b
  rw [Matrix.one_mul, Matrix.mul_one, unitary_mul_conj (hU i), Matrix.one_apply_eq] at h
  exact h

omit [Fintype ι] in
lemma snap_conjTranspose (i : ι) (b : Qubits n) : (snap U i b)ᴴ = snap U i b := by
  simp [snap, proj, conjTranspose_mul, Matrix.mul_assoc]

/-- `tr(A M(X)) = 𝔼_i ∑_b ⟨b|U_i X U_i†|b⟩⟨b|U_i A U_i†|b⟩`. -/
lemma trace_mul_chan (A X : Op n) :
    (A * chan U w X).trace =
      ∑ i, ∑ b, (w i : ℂ) * (U i * X * (U i)ᴴ) b b * (U i * A * (U i)ᴴ) b b := by
  simp only [chan, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    trace_mul_snap, smul_eq_mul]

/-- Self-adjointness: `tr(A M(B)) = tr(B M(A))`. -/
lemma trace_mul_chan_comm (A B : Op n) :
    (A * chan U w B).trace = (B * chan U w A).trace := by
  rw [trace_mul_chan, trace_mul_chan]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

/-- `M` is trace preserving. -/
lemma trace_chan (hE : IsEnsemble U w) (X : Op n) : (chan U w X).trace = X.trace := by
  have h := trace_mul_chan U w 1 X
  rw [Matrix.one_mul] at h
  rw [h]
  have h1 : ∀ i, ∑ b, (w i : ℂ) * (U i * X * (U i)ᴴ) b b * (U i * 1 * (U i)ᴴ) b b =
      (w i : ℂ) * X.trace := by
    intro i
    rw [Matrix.mul_one, unitary_mul_conj (hE.1 i)]
    simp only [Matrix.one_apply_eq, mul_one]
    rw [← Finset.mul_sum, sum_diag_conj (hE.1 i)]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, ← Complex.ofReal_sum, hE.2.2,
    Complex.ofReal_one, one_mul]

/-- `M(X)ᴴ = M(Xᴴ)`. -/
lemma chan_conjTranspose (X : Op n) : (chan U w X)ᴴ = chan U w Xᴴ := by
  simp only [chan, conjTranspose_sum, conjTranspose_smul, snap_conjTranspose, star_mul',
    star_diag_conj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show star (w i : ℂ) = w i from Complex.conj_ofReal _]

/-! ## Tomographic completeness gives an invertible channel -/

lemma diag_eq_zero_of_chan_eq_zero (hw : ∀ i, 0 < w i) {X : Op n} (h : chan U w X = 0) (i : ι)
    (b : Qubits n) : (U i * X * (U i)ᴴ) b b = 0 := by
  have h0 := trace_mul_chan U w Xᴴ X
  rw [h, Matrix.mul_zero, Matrix.trace_zero] at h0
  have hre := congrArg Complex.re h0
  have hterm : ∀ i b, ((w i : ℂ) * (U i * X * (U i)ᴴ) b b * (U i * Xᴴ * (U i)ᴴ) b b).re =
      w i * Complex.normSq ((U i * X * (U i)ᴴ) b b) := by
    intro i b
    rw [← star_diag_conj, Complex.star_def, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  simp only [Complex.zero_re, Complex.re_sum, hterm] at hre
  have hnn : ∀ i, 0 ≤ ∑ b, w i * Complex.normSq ((U i * X * (U i)ᴴ) b b) := fun i =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hw i).le (Complex.normSq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hre.symm i (Finset.mem_univ i)
  have hib := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_nonneg (hw i).le (Complex.normSq_nonneg _)).1 hi b (Finset.mem_univ b)
  rcases mul_eq_zero.1 hib with h1 | h1
  · exact absurd h1 (hw i).ne'
  · exact Complex.normSq_eq_zero.1 h1

lemma nonempty_of_ensemble (hE : IsEnsemble U w) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hE.2.2
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

/-- A Hermitian operator whose measured diagonals all vanish is `0`, by tomographic completeness:
otherwise `(H + cI)/(c 2^n)` and `I/2^n` would be distinct states with the same statistics. -/
lemma hermitian_eq_zero (hP : IsPrimitive U w) {H : Op n} (hH : H.IsHermitian)
    (h : ∀ i b, (U i * H * (U i)ᴴ) b b = 0) : H = 0 := by
  obtain ⟨i0⟩ := nonempty_of_ensemble U w hP.1
  have htr : H.trace = 0 := by
    rw [← sum_diag_conj (hP.1.1 i0) H]
    exact Finset.sum_eq_zero fun b _ => h i0 b
  set c : ℝ := ∑ k, |hH.eigenvalues k| + 1 with hc_def
  have hc : 0 < c := by positivity
  have hcl : ∀ k, 0 ≤ hH.eigenvalues k + c := fun k => by
    have : |hH.eigenvalues k| ≤ ∑ k, |hH.eigenvalues k| :=
      Finset.single_le_sum (f := fun k => |hH.eigenvalues k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k)
    linarith [neg_abs_le (hH.eigenvalues k)]
  have hpsd : (H + (c : ℂ) • 1).PosSemidef := by
    set V : Op n := (hH.eigenvectorUnitary : Op n) with hV
    have hVV : V * star V = 1 := (mem_unitaryGroup_iff).1 hH.eigenvectorUnitary.2
    have heq : H + (c : ℂ) • 1 =
        V * diagonal (fun k => ((hH.eigenvalues k + c : ℝ) : ℂ)) * Vᴴ := by
      conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [← hV, ← star_eq_conjTranspose]
      have hd : diagonal (fun k => ((hH.eigenvalues k + c : ℝ) : ℂ)) =
          diagonal (RCLike.ofReal ∘ hH.eigenvalues) + (c : ℂ) • 1 := by
        ext x y
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        hVV]
    rw [heq]
    exact (posSemidef_diagonal_iff.2 fun k =>
      Complex.zero_le_real.2 (hcl k)).mul_mul_conjTranspose_same V
  set d : ℝ := c * 2 ^ n with hd_def
  have hd : 0 < d := by positivity
  set ρ : Op n := ((d⁻¹ * c : ℝ) : ℂ) • 1 with hρ_def
  set σ : Op n := ((d⁻¹ : ℝ) : ℂ) • H + ρ with hσ_def
  have hσ' : σ = ((d⁻¹ : ℝ) : ℂ) • (H + (c : ℂ) • 1) := by
    rw [hσ_def, hρ_def, smul_add, smul_smul, Complex.ofReal_mul]
  have htr1 : ((d⁻¹ * c : ℝ) : ℂ) * 2 ^ n = 1 := by
    rw [hd_def]
    have : ((c * 2 ^ n)⁻¹ * c : ℝ) * 2 ^ n = 1 := by
      field_simp
    exact_mod_cast this
  have hρd : IsDensity ρ := by
    refine ⟨PosSemidef.one.smul (Complex.zero_le_real.2 (by positivity)), ?_⟩
    rw [hρ_def, Matrix.trace_smul, trace_one_op, smul_eq_mul, htr1]
  have hσd : IsDensity σ := by
    refine ⟨?_, ?_⟩
    · rw [hσ']
      exact hpsd.smul (Complex.zero_le_real.2 (by positivity))
    · rw [hσ_def, Matrix.trace_add, Matrix.trace_smul, htr, smul_zero, zero_add, hρd.2]
  by_contra hne
  have hne' : σ ≠ ρ := by
    intro heq
    apply hne
    rw [hσ_def, add_eq_right, smul_eq_zero] at heq
    rcases heq with h1 | h1
    · exact absurd h1 (by exact_mod_cast (inv_pos.2 hd).ne')
    · exact h1
  obtain ⟨i, b, hib⟩ := hP.2 σ ρ hσd hρd hne'
  apply hib
  rw [hσ_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, h i b, smul_zero, zero_add]

/-- **Tomographic completeness gives an injective channel.** -/
lemma injective_of_primitive (hP : IsPrimitive U w) : Function.Injective (chan U w) := by
  intro X Y hXY
  have h0 : chan U w (X - Y) = 0 := by rw [chan_sub, hXY, sub_self]
  set Z := X - Y with hZ
  have hd := diag_eq_zero_of_chan_eq_zero U w hP.1.2.1 h0
  have hdc : ∀ i b, (U i * Zᴴ * (U i)ᴴ) b b = 0 := fun i b => by
    rw [← star_diag_conj, hd i b, star_zero]
  set H : Op n := (1 / 2 : ℂ) • (Z + Zᴴ) with hH_def
  set K : Op n := (-Complex.I / 2) • (Z - Zᴴ) with hK_def
  have hHh : H.IsHermitian := by
    show Hᴴ = H
    ext x y
    simp only [hH_def, conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', star_add, star_star]
    simp [Complex.ext_iff]
    constructor <;> ring
  have hKh : K.IsHermitian := by
    show Kᴴ = K
    ext x y
    simp only [hK_def, conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', star_sub, star_star]
    simp [Complex.ext_iff]
    constructor <;> ring
  have hH0 : H = 0 := hermitian_eq_zero U w hP hHh fun i b => by
    rw [hH_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_apply, hd i b, hdc i b, add_zero, smul_zero]
  have hK0 : K = 0 := hermitian_eq_zero U w hP hKh fun i b => by
    rw [hK_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.sub_apply, hd i b, hdc i b, sub_zero, smul_zero]
  have hZHK : Z = H + Complex.I • K := by
    rw [hH_def, hK_def, smul_smul]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hZ0 : Z = 0 := by rw [hZHK, hH0, hK0, smul_zero, add_zero]
  exact sub_eq_zero.1 hZ0

/-- **A measurement primitive has a bijective channel.** -/
lemma bijective_of_primitive (hP : IsPrimitive U w) : Function.Bijective (chan U w) := by
  have hi : Function.Injective (chanL U w) := injective_of_primitive U w hP
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-! ## The inverse channel -/

section Inverse

variable {U w} (hb : Function.Bijective (chan U w))
include hb

lemma chan_chanInv (X : Op n) : chan U w (chanInv U w X) = X :=
  Function.rightInverse_invFun hb.2 X

lemma chanInv_chan (X : Op n) : chanInv U w (chan U w X) = X :=
  Function.leftInverse_invFun hb.1 X

lemma chanInv_eq_iff {X Y : Op n} : chanInv U w X = Y ↔ chan U w Y = X :=
  ⟨fun h => h ▸ chan_chanInv hb X, fun h => h ▸ chanInv_chan hb Y⟩

lemma chanInv_add (X Y : Op n) : chanInv U w (X + Y) = chanInv U w X + chanInv U w Y := by
  rw [chanInv_eq_iff hb, chan_add, chan_chanInv hb, chan_chanInv hb]

lemma chanInv_smul (c : ℂ) (X : Op n) : chanInv U w (c • X) = c • chanInv U w X := by
  rw [chanInv_eq_iff hb, chan_smul, chan_chanInv hb]

lemma chanInv_zero : chanInv U w 0 = 0 := by
  rw [chanInv_eq_iff hb, chan_zero]

lemma chanInv_sub (X Y : Op n) : chanInv U w (X - Y) = chanInv U w X - chanInv U w Y := by
  rw [chanInv_eq_iff hb, chan_sub, chan_chanInv hb, chan_chanInv hb]

lemma chanInv_sum {κ : Type*} (s : Finset κ) (X : κ → Op n) :
    chanInv U w (∑ k ∈ s, X k) = ∑ k ∈ s, chanInv U w (X k) := by
  rw [chanInv_eq_iff hb, chan_sum]
  exact Finset.sum_congr rfl fun k _ => chan_chanInv hb (X k)

lemma trace_chanInv (hE : IsEnsemble U w) (Y : Op n) : (chanInv U w Y).trace = Y.trace := by
  rw [← trace_chan U w hE (chanInv U w Y), chan_chanInv hb]

lemma chanInv_conjTranspose (Y : Op n) : (chanInv U w Y)ᴴ = chanInv U w Yᴴ := by
  rw [eq_comm, chanInv_eq_iff hb, ← chan_conjTranspose, chan_chanInv hb]

lemma chanInv_isHermitian {Y : Op n} (hY : Y.IsHermitian) : (chanInv U w Y).IsHermitian := by
  show (chanInv U w Y)ᴴ = chanInv U w Y
  rw [chanInv_conjTranspose hb, hY.eq]

/-- Self-adjointness of `M⁻¹`: `tr(A M⁻¹(B)) = tr(B M⁻¹(A))`. -/
lemma trace_mul_chanInv_comm (A B : Op n) :
    (A * chanInv U w B).trace = (B * chanInv U w A).trace := by
  conv_lhs => rw [← chan_chanInv hb A]
  rw [Matrix.trace_mul_comm, trace_mul_chan_comm, chan_chanInv hb, Matrix.trace_mul_comm]

/-- `tr(O ρ̂) = ⟨b|U_i M⁻¹(O) U_i†|b⟩` (HKP (S8)–(S9)). -/
lemma trace_mul_shadow (O : Op n) (i : ι) (b : Qubits n) :
    (O * shadow U w i b).trace = (U i * chanInv U w O * (U i)ᴴ) b b := by
  rw [shadow, trace_mul_chanInv_comm hb, Matrix.trace_mul_comm, trace_mul_snap]

lemma est_eq (O : Op n) (i : ι) (b : Qubits n) :
    est U w O (i, b) = ((U i * chanInv U w O * (U i)ᴴ) b b).re := by
  rw [est, trace_mul_shadow hb]

/-- Classical shadows have unit trace (S3). -/
lemma trace_shadow (hE : IsEnsemble U w) (i : ι) (b : Qubits n) : (shadow U w i b).trace = 1 := by
  rw [shadow, trace_chanInv hb hE, trace_snap U hE.1]

end Inverse

/-! ## The snapshot law -/

section Law

variable {U w}

omit [Fintype ι] in
lemma bornProb_cast (hU : ∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) {ρ : Op n} (hρ : IsDensity ρ)
    (i : ι) (b : Qubits n) : ((bornProb U ρ i b : ℝ) : ℂ) = (U i * ρ * (U i)ᴴ) b b :=
  (hρ.unitary_conj (hU i)).1.isHermitian.coe_re_apply_self b

omit [Fintype ι] in
lemma bornProb_nonneg (hU : ∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) {ρ : Op n} (hρ : IsDensity ρ)
    (i : ι) (b : Qubits n) : 0 ≤ bornProb U ρ i b :=
  (Complex.nonneg_iff.1 ((hρ.unitary_conj (hU i)).1.diag_nonneg)).1

omit [Fintype ι] in
lemma sum_bornProb (hU : ∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) {ρ : Op n} (hρ : IsDensity ρ)
    (i : ι) : ∑ b, bornProb U ρ i b = 1 := by
  simp only [bornProb]
  rw [← Complex.re_sum, sum_diag_conj (hU i), hρ.2, Complex.one_re]

omit [Fintype ι] in
lemma bornProb_le_one (hU : ∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) {ρ : Op n} (hρ : IsDensity ρ)
    (i : ι) (b : Qubits n) : bornProb U ρ i b ≤ 1 := by
  rw [← sum_bornProb hU hρ i]
  exact Finset.single_le_sum (fun b _ => bornProb_nonneg hU hρ i b) (Finset.mem_univ b)

lemma weight_nonneg (hE : IsEnsemble U w) {ρ : Op n} (hρ : IsDensity ρ) (p : ι × Qubits n) :
    0 ≤ w p.1 * bornProb U ρ p.1 p.2 :=
  mul_nonneg (hE.2.1 p.1).le (bornProb_nonneg hE.1 hρ p.1 p.2)

lemma sum_weight (hE : IsEnsemble U w) {ρ : Op n} (hρ : IsDensity ρ) :
    ∑ p : ι × Qubits n, w p.1 * bornProb U ρ p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, sum_bornProb hE.1 hρ, mul_one]
  exact hE.2.2

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSingletonClass ι] in
lemma shotLaw_univ (hE : IsEnsemble U w) {ρ : Op n} (hρ : IsDensity ρ) :
    shotLaw U w ρ Set.univ = 1 := by
  simp only [shotLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => weight_nonneg hE hρ p, sum_weight hE hρ,
    ENNReal.ofReal_one]

omit [MeasurableSingletonClass ι] in
lemma shotLaw_isProb (hE : IsEnsemble U w) {ρ : Op n} (hρ : IsDensity ρ) :
    IsProbabilityMeasure (shotLaw U w ρ) :=
  ⟨shotLaw_univ hE hρ⟩

/-- Integrals against the snapshot law are finite sums. -/
lemma integral_shotLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hE : IsEnsemble U w)
    {ρ : Op n} (hρ : IsDensity ρ) (f : ι × Qubits n → E) :
    ∫ p, f p ∂(shotLaw U w ρ) = ∑ i, ∑ b, (w i * bornProb U ρ i b) • f (i, b) := by
  rw [shotLaw, integral_finsetSum_measure, ← Fintype.sum_prod_type']
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weight_nonneg hE hρ p)]
  · intro p _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end Law

/-! ## (S3) and (S5): shadows reproduce `ρ` in expectation -/

variable {U w}

/-- `𝔼[ρ̂] = ρ`. -/
lemma shadow_mean (hE : IsEnsemble U w) (hb : Function.Bijective (chan U w)) {ρ : Op n}
    (hρ : IsDensity ρ) :
    ∑ i, ∑ b, ((w i * bornProb U ρ i b : ℝ) : ℂ) • shadow U w i b = ρ := by
  have h : ∀ i b, ((w i * bornProb U ρ i b : ℝ) : ℂ) • shadow U w i b =
      chanInv U w (((w i : ℂ) * (U i * ρ * (U i)ᴴ) b b) • snap U i b) := fun i b => by
    rw [shadow, ← chanInv_smul hb, Complex.ofReal_mul, bornProb_cast hE.1 hρ]
  simp only [h]
  simp only [← chanInv_sum hb]
  exact chanInv_chan hb ρ

lemma integral_trace_shadow [MeasurableSpace ι] [MeasurableSingletonClass ι] (hE : IsEnsemble U w)
    (hb : Function.Bijective (chan U w)) {ρ : Op n} (hρ : IsDensity ρ) (O : Op n) :
    ∫ p, (O * shadow U w p.1 p.2).trace ∂(shotLaw U w ρ) = (O * ρ).trace := by
  rw [integral_shotLaw hE hρ]
  conv_rhs => rw [← shadow_mean hE hb hρ]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Complex.real_smul]

lemma integral_est [MeasurableSpace ι] [MeasurableSingletonClass ι] (hE : IsEnsemble U w)
    (hb : Function.Bijective (chan U w)) {ρ : Op n} (hρ : IsDensity ρ) (O : Op n) :
    ∫ p, est U w O p ∂(shotLaw U w ρ) = (O * ρ).trace.re := by
  rw [← integral_trace_shadow hE hb hρ O, integral_shotLaw hE hρ, integral_shotLaw hE hρ,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [est, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul]

/-! ## Lemma 1 -/

/-- The shadow-norm functional of (S7) at a state `σ`. -/
def snFun (U : ι → Op n) (w : ι → ℝ) (O σ : Op n) : ℝ :=
  ∑ i, w i * ∑ b, bornProb U σ i b * ((U i * chanInv U w O * (U i)ᴴ) b b).re ^ 2

lemma shadowSq_eq (O : Op n) : shadowSq U w O = sSup ((snFun U w O) '' {σ | IsDensity σ}) := rfl

lemma snFun_nonneg (hE : IsEnsemble U w) (O : Op n) {σ : Op n} (hσ : IsDensity σ) :
    0 ≤ snFun U w O σ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hE.2.1 i).le
    (Finset.sum_nonneg fun b _ => mul_nonneg (bornProb_nonneg hE.1 hσ i b) (sq_nonneg _))

lemma bddAbove_snFun (hE : IsEnsemble U w) (O : Op n) :
    BddAbove ((snFun U w O) '' {σ | IsDensity σ}) := by
  refine ⟨∑ i, w i * ∑ b, ((U i * chanInv U w O * (U i)ᴴ) b b).re ^ 2, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hE.2.1 i).le
  exact Finset.sum_le_sum fun b _ =>
    mul_le_of_le_one_left (sq_nonneg _) (bornProb_le_one hE.1 hσ i b)

lemma snFun_le_shadowSq (hE : IsEnsemble U w) (O : Op n) {σ : Op n} (hσ : IsDensity σ) :
    snFun U w O σ ≤ shadowSq U w O :=
  le_csSup (bddAbove_snFun hE O) ⟨σ, hσ, rfl⟩

/-- A state: `|0…0⟩⟨0…0|`. -/
lemma isDensity_ket0 : IsDensity (ketbra (EuclideanSpace.single (0 : Qubits n) (1 : ℂ))) :=
  isDensity_ketbra (by simp)

lemma shadowSq_nonneg (hE : IsEnsemble U w) (O : Op n) : 0 ≤ shadowSq U w O :=
  (snFun_nonneg hE O isDensity_ket0).trans (snFun_le_shadowSq hE O isDensity_ket0)

lemma est_traceless (hE : IsEnsemble U w) (hb : Function.Bijective (chan U w)) (O : Op n)
    (p : ι × Qubits n) :
    est U w O p = est U w (traceless O) p + (O.trace / 2 ^ n).re := by
  simp only [est, traceless, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, trace_shadow hb hE, smul_eq_mul, mul_one, Complex.sub_re]
  ring

/-- **HKP Lemma 1.** -/
theorem lemma1_of (hE : IsEnsemble U w) (hb : Function.Bijective (chan U w))
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {ρ : Op n} (hρ : IsDensity ρ) (O : Op n) :
    variance (est U w O) (shotLaw U w ρ) ≤ shadowSq U w (traceless O) := by
  have := shotLaw_isProb hE hρ
  have h1 : est U w O = fun p => est U w (traceless O) p + (O.trace / 2 ^ n).re :=
    funext (est_traceless hE hb O)
  rw [h1, variance_add_const (measurable_of_countable _).aestronglyMeasurable]
  refine (variance_le_expectation_sq (measurable_of_countable _).aestronglyMeasurable).trans ?_
  refine le_trans (le_of_eq ?_) (snFun_le_shadowSq hE (traceless O) hρ)
  rw [integral_shotLaw hE hρ, snFun]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.pow_apply, est_eq hb, smul_eq_mul, mul_assoc]

end

end QCertBench.SHADOWS
