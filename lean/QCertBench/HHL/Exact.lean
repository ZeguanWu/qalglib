import QCertBench.HHL.Spectral
import QCertBench.CLOCK.Basic

/-!
# HHL: the exact step of the proof of (A4)

HHL p. 8. With `P̃` the first three steps:
* `stepsP_e0`: `P̃|0⟩|v⟩ = ∑_j ⟨u_j|v⟩ ∑_k α_{k|j}|k⟩|u_j⟩` (CLOCK's `amp`, DFT's `F_T†`);
* `X_apply`, `Y_apply`: `(P̃ ⊗ I)|0⟩|b⟩|nothing⟩ = ∑_j β_j ∑_k α_{k|j}|k⟩|u_j⟩|nothing⟩`, and step 4 turns
  `|nothing⟩` into `|h(λ̃_k)⟩`;
* `Z_apply`: `(P̃ ⊗ I)U|b⟩ = ∑_j β_j ∑_k α_{k|j}|k⟩|u_j⟩|h(λ_j)⟩`;
* `gram`: inner products of such vectors, by the orthonormality of `|u_j⟩` and `|k⟩`;
* `exactStep`: the norms, `⟨φ̃|φ⟩ = ∑_j ∑_k |β_j|²|α_{k|j}|²⟨h(λ̃_k)|h(λ_j)⟩` (`⟨φ̃|φ⟩ = ⟨P̃φ̃|P̃φ⟩`),
  and with Lemma 2 the bound `(π²κ²/4t₀²) E[δ²]`.
-/

namespace QCertBench.HHL

open Matrix QCertBench.CIRCUIT
open scoped Kronecker

noncomputable section

variable {n : ℕ}

/-! ## Block matrices -/

lemma kronC_mulVec {T : ℕ} (M : Matrix (Fin T) (Fin T) ℂ) (w : CS T n → ℂ) (τ : Fin T)
    (x : Qubits n) : ((M ⊗ₖ (1 : Op n)) *ᵥ w) (τ, x) = ∑ σ, M τ σ * w (σ, x) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, one_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [mul_ite, ite_mul, Finset.sum_ite_eq]

lemma kronF_mulVec {T : ℕ} (M : Matrix (CS T n) (CS T n) ℂ) (w : Lab T n → ℂ) (p : CS T n)
    (s : Flag) : ((M ⊗ₖ (1 : Matrix Flag Flag ℂ)) *ᵥ w) (p, s) = (M *ᵥ fun q => w (q, s)) p := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [kronecker_apply, one_apply]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq]

lemma flagRot_mulVec {T : ℕ} (R : Fin T → Matrix Flag Flag ℂ) (w : Lab T n → ℂ) (p : CS T n)
    (s : Flag) : (flagRot T n R *ᵥ w) (p, s) = ∑ s', R p.1 s s' * w (p, s') := by
  simp only [mulVec, dotProduct, flagRot, of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p (fun q _ hq => by simp [Ne.symm hq])
    (by simp)]
  simp

lemma condEvol_mulVec {A : Op n} (hA : A.IsHermitian) {T : ℕ} (t₀ : ℝ) (w : CS T n → ℂ)
    (τ : Fin T) (x : Qubits n) :
    (condEvol hA T t₀ *ᵥ w) (τ, x) = (evolOp hA ((τ : ℝ) * t₀ / T) *ᵥ fun y => w (τ, y)) x := by
  simp only [mulVec, dotProduct, condEvol, of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single τ (fun σ _ hσ => by simp [Ne.symm hσ])
    (by simp)]
  simp

/-! ## Steps 1–3 -/

/-- `|0⟩ ⊗ v` on `C` ⊗ the system. -/
def e0 (T : ℕ) (v : Qubits n → ℂ) : CS T n → ℂ :=
  fun p => if (p.1 : ℕ) = 0 then v p.2 else 0

/-- `α_{k|j}`. -/
abbrev alpha {A : Op n} (hA : A.IsHermitian) (T : ℕ) (t₀ : ℝ) (j : Qubits n) (k : Fin T) : ℂ :=
  CLOCK.amp T (hA.eigenvalues j * t₀) k

lemma amp_eq_sum' (T : ℕ) (θ : ℝ) (k : Fin T) :
    CLOCK.amp T θ k = ∑ τ : Fin T, star (DFT.dft T τ k) * CLOCK.evolved T θ τ := by
  simp only [CLOCK.amp, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

/-- **Steps 1–3 on `|0⟩|v⟩`.** -/
lemma stepsP_e0 {A : Op n} (hA : A.IsHermitian) {T : ℕ} (t₀ : ℝ) {V : Matrix (Fin T) (Fin T) ℂ}
    (hV : IsClockPrep T V) (v : Qubits n → ℂ) (k : Fin T) (x : Qubits n) :
    (stepsP hA T t₀ V *ᵥ e0 T v) (k, x) =
      ∑ j, alpha hA T t₀ j k * coef hA v j * hA.eigenvectorBasis j x := by
  have hT : 0 < T := k.pos
  have h1 : (V ⊗ₖ (1 : Op n)) *ᵥ e0 T v = fun p => CLOCK.clockState T p.1 * v p.2 := by
    funext p
    obtain ⟨τ, y⟩ := p
    rw [kronC_mulVec, Finset.sum_eq_single (⟨0, hT⟩ : Fin T) (fun σ _ hσ => by
      have : (σ : ℕ) ≠ 0 := fun h => hσ (Fin.ext h)
      simp [e0, this]) (by simp)]
    simp [e0, hV.2 τ ⟨0, hT⟩ rfl]
  have h2 : ∀ τ x, (condEvol hA T t₀ *ᵥ fun p => CLOCK.clockState T p.1 * v p.2) (τ, x) =
      CLOCK.clockState T τ * ∑ j, Complex.exp (Complex.I *
        ((hA.eigenvalues j * ((τ : ℝ) * t₀ / T) : ℝ) : ℂ)) * coef hA v j *
          hA.eigenvectorBasis j x := by
    intro τ x
    rw [condEvol_mulVec, show (fun y => CLOCK.clockState T τ * v y) = CLOCK.clockState T τ • v from
      rfl, mulVec_smul, Pi.smul_apply, smul_eq_mul, evolOp_mulVec]
  rw [stepsP, ← mulVec_mulVec, ← mulVec_mulVec, h1, kronC_mulVec]
  simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [alpha, amp_eq_sum', Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [conjTranspose_apply, CLOCK.evolved, CLOCK.clockState, PiLp.toLp_apply]
  rw [show hA.eigenvalues j * ((τ : ℝ) * t₀ / T) = hA.eigenvalues j * t₀ * τ / T by ring]
  ring

/-! ## The three vectors -/

/-- `(P̃ ⊗ I)|0⟩|b⟩|nothing⟩`. -/
lemma X_apply {A : Op n} (hA : A.IsHermitian) {T : ℕ} (t₀ : ℝ) {V : Matrix (Fin T) (Fin T) ℂ}
    (hV : IsClockPrep T V) (b : State n) (k : Fin T) (x : Qubits n) (s : Flag) :
    ((stepsP hA T t₀ V ⊗ₖ (1 : Matrix Flag Flag ℂ)) *ᵥ (input T b).ofLp) ((k, x), s) =
      if s = nothing then ∑ j, alpha hA T t₀ j k * beta hA b j * hA.eigenvectorBasis j x
      else 0 := by
  rw [kronF_mulVec]
  by_cases hs : s = nothing
  · rw [ite_eq_left hs]
    have : (fun q => (input T b).ofLp (q, s)) = e0 T b.ofLp := by
      funext q
      simp [input, e0, hs]
    rw [this, stepsP_e0 hA t₀ hV]
    simp_rw [beta_eq_coef]
  · rw [ite_eq_right hs]
    have : (fun q => (input T b).ofLp (q, s)) = 0 := by
      funext q
      simp [input, hs]
    rw [this, mulVec_zero, Pi.zero_apply]

/-- Step 4 on `(P̃ ⊗ I)|0⟩|b⟩|nothing⟩`. -/
lemma Y_apply {A : Op n} (hA : A.IsHermitian) {κ : ℝ} {T : ℕ} (t₀ : ℝ)
    {V : Matrix (Fin T) (Fin T) ℂ} {R : Fin T → Matrix Flag Flag ℂ} (hV : IsClockPrep T V)
    (hR : IsFlagRot κ t₀ T R) (b : State n) (k : Fin T) (x : Qubits n) (s : Flag) :
    (flagRot T n R *ᵥ ((stepsP hA T t₀ V ⊗ₖ (1 : Matrix Flag Flag ℂ)) *ᵥ (input T b).ofLp))
        ((k, x), s) =
      ∑ j, flagState κ (lamTilde t₀ k) s * (alpha hA T t₀ j k * beta hA b j) *
        hA.eigenvectorBasis j x := by
  rw [flagRot_mulVec]
  simp_rw [X_apply hA t₀ hV]
  rw [Finset.sum_eq_single nothing (fun s' _ hs' => by rw [ite_eq_right hs', mul_zero])
    (by simp), ite_eq_left rfl, (hR k).2 s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `(P̃ ⊗ I)U|b⟩`. -/
lemma Z_apply {A : Op n} (hA : A.IsHermitian) (κ : ℝ) {T : ℕ} (t₀ : ℝ)
    {V : Matrix (Fin T) (Fin T) ℂ} (hV : IsClockPrep T V) (b : State n) (k : Fin T)
    (x : Qubits n) (s : Flag) :
    ((stepsP hA T t₀ V ⊗ₖ (1 : Matrix Flag Flag ℂ)) *ᵥ (ideal hA κ T b).ofLp) ((k, x), s) =
      ∑ j, alpha hA T t₀ j k * beta hA b j * flagState κ (hA.eigenvalues j) s *
        hA.eigenvectorBasis j x := by
  rw [kronF_mulVec]
  have : (fun q => (ideal hA κ T b).ofLp (q, s)) =
      e0 T (fun y => ∑ j, (beta hA b j * flagState κ (hA.eigenvalues j) s) *
        hA.eigenvectorBasis j y) := by
    funext q
    simp only [ideal, e0, PiLp.toLp_apply]
    split_ifs
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rfl
  rw [this, stepsP_e0 hA t₀ hV]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coef_comb]
  ring

/-! ## Inner products -/

lemma gram1 {A : Op n} (hA : A.IsHermitian) (c d : Qubits n → ℂ) :
    ∑ x, star (∑ j, c j * hA.eigenvectorBasis j x) * (∑ j, d j * hA.eigenvectorBasis j x) =
      ∑ j, star (c j) * d j := by
  simp only [star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [show ∀ j' x, star (c j) * star (hA.eigenvectorBasis j x) *
      (d j' * hA.eigenvectorBasis j' x) =
      star (c j) * d j' * (star (hA.eigenvectorBasis j x) * hA.eigenvectorBasis j' x) from
    fun _ _ => by ring]
  simp_rw [← Finset.mul_sum, eig_orth]
  simp

lemma gram {A : Op n} (hA : A.IsHermitian) {T : ℕ} (c d : Qubits n → Fin T → Flag → ℂ) :
    ∑ p : Lab T n, star (∑ j, c j p.1.1 p.2 * hA.eigenvectorBasis j p.1.2) *
        (∑ j, d j p.1.1 p.2 * hA.eigenvectorBasis j p.1.2) =
      ∑ k, ∑ j, ∑ s, star (c j k s) * d j k s := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun s _ => gram1 hA (fun j => c j k s) (fun j => d j k s)]
  exact Finset.sum_comm

lemma star_mul_self_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sum_flag_sq {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    ∑ s, star (flagState κ x s) * flagState κ x s = 1 := by
  rw [← norm_sq_eq_sum, flagState_norm_eq_one hκ]
  simp

/-- `∑_k |α_{k|j}|² = 1` for `T ≥ 2`. -/
lemma sum_alpha_sq {T : ℕ} (hT : 2 ≤ T) (θ : ℝ) :
    ∑ k, star (CLOCK.amp T θ k) * CLOCK.amp T θ k = 1 := by
  have hF : DFT.dft T * (DFT.dft T)ᴴ = 1 := mem_unitaryGroup_iff.1 (DFT.dft_mem_unitaryGroup T)
  have h := adjoint_swap (DFT.dft T) (CLOCK.evolved T θ) ((DFT.dft T)ᴴ *ᵥ CLOCK.evolved T θ)
  simp only [CLOCK.amp]
  rw [h, mulVec_mulVec, hF, one_mulVec]
  have hn := norm_sq_eq_sum (CLOCK.clockState T)
  rw [CLOCK.normalized T hT] at hn
  simp only [one_pow, Complex.ofReal_one] at hn
  rw [hn]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [star_mul_self_c, star_mul_self_c]
  congr 2
  simp only [CLOCK.evolved, CLOCK.clockState, PiLp.toLp_apply, norm_mul,
    Complex.norm_exp_I_mul_ofReal, one_mul]

lemma exp_I_mul_star (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * star (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  rw [mul_comm, star_mul_self_c, Complex.norm_exp_I_mul_ofReal]
  simp

lemma stepsP_mul_conjTranspose {A : Op n} (hA : A.IsHermitian) {T : ℕ} (t₀ : ℝ)
    {V : Matrix (Fin T) (Fin T) ℂ} (hV : IsClockPrep T V) :
    stepsP hA T t₀ V * (stepsP hA T t₀ V)ᴴ = 1 := by
  have hF : (DFT.dft T)ᴴ ∈ unitaryGroup (Fin T) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact DFT.conjTranspose_dft_mul_dft T
  have hK1 : ((DFT.dft T)ᴴ ⊗ₖ (1 : Op n)) ∈ unitaryGroup (CS T n) ℂ :=
    kronecker_mem_unitary hF (one_mem _)
  have hK3 : (V ⊗ₖ (1 : Op n)) ∈ unitaryGroup (CS T n) ℂ := kronecker_mem_unitary hV.1 (one_mem _)
  have hU : ∀ s : ℝ, evolOp hA s ∈ unitaryGroup (Qubits n) ℂ := by
    intro s
    rw [mem_unitaryGroup_iff]
    have hD : diagonal (fun j => Complex.exp (Complex.I * ((hA.eigenvalues j * s : ℝ) : ℂ))) *
        star (diagonal (fun j => Complex.exp (Complex.I * ((hA.eigenvalues j * s : ℝ) : ℂ)))) =
        (1 : Op n) := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      exact exp_I_mul_star _
    have hDm : diagonal (fun j => Complex.exp (Complex.I * ((hA.eigenvalues j * s : ℝ) : ℂ))) ∈
        unitaryGroup (Qubits n) ℂ := mem_unitaryGroup_iff.2 hD
    have hUs : star (hA.eigenvectorUnitary : Op n) ∈ unitaryGroup (Qubits n) ℂ := by
      rw [mem_unitaryGroup_iff, star_star]
      exact eigenvectorUnitary_star_mul hA
    exact mem_unitaryGroup_iff.1 (mul_mem (mul_mem hA.eigenvectorUnitary.2 hDm) hUs)
  have hK2 : condEvol hA T t₀ ∈ unitaryGroup (CS T n) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext ⟨τ, x⟩ ⟨τ', x'⟩
    simp only [mul_apply, star_apply, condEvol, of_apply, one_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ (fun σ _ hσ => by simp [Ne.symm hσ])
      (by simp)]
    by_cases hτ : τ = τ'
    · subst hτ
      have := mem_unitaryGroup_iff.1 (hU ((τ : ℝ) * t₀ / T))
      have hx := congrFun (congrFun this x) x'
      simp only [mul_apply, star_apply, one_apply] at hx
      simp only [ite_true, Prod.mk.injEq, true_and]
      rw [← hx]
    · simp [Ne.symm hτ, hτ]
  have hP : stepsP hA T t₀ V ∈ unitaryGroup (CS T n) ℂ := mul_mem (mul_mem hK1 hK2) hK3
  exact mem_unitaryGroup_iff.1 hP

/-- **The claim `ExactStep`.** -/
theorem exactStep : ExactStep := by
  intro n A hA κ hκ T hT t₀ ht₀ V R hV hR b hb
  have hT0 : 0 < T := by omega
  -- the vectors as eigen-combinations
  set P := stepsP hA T t₀ V
  set Yv := flagRot T n R *ᵥ ((P ⊗ₖ (1 : Matrix Flag Flag ℂ)) *ᵥ (input T b).ofLp)
  set Zv := (P ⊗ₖ (1 : Matrix Flag Flag ℂ)) *ᵥ (ideal hA κ T b).ofLp
  have hact : (actual hA T t₀ V R b).ofLp = (Pᴴ ⊗ₖ (1 : Matrix Flag Flag ℂ)) *ᵥ Yv := by
    simp only [actual, uInvert, Yv, P, mulVec_mulVec, Matrix.mul_assoc]
  have hconj : (Pᴴ ⊗ₖ (1 : Matrix Flag Flag ℂ)) = (P ⊗ₖ (1 : Matrix Flag Flag ℂ))ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have hPP : (P ⊗ₖ (1 : Matrix Flag Flag ℂ)) * (Pᴴ ⊗ₖ (1 : Matrix Flag Flag ℂ)) = 1 := by
    rw [← mul_kronecker_mul, stepsP_mul_conjTranspose hA t₀ hV, Matrix.mul_one, one_kronecker_one]
  set cY : Qubits n → Fin T → Flag → ℂ := fun j k s => flagState κ (lamTilde t₀ k) s *
    (alpha hA T t₀ j k * beta hA b j) with hcY
  set cZ : Qubits n → Fin T → Flag → ℂ := fun j k s => alpha hA T t₀ j k * beta hA b j *
    flagState κ (hA.eigenvalues j) s with hcZ
  set cI : Qubits n → Fin T → Flag → ℂ := fun j k s =>
    if (k : ℕ) = 0 then beta hA b j * flagState κ (hA.eigenvalues j) s else 0 with hcI
  have hY : Yv = fun p => ∑ j, cY j p.1.1 p.2 * hA.eigenvectorBasis j p.1.2 := by
    funext ⟨⟨k, x⟩, s⟩
    exact Y_apply hA t₀ hV hR b k x s
  have hZ : Zv = fun p => ∑ j, cZ j p.1.1 p.2 * hA.eigenvectorBasis j p.1.2 := by
    funext ⟨⟨k, x⟩, s⟩
    exact Z_apply hA κ t₀ hV b k x s
  have hI : (ideal hA κ T b).ofLp = fun p => ∑ j, cI j p.1.1 p.2 * hA.eigenvectorBasis j p.1.2 := by
    funext ⟨⟨k, x⟩, s⟩
    simp only [ideal, PiLp.toLp_apply, hcI]
    split_ifs
    · exact Finset.sum_congr rfl fun j _ => by ring
    · simp
  -- the distribution
  have hprob : ∀ j k, ((prob hA T t₀ b j k : ℝ) : ℂ) =
      star (alpha hA T t₀ j k * beta hA b j) * (alpha hA T t₀ j k * beta hA b j) := by
    intro j k
    rw [star_mul_self_c, prob, norm_mul]
    push_cast
    ring
  have hsum1 : ∑ j, ∑ k, prob hA T t₀ b j k = 1 := by
    have h1 : ∀ j, ∑ k, prob hA T t₀ b j k = ‖beta hA b j‖ ^ 2 := by
      intro j
      have hc := sum_alpha_sq hT (hA.eigenvalues j * t₀)
      simp only [star_mul_self_c] at hc
      have hr : ∑ k, ‖CLOCK.amp T (hA.eigenvalues j * t₀) k‖ ^ 2 = 1 := by exact_mod_cast hc
      simp only [prob, ← Finset.mul_sum, hr, mul_one]
    simp only [h1, sum_norm_beta, hb, one_pow]
  -- the inner product
  have hinner : inner ℂ (actual hA T t₀ V R b) (ideal hA κ T b) =
      ∑ j, ∑ k, (prob hA T t₀ b j k : ℂ) *
        inner ℂ (flagState κ (lamTilde t₀ k)) (flagState κ (hA.eigenvalues j)) := by
    rw [inner_eq_sum]
    simp only [hact, hconj]
    rw [adjoint_swap]
    change ∑ i, star (Yv i) * Zv i = _
    simp only [hY, hZ]
    rw [gram hA cY cZ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hprob, inner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hcY, hcZ, star_mul']
    ring
  have hnormA : ‖actual hA T t₀ V R b‖ = 1 := by
    have h := norm_sq_eq_sum (actual hA T t₀ V R b)
    rw [hact, hconj, adjoint_swap, mulVec_mulVec, ← hconj, hPP, one_mulVec] at h
    simp only [hY] at h
    rw [gram hA cY cY] at h
    have h2 : ∑ k : Fin T, ∑ j, ∑ s, star (cY j k s) * cY j k s =
        ∑ j, ∑ k, ((prob hA T t₀ b j k : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [hcY]
      rw [hprob, Finset.sum_congr rfl fun s _ => show star (flagState κ (lamTilde t₀ k) s *
          (alpha hA T t₀ j k * beta hA b j)) * (flagState κ (lamTilde t₀ k) s *
          (alpha hA T t₀ j k * beta hA b j)) = (star (flagState κ (lamTilde t₀ k) s) *
          flagState κ (lamTilde t₀ k) s) * (star (alpha hA T t₀ j k * beta hA b j) *
          (alpha hA T t₀ j k * beta hA b j)) by rw [star_mul']; ring,
        ← Finset.sum_mul, sum_flag_sq hκ, one_mul]
    rw [h2] at h
    have h3 : ((‖actual hA T t₀ V R b‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [h]; push_cast; exact_mod_cast hsum1
    have h4 : ‖actual hA T t₀ V R b‖ ^ 2 = 1 := by exact_mod_cast h3
    nlinarith [norm_nonneg (actual hA T t₀ V R b)]
  have hnormI : ‖ideal hA κ T b‖ = 1 := by
    have h := norm_sq_eq_sum (ideal hA κ T b)
    simp only [hI] at h
    rw [gram hA cI cI] at h
    have h2 : ∑ k : Fin T, ∑ j, ∑ s, star (cI j k s) * cI j k s =
        ∑ j, ((‖beta hA b j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hcI]
      rw [Finset.sum_eq_single (⟨0, hT0⟩ : Fin T) (fun k _ hk => by
        have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
        simp [this]) (by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ite_true, star_mul']
      have := sum_flag_sq hκ (hA.eigenvalues j)
      calc ∑ s, star (beta hA b j) * star (flagState κ (hA.eigenvalues j) s) *
            (beta hA b j * flagState κ (hA.eigenvalues j) s)
          = (star (beta hA b j) * beta hA b j) *
              ∑ s, star (flagState κ (hA.eigenvalues j) s) * flagState κ (hA.eigenvalues j) s := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by rw [this, mul_one, star_mul_self_c]
    rw [h2] at h
    have h3 : ‖ideal hA κ T b‖ ^ 2 = 1 := by
      have : ((‖ideal hA κ T b‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖beta hA b j‖ ^ 2 : ℝ) : ℂ) := by
        rw [h]; push_cast; rfl
      rw [sum_norm_beta, hb, one_pow] at this
      exact_mod_cast this
    nlinarith [norm_nonneg (ideal hA κ T b)]
  refine ⟨hnormA, hnormI, fun j k => by unfold prob; positivity, hsum1, hinner, ?_⟩
  -- the bound
  have hsq := @norm_sub_sq ℂ _ _ _ _ (actual hA T t₀ V R b) (ideal hA κ T b)
  rw [hnormA, hnormI, hinner] at hsq
  have hre : RCLike.re (∑ j, ∑ k, ((prob hA T t₀ b j k : ℝ) : ℂ) *
      inner ℂ (flagState κ (lamTilde t₀ k)) (flagState κ (hA.eigenvalues j))) =
      ∑ j, ∑ k, prob hA T t₀ b j k *
        (inner ℂ (flagState κ (lamTilde t₀ k)) (flagState κ (hA.eigenvalues j))).re := by
    simp only [RCLike.re_to_complex, Complex.re_sum, Complex.re_ofReal_mul]
  rw [hre] at hsq
  have hterm : ∀ j k, prob hA T t₀ b j k *
      (2 - 2 * (inner ℂ (flagState κ (lamTilde t₀ k)) (flagState κ (hA.eigenvalues j))).re) ≤
      prob hA T t₀ b j k * (Real.pi ^ 2 * κ ^ 2 / (4 * t₀ ^ 2) * dev hA t₀ j k ^ 2) := by
    intro j k
    refine mul_le_mul_of_nonneg_left ?_ (by unfold prob; positivity)
    obtain ⟨-, -, h3⟩ := lemma2 κ hκ (lamTilde t₀ k) (hA.eigenvalues j)
    have hd : (lamTilde t₀ k - hA.eigenvalues j) ^ 2 = dev hA t₀ j k ^ 2 / t₀ ^ 2 := by
      simp only [lamTilde, dev, CLOCK.delta]
      field_simp
      ring
    rw [hd] at h3
    have : Real.pi ^ 2 * κ ^ 2 / (4 * t₀ ^ 2) * dev hA t₀ j k ^ 2 =
        2 * ((Real.pi / 2) ^ 2 * κ ^ 2 * (dev hA t₀ j k ^ 2 / t₀ ^ 2) / 2) := by
      field_simp
      ring
    rw [this]
    linarith
  calc ‖actual hA T t₀ V R b - ideal hA κ T b‖ ^ 2
      = ∑ j, ∑ k, prob hA T t₀ b j k *
          (2 - 2 * (inner ℂ (flagState κ (lamTilde t₀ k))
            (flagState κ (hA.eigenvalues j))).re) := by
        rw [hsq]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1]
        simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
        ring
    _ ≤ ∑ j, ∑ k, prob hA T t₀ b j k *
          (Real.pi ^ 2 * κ ^ 2 / (4 * t₀ ^ 2) * dev hA t₀ j k ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
    _ = Real.pi ^ 2 * κ ^ 2 / (4 * t₀ ^ 2) *
          ∑ j, ∑ k, prob hA T t₀ b j k * dev hA t₀ j k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

end

end QCertBench.HHL
