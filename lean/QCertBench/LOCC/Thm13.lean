import QCertBench.LOCC.Major

/-!
# LOCC: NC Theorem 12.13

`H ≺ K` iff `H = Σ_j p_j U_j K U_j†` for Hermitian `H`, `K` (NC p. 575), by NC's proof:
* "only if": `λ(H) = Σ_j p_j P_j λ(K)` (Proposition 12.11), so `Λ(H) = Σ_j p_j P_j Λ(K) P_j†` (12.157), and the spectral
  decompositions `H = VΛ(H)V†`, `Λ(K) = W†KW` give `U_j = V P_j W†` (`unitary_mix_of_hmajorized`);
* "if": `Λ(H) = Σ_j p_j V_j Λ(K) V_j†`, so `λ(H)_k = Σ_l D_{kl} λ(K)_l` with `D_{kl} = Σ_j p_j |V_{j,kl}|²` (12.158),
  a doubly stochastic matrix; Birkhoff's theorem (Theorem 12.12, Mathlib's `exists_eq_sum_perm_of_mem_doublyStochastic`)
  and Proposition 12.11 give `λ(H) ≺ λ(K)` (`hmajorized_of_unitary_mix`).
-/

namespace QCertBench.LOCC

open Matrix
open scoped ComplexOrder

universe u

section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The re-indexing of Mathlib's eigenvalues: `eigenvalues = eigenvalues₀ ∘ eqv n`. -/
noncomputable abbrev eqv (n : Type*) [Fintype n] : n ≃ Fin (Fintype.card n) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

lemma eigenvalues_eq_comp {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    hH.eigenvalues = hH.eigenvalues₀ ∘ eqv n := rfl

/-- The unitary of eigenvectors of `H`. -/
noncomputable abbrev eU {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ)

/-- `Λ(H)`, the diagonal matrix of the eigenvalues of `H`. -/
noncomputable abbrev eD {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ :=
  diagonal fun i => (hH.eigenvalues i : ℂ)

lemma eU_mem {H : Matrix n n ℂ} (hH : H.IsHermitian) : eU hH ∈ unitaryGroup n ℂ :=
  hH.eigenvectorUnitary.2

lemma conjTranspose_mul_self_of_mem {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) : Wᴴ * W = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.1 hW

lemma mul_conjTranspose_self_of_mem {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) : W * Wᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.1 hW

lemma conjTranspose_mem {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) : Wᴴ ∈ unitaryGroup n ℂ := by
  rw [← star_eq_conjTranspose]
  exact Unitary.star_mem hW

lemma spectral' {H : Matrix n n ℂ} (hH : H.IsHermitian) : H = eU hH * eD hH * (eU hH)ᴴ := by
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  rfl

lemma eD_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) : (eU hH)ᴴ * H * eU hH = eD hH := by
  have hs := spectral' hH
  have h1 := conjTranspose_mul_self_of_mem (eU_mem hH)
  calc (eU hH)ᴴ * H * eU hH = (eU hH)ᴴ * (eU hH * eD hH * (eU hH)ᴴ) * eU hH := by rw [← hs]
    _ = ((eU hH)ᴴ * eU hH) * eD hH * ((eU hH)ᴴ * eU hH) := by simp only [Matrix.mul_assoc]
    _ = eD hH := by rw [h1, Matrix.one_mul, Matrix.mul_one]

lemma permMatrix_mem (π : Equiv.Perm n) : π.permMatrix ℂ ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one]

lemma diagonal_comp_perm (f : n → ℂ) (π : Equiv.Perm n) :
    diagonal (f ∘ π) = π.permMatrix ℂ * diagonal f * (π.permMatrix ℂ)ᴴ := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Function.comp_apply]
  by_cases hab : a = b
  · subst hab
    simp [Finset.sum_ite_eq', Finset.sum_ite_eq]
  · have : π a ≠ π b := fun h => hab (π.injective h)
    simp [hab, Finset.sum_ite_eq', Finset.sum_ite_eq, this]

lemma sum_norm_sq_row {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (a : n) :
    ∑ l, ‖W a l‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (mul_conjTranspose_self_of_mem hW) a) a
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h
  have e : ∀ l, W a l * star (W a l) = ((‖W a l‖ ^ 2 : ℝ) : ℂ) := fun l => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  exact_mod_cast h

lemma sum_norm_sq_col {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (l : n) :
    ∑ a, ‖W a l‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (conjTranspose_mul_self_of_mem hW) l) l
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h
  have e : ∀ a, star (W a l) * W a l = ((‖W a l‖ ^ 2 : ℝ) : ℂ) := fun a => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e] at h
  exact_mod_cast h

/-- `(W Λ W†)_{aa} = Σ_l |W_{al}|² v_l`. -/
lemma diag_conj_apply (W : Matrix n n ℂ) (v : n → ℝ) (a : n) :
    (W * diagonal (fun l => (v l : ℂ)) * Wᴴ) a a = ((∑ l, ‖W a l‖ ^ 2 * v l : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_right_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **NC Theorem 12.13, "only if"**. -/
theorem unitary_mix_of_hmajorized {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : Majorized hH.eigenvalues₀ hK.eigenvalues₀) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix n n ℂ), (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      (∀ j, U j ∈ unitaryGroup n ℂ) ∧ H = ∑ j, (p j : ℂ) • (U j * K * (U j)ᴴ) := by
  obtain ⟨k, p, σ, hp0, hp1, hx⟩ := exists_sum_of_mem_permHull (mem_permHull_of_majorized h)
  let π : Fin k → Equiv.Perm n := fun j => (eqv n).trans ((σ j).trans (eqv n).symm)
  have hlam : ∀ a, hH.eigenvalues a = ∑ j, p j * hK.eigenvalues (π j a) := by
    intro a
    rw [eigenvalues_eq_comp hH, Function.comp_apply, hx]
    simp [Finset.sum_apply, permMatrix_mulVec, π, eigenvalues_eq_comp hK]
  have hD : eD hH = ∑ j, (p j : ℂ) • ((π j).permMatrix ℂ * eD hK * ((π j).permMatrix ℂ)ᴴ) := by
    simp only [← diagonal_comp_perm]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, hlam]
      push_cast
      rfl
    · simp [diagonal_apply_ne _ hab, Matrix.sum_apply]
  refine ⟨k, p, fun j => eU hH * (π j).permMatrix ℂ * (eU hK)ᴴ, hp0, hp1, fun j => ?_, ?_⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (eU_mem hH) (permMatrix_mem _))
      (conjTranspose_mem (eU_mem hK))
  · calc H = eU hH * eD hH * (eU hH)ᴴ := spectral' hH
      _ = eU hH * (∑ j, (p j : ℂ) • ((π j).permMatrix ℂ * ((eU hK)ᴴ * K * eU hK) *
            ((π j).permMatrix ℂ)ᴴ)) * (eU hH)ᴴ := by rw [hD, eD_eq hK]
      _ = _ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
            conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **NC Theorem 12.13, "if"**. -/
theorem hmajorized_of_unitary_mix {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) {k : ℕ}
    {p : Fin k → ℝ} {U : Fin k → Matrix n n ℂ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hU : ∀ j, U j ∈ unitaryGroup n ℂ) (hHK : H = ∑ j, (p j : ℂ) • (U j * K * (U j)ᴴ)) :
    Majorized hH.eigenvalues₀ hK.eigenvalues₀ := by
  set W : Fin k → Matrix n n ℂ := fun j => (eU hH)ᴴ * U j * eU hK with hWdef
  have hW : ∀ j, W j ∈ unitaryGroup n ℂ := fun j =>
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (conjTranspose_mem (eU_mem hH)) (hU j)) (eU_mem hK)
  -- `Λ(H) = Σ_j p_j W_j Λ(K) W_j†`
  have hD : eD hH = ∑ j, (p j : ℂ) • (W j * eD hK * (W j)ᴴ) := by
    have e1 : ∑ j, (p j : ℂ) • (W j * eD hK * (W j)ᴴ) =
        (eU hH)ᴴ * (∑ j, (p j : ℂ) • (U j * (eU hK * eD hK * (eU hK)ᴴ) * (U j)ᴴ)) * eU hH := by
      simp only [hWdef, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e1, ← spectral' hK, ← hHK, eD_eq hH]
  -- (12.158): `λ(H)_a = Σ_l D_{al} λ(K)_l`
  set Dm : Matrix n n ℝ := Matrix.of fun a l => ∑ j, p j * ‖W j a l‖ ^ 2 with hDmdef
  have hlam : hH.eigenvalues = Dm *ᵥ hK.eigenvalues := by
    funext a
    have h := congrFun (congrFun hD a) a
    simp only [diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diag_conj_apply] at h
    have h' : hH.eigenvalues a = ∑ j, p j * ∑ l, ‖W j a l‖ ^ 2 * hK.eigenvalues l := by
      exact_mod_cast h
    rw [h']
    simp only [hDmdef, mulVec, dotProduct, of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hDm : Dm ∈ doublyStochastic ℝ n := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun a l => ?_, fun a => ?_, fun l => ?_⟩
    · simp only [hDmdef, of_apply]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (sq_nonneg _)
    · simp only [hDmdef, of_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_norm_sq_row (hW _), mul_one, hp1]
    · simp only [hDmdef, of_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_norm_sq_col (hW _), mul_one, hp1]
  -- Birkhoff's theorem (NC Theorem 12.12)
  obtain ⟨w, hw0, hw1, hwD⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hDm
  have hlam0 : hH.eigenvalues₀ = ∑ σ : Equiv.Perm n,
      w σ • (hK.eigenvalues₀ ∘ ((eqv n).symm.trans (σ.trans (eqv n)))) := by
    funext i
    have h1 : hH.eigenvalues₀ i = hH.eigenvalues ((eqv n).symm i) := by
      rw [eigenvalues_eq_comp hH]
      simp
    rw [h1, hlam, ← hwD]
    simp [Matrix.sum_mulVec, Matrix.smul_mulVec, permMatrix_mulVec, Finset.sum_apply,
      eigenvalues_eq_comp hK]
  apply majorized_of_mem_permHull
  rw [hlam0]
  exact (convex_convexHull ℝ _).sum_mem (fun σ _ => hw0 σ) hw1 fun σ _ =>
    subset_convexHull ℝ _ ⟨(eqv n).symm.trans (σ.trans (eqv n)), rfl⟩

end

/-- **NC Theorem 12.13.** -/
theorem theorem13 : Theorem13.{u} := fun _ _ _ _ _ hH hK =>
  ⟨fun ⟨hH', hK', h⟩ => unitary_mix_of_hmajorized hH' hK' h,
    fun ⟨_, _, _, hp0, hp1, hU, hHK⟩ => ⟨hH, hK, hmajorized_of_unitary_mix hH hK hp0 hp1 hU hHK⟩⟩

end QCertBench.LOCC
