import QCertBench.CKSFOURIER.Statement

/-!
# CKSFOURIER: the Fourier terms as a linear combination of unitaries

The numbering `i ↦ (j, k)` of `Defs.lean` is a bijection from `{0, …, J·2K − 1}` to the pairs with `0 ≤ j < J` and
`k ∈ {−K, …, K} ∖ {0}` (`sum_terms`). Since the term `k = 0` of `h` is zero, this gives
* `Σ_i α_iT_i(x) = h(x)` (`sum_coeff_term`, item FOURIER1X's `hFun`);
* `Σ_i α_i = α` (`sum_lcuCoeff`, FOURIER1X's `coeffSum`);
* `α_i > 0` (`lcuCoeff_pos`), and `j < J`, `−K ≤ k ≤ K` (`termJ_lt`, `termK_mem`).
-/

namespace QCertBench.CKSFOURIER

open QCertBench.FOURIER1X Finset

noncomputable section

/-- The `k` of the residue `r = i mod 2K`. -/
def kOfR (K r : ℕ) : ℤ := if r < K then (r : ℤ) - K else (r : ℤ) - K + 1

lemma termK_eq (K i : ℕ) : termK K i = kOfR K (i % (2 * K)) := rfl

lemma termK_ne_zero (K i : ℕ) : termK K i ≠ 0 := by
  unfold termK
  split_ifs with h <;> omega

lemma termJ_lt {J K i : ℕ} (hK : 0 < K) (hi : i < nTerms J K) : termJ K i < J := by
  unfold termJ nTerms at *
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  linarith

lemma termK_mem {K : ℕ} (hK : 0 < K) (i : ℕ) : termK K i ∈ Icc (-(K : ℤ)) K := by
  have h := Nat.mod_lt i (show 0 < 2 * K by omega)
  rw [Finset.mem_Icc]
  unfold termK
  split_ifs with h' <;> omega

/-- The residues `r < 2K` correspond to the `k ≠ 0` with `−K ≤ k ≤ K`. -/
lemma sum_kOfR {M : Type*} [AddCommMonoid M] (K : ℕ) (G : ℤ → M) (hG : G 0 = 0) :
    ∑ r ∈ range (2 * K), G (kOfR K r) = ∑ k ∈ Icc (-(K : ℤ)) K, G k := by
  rw [← Finset.sum_erase _ hG]
  refine Finset.sum_nbij' (kOfR K) (fun k => if k < 0 then (k + K).toNat else (k + K - 1).toNat)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro r hr
    simp only [Finset.mem_range] at hr
    simp only [Finset.mem_erase, Finset.mem_Icc]
    unfold kOfR
    split_ifs <;> omega
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    split_ifs <;> omega
  · intro r hr
    simp only [Finset.mem_range] at hr
    unfold kOfR
    split_ifs <;> omega
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_Icc] at hk
    unfold kOfR
    split_ifs <;> omega

/-- **The numbering is a bijection** onto the pairs `(j, k)`, `j < J`, `k ∈ {−K, …, K} ∖ {0}`: for every `F` with
`F j 0 = 0`, `Σ_{i < J·2K} F(j_i, k_i) = Σ_{j<J} Σ_{k=−K}^{K} F(j, k)`. -/
lemma sum_terms {M : Type*} [AddCommMonoid M] (J K : ℕ) (F : ℕ → ℤ → M) (hF : ∀ j, F j 0 = 0) :
    ∑ i : Fin (nTerms J K), F (termJ K i) (termK K i) =
      ∑ j ∈ range J, ∑ k ∈ Icc (-(K : ℤ)) K, F j k := by
  unfold nTerms
  rw [← (finProdFinEquiv : Fin J × Fin (2 * K) ≃ Fin (J * (2 * K))).sum_comp, Fintype.sum_prod_type,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_kOfR K (F j) (hF j), Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr := r.isLt
  have hJ : termJ K (finProdFinEquiv (j, r)) = j := by
    unfold termJ
    rw [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have hKk : termK K (finProdFinEquiv (j, r)) = kOfR K r := by
    rw [termK_eq, finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hJ, hKk]

lemma abs_mul_sign (k : ℤ) {Δz : ℝ} (hz : 0 < Δz) :
    |gridZ Δz k| * (k.sign : ℝ) = gridZ Δz k := by
  unfold gridZ
  rcases lt_trichotomy k 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg (mul_neg_of_neg_of_pos (by exact_mod_cast h) hz)]
    push_cast; ring
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h, abs_of_pos (mul_pos (by exact_mod_cast h) hz)]
    push_cast; ring

/-- **`Σ_i α_iT_i(x) = h(x)`** (item FOURIER1X's `hFun`). -/
lemma sum_coeff_term (J K : ℕ) (Δy Δz : ℝ) (hz : 0 < Δz) (x : ℝ) :
    ∑ i : Fin (nTerms J K), (lcuCoeff K Δy Δz i : ℂ) * lcuTerm K Δy Δz i x = hFun J K Δy Δz x := by
  set F : ℕ → ℤ → ℂ := fun j k => Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) * ((Δy : ℂ) *
      ((Δz : ℂ) * (gridZ Δz k : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) *
        Complex.exp (-Complex.I * ((x * gridY Δy j * gridZ Δz k : ℝ) : ℂ)))) with hF
  have hterm : ∀ i : ℕ, (lcuCoeff K Δy Δz i : ℂ) * lcuTerm K Δy Δz i x = F (termJ K i) (termK K i) := by
    intro i
    have hs := abs_mul_sign (termK K i) hz
    have hs' : ((|gridZ Δz (termK K i)| : ℝ) : ℂ) * ((termK K i).sign : ℂ) = (gridZ Δz (termK K i) : ℂ) := by
      exact_mod_cast hs
    have hπ : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    simp only [hF, lcuCoeff, lcuTerm, simTime]
    rw [← hs']
    push_cast
    field_simp
  have h0 : ∀ j, F j 0 = 0 := fun j => by simp [hF, gridZ]
  simp_rw [show ∀ i : Fin (nTerms J K), (lcuCoeff K Δy Δz i : ℂ) * lcuTerm K Δy Δz i x =
    F (termJ K i) (termK K i) from fun i => hterm i]
  rw [sum_terms J K F h0, hFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- **`Σ_i α_i = α`** (item FOURIER1X's `coeffSum`). -/
lemma sum_lcuCoeff (J K : ℕ) (Δy Δz : ℝ) :
    ∑ i : Fin (nTerms J K), lcuCoeff K Δy Δz i = coeffSum J K Δy Δz := by
  set F : ℕ → ℤ → ℝ := fun _ k => 1 / Real.sqrt (2 * Real.pi) *
      (Δy * (Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2))) with hF
  have h0 : ∀ j, F j 0 = 0 := fun j => by simp [hF, gridZ]
  have hterm : ∀ i : Fin (nTerms J K), lcuCoeff K Δy Δz i = F (termJ K i) (termK K i) := by
    intro i
    simp only [hF, lcuCoeff]
    ring
  simp_rw [hterm]
  rw [sum_terms J K F h0, coeffSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- **`α_i > 0`**: every kept term has `k ≠ 0`. -/
lemma lcuCoeff_pos {K : ℕ} {Δy Δz : ℝ} (hy : 0 < Δy) (hz : 0 < Δz) (i : ℕ) : 0 < lcuCoeff K Δy Δz i := by
  have hk := termK_ne_zero K i
  have habs : 0 < |gridZ Δz (termK K i)| := by
    unfold gridZ
    exact abs_pos.2 (mul_ne_zero (by exact_mod_cast hk) hz.ne')
  unfold lcuCoeff
  have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

end

end QCertBench.CKSFOURIER
