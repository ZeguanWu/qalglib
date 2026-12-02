import QCertBench.SK.Basic
import QCertBench.DFT.Proof

/-!
# SK: DN05 Lemma 2 (a traceless Hermitian matrix as a commutator)

DN05's proof, Eqs. (26)–(31). In the basis `Q = P W`, with `P` diagonalizing `H` (Mathlib's
spectral theorem) and `W` the Fourier matrix (item DFT's `dft d`, unitary), `H'' = Q† H Q` has zero
diagonal (27). With `G'' = diag(−(d−1)/2, …, (d−1)/2)` and `F''_jk = iH''_jk/(G''_kk − G''_jj)`
(`j ≠ k`, (28)), `[F'', G''] = iH''`, `|F''_jk| ≤ |H''_jk|`, so
`‖F''‖² ≤ Σ|F''_jk|² ≤ Σ|H''_jk|² ≤ d‖H‖²` ((29)–(31), with `‖F‖ ≤ √d ‖H‖`; DN05 prints
`√(d‖H‖)`, issue SK-4) and `‖G''‖ ≤ (d−1)/2`. Conjugating back by `Q` and rescaling `F ↦ tF`,
`G ↦ G/t` gives (25).
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

/-- The operator norm is at most the Frobenius norm (DN05 (29), first inequality). -/
theorem norm_le_frob (A : Mat d) : ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(toEuclideanLin A x) i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
    change ‖(A *ᵥ x.ofLp) i‖ ≤ _
    simp only [mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖x j‖)
  calc ‖(toEuclideanLin A x) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖x j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- The Frobenius norm squared is at most `d ‖A‖²` (DN05 (31)). -/
theorem frob_le (A : Mat d) : ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ d * ‖A‖ ^ 2 := by
  rw [Finset.sum_comm]
  have hcol : ∀ j, ∑ i, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    intro j
    have h := l2_opNorm_mulVec A (EuclideanSpace.single j 1)
    have hs : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp only [EuclideanSpace.single]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp
    rw [hs, mul_one] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h'
    convert h' using 2 with i
    congr 1
    simp
  calc ∑ j, ∑ i, ‖A i j‖ ^ 2 ≤ ∑ _j : Fin d, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = d * ‖A‖ ^ 2 := by simp

/-- `‖A‖ ≤ √d ‖B‖` when every entry of `A` is at most the corresponding entry of `B`. -/
theorem norm_le_of_entries {A B : Mat d} (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) :
    ‖A‖ ≤ Real.sqrt d * ‖B‖ := by
  refine (norm_le_frob A).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg B), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (frob_le B)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i j) 2

/-- The unitary basis change of DN05 (26)–(27): a traceless Hermitian `H` has, in the basis
`Q = P W` (`P` diagonalizing `H`, `W` the Fourier matrix), zero diagonal. -/
theorem exists_basis_zero_diag {H : Mat d} (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃ Q : Mat d, Q ∈ unitaryGroup (Fin d) ℂ ∧ ∀ j, (Qᴴ * H * Q) j j = 0 := by
  set P : Mat d := (hH.eigenvectorUnitary : Mat d) with hP
  have uP : P ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have uW : DFT.dft d ∈ unitaryGroup (Fin d) ℂ := DFT.unitary d
  have hspec : H = P * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Pᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [hP, star_eq_conjTranspose]
  refine ⟨P * DFT.dft d, mul_mem uP uW, fun j => ?_⟩
  have hred : (P * DFT.dft d)ᴴ * H * (P * DFT.dft d) =
      (DFT.dft d)ᴴ * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * DFT.dft d := by
    conv_lhs => rw [hspec]
    rw [conjTranspose_mul]
    have h1 := conjTranspose_mul_self uP
    calc (DFT.dft d)ᴴ * Pᴴ * (P * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Pᴴ) *
          (P * DFT.dft d)
        = (DFT.dft d)ᴴ * (Pᴴ * P) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Pᴴ * P) *
            DFT.dft d := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one, Matrix.mul_one]
  rw [hred]
  have hent : ∀ k, star (DFT.dft d k j) * DFT.dft d k j = ((1 / d : ℝ) : ℂ) := by
    intro k
    rw [Complex.star_def, Complex.conj_mul', DFT.entryMagnitude d k j]
    push_cast
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  have htr' : ∑ k, (RCLike.ofReal (hH.eigenvalues k) : ℂ) = 0 := by
    rw [← htr, hH.trace_eq_sum_eigenvalues]
  rw [mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, Function.comp_apply]
  calc ∑ k, star (DFT.dft d k j) * (RCLike.ofReal (hH.eigenvalues k) : ℂ) * DFT.dft d k j
      = ∑ k, ((1 / d : ℝ) : ℂ) * (RCLike.ofReal (hH.eigenvalues k) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hent k]; ring
    _ = 0 := by rw [← Finset.mul_sum, htr', mul_zero]

/-- The diagonal of `G''`: `g_j = j − (d−1)/2`. -/
def gdiag (d : ℕ) (j : Fin d) : ℝ := (j : ℝ) - ((d : ℝ) - 1) / 2

theorem gdiag_sub_ne {j k : Fin d} (h : j ≠ k) : gdiag d k - gdiag d j ≠ 0 := by
  unfold gdiag
  intro h'
  apply h
  ext
  have : (k : ℝ) = j := by linarith
  exact_mod_cast this.symm

theorem one_le_abs_gdiag_sub {j k : Fin d} (h : j ≠ k) : 1 ≤ |gdiag d k - gdiag d j| := by
  unfold gdiag
  have hne : (j : ℕ) ≠ k := fun h' => h (Fin.ext h')
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith

/-- DN05 (28): `F''_jk = iH''_jk/(g_k − g_j)` off the diagonal and `0` on it. -/
def fmat (H : Mat d) : Mat d :=
  Matrix.of fun j k => if j = k then 0 else Complex.I * H j k / ((gdiag d k - gdiag d j : ℝ) : ℂ)

/-- DN05 (28): `G'' = diag(g_1, …, g_d)`. -/
def gmat (d : ℕ) : Mat d := diagonal fun j => ((gdiag d j : ℝ) : ℂ)

theorem gmat_isHermitian : (gmat d).IsHermitian := by
  rw [IsHermitian, gmat, diagonal_conjTranspose]
  congr 1; ext j; simp [Complex.conj_ofReal]

theorem fmat_isHermitian {H : Mat d} (hH : H.IsHermitian) : (fmat H).IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, fmat, of_apply]
  by_cases h : j = k
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_div₀, star_mul', ← hH.apply j k]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hne : ((gdiag d k - gdiag d j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast gdiag_sub_ne h
    have hne' : ((gdiag d j - gdiag d k : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast gdiag_sub_ne (Ne.symm h)
    field_simp
    push_cast
    ring

theorem fmat_comm {H : Mat d} (hdiag : ∀ j, H j j = 0) :
    fmat H * gmat d - gmat d * fmat H = Complex.I • H := by
  ext j k
  simp only [Matrix.sub_apply, gmat, mul_diagonal, diagonal_mul, fmat, of_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : j = k
  · subst h; simp [hdiag]
  · rw [ite_eq_right h]
    have hne : ((gdiag d k - gdiag d j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast gdiag_sub_ne h
    field_simp
    push_cast
    ring

theorem norm_fmat_entry_le (H : Mat d) (j k : Fin d) : ‖fmat H j k‖ ≤ ‖H j k‖ := by
  simp only [fmat, of_apply]
  by_cases h : j = k
  · rw [ite_eq_left h, norm_zero]; exact norm_nonneg _
  · rw [ite_eq_right h, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact div_le_self (norm_nonneg _) (one_le_abs_gdiag_sub h)

theorem norm_gmat_le (hd : 1 ≤ d) : ‖gmat d‖ ≤ ((d : ℝ) - 1) / 2 := by
  rw [gmat, l2_opNorm_diagonal]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, gdiag, abs_le]
  have hj : (j : ℝ) + 1 ≤ d := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  constructor <;> linarith

/-- The construction before rescaling: Hermitian `F, G` with `[F, G] = iH`,
`‖F‖ ≤ √d ‖H‖` and `‖G‖ ≤ (d−1)/2`. -/
theorem exists_comm_unscaled (hd : 1 ≤ d) {H : Mat d} (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃ F G : Mat d, F.IsHermitian ∧ G.IsHermitian ∧ F * G - G * F = Complex.I • H ∧
      ‖F‖ ≤ Real.sqrt d * ‖H‖ ∧ ‖G‖ ≤ ((d : ℝ) - 1) / 2 := by
  obtain ⟨Q, uQ, hdiag⟩ := exists_basis_zero_diag hH htr
  set H'' := Qᴴ * H * Q with hH''
  have hH''h : H''.IsHermitian := by
    rw [IsHermitian, hH'', conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  have hQQ := mul_conjTranspose_self uQ
  have hQQ' := conjTranspose_mul_self uQ
  refine ⟨Q * fmat H'' * Qᴴ, Q * gmat d * Qᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (fmat_isHermitian hH''h).eq, Matrix.mul_assoc]
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      gmat_isHermitian.eq, Matrix.mul_assoc]
  · have hc := fmat_comm hdiag
    calc Q * fmat H'' * Qᴴ * (Q * gmat d * Qᴴ) - Q * gmat d * Qᴴ * (Q * fmat H'' * Qᴴ)
        = Q * fmat H'' * (Qᴴ * Q) * gmat d * Qᴴ - Q * gmat d * (Qᴴ * Q) * fmat H'' * Qᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Q * (fmat H'' * gmat d - gmat d * fmat H'') * Qᴴ := by
          rw [hQQ']; simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Complex.I • ((Q * Qᴴ) * H * (Q * Qᴴ)) := by
          rw [hc, hH'', Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = Complex.I • H := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
  · calc ‖Q * fmat H'' * Qᴴ‖ ≤ ‖Q * fmat H''‖ :=
          norm_mul_unitary_le _ (conjTranspose_mem_unitary uQ)
      _ ≤ ‖fmat H''‖ := norm_unitary_mul_le _ uQ
      _ ≤ Real.sqrt d * ‖H''‖ := norm_le_of_entries (norm_fmat_entry_le H'')
      _ ≤ Real.sqrt d * ‖H‖ := by
          gcongr
          calc ‖Qᴴ * H * Q‖ ≤ ‖Qᴴ * H‖ := norm_mul_unitary_le _ uQ
            _ ≤ ‖H‖ := norm_unitary_mul_le _ (conjTranspose_mem_unitary uQ)
  · calc ‖Q * gmat d * Qᴴ‖ ≤ ‖Q * gmat d‖ :=
          norm_mul_unitary_le _ (conjTranspose_mem_unitary uQ)
      _ ≤ ‖gmat d‖ := norm_unitary_mul_le _ uQ
      _ ≤ _ := norm_gmat_le hd

/-- `√(√x) = x^{1/4}` for `x ≥ 0`. -/
theorem sqrt_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

/-- **DN05 Lemma 2, Eqs. (24)–(25).** -/
theorem lemma2 : Lemma2 := by
  intro d H hH htr
  have hk0 : 0 ≤ (d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2) := by positivity
  by_cases hH0 : H = 0
  · refine ⟨0, 0, isHermitian_zero, isHermitian_zero, by simp [hH0], ?_, ?_⟩ <;>
      simp [hH0]
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; exact absurd (Subsingleton.elim H 0) hH0
    · exact h
  obtain ⟨F, G, hF, hG, hFG, nF, nG⟩ := exists_comm_unscaled hd hH htr
  have hIH : Complex.I • H ≠ 0 := by
    intro h; apply hH0; simpa [Complex.I_ne_zero] using h
  have hF0 : F ≠ 0 := by intro h; apply hIH; rw [← hFG, h]; simp
  have hG0 : G ≠ 0 := by intro h; apply hIH; rw [← hFG, h]; simp
  have ha : 0 < ‖F‖ := norm_pos_iff.2 hF0
  have hb : 0 < ‖G‖ := norm_pos_iff.2 hG0
  set t := Real.sqrt (‖G‖ / ‖F‖) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (div_pos hb ha)
  have ht2 : t ^ 2 = ‖G‖ / ‖F‖ := Real.sq_sqrt (div_pos hb ha).le
  have hM : ‖F‖ * ‖G‖ ≤ (Real.sqrt d * ‖H‖) * (((d : ℝ) - 1) / 2) :=
    mul_le_mul nF nG hb.le (by positivity)
  have hbound : Real.sqrt (‖F‖ * ‖G‖) ≤
      (d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖ := by
    calc Real.sqrt (‖F‖ * ‖G‖) ≤ Real.sqrt ((Real.sqrt d * ‖H‖) * (((d : ℝ) - 1) / 2)) :=
          Real.sqrt_le_sqrt hM
      _ = Real.sqrt (Real.sqrt d) * Real.sqrt (((d : ℝ) - 1) / 2) * Real.sqrt ‖H‖ := by
          rw [mul_comm (Real.sqrt d) ‖H‖, mul_assoc, Real.sqrt_mul (norm_nonneg _),
            Real.sqrt_mul (Real.sqrt_nonneg _)]
          ring
      _ = _ := by rw [sqrt_sqrt_eq_rpow (Nat.cast_nonneg _)]
  refine ⟨((t : ℝ) : ℂ) • F, ((t⁻¹ : ℝ) : ℂ) • G, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_smul, hF.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [IsHermitian, conjTranspose_smul, hG.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (((t⁻¹ : ℝ) : ℂ)), ← smul_sub, ← hFG]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ ht0.ne', Complex.ofReal_one, one_smul]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    refine le_trans (le_of_eq ?_) hbound
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    refine (calc t * ‖F‖ * (t * ‖F‖) = t ^ 2 * ‖F‖ ^ 2 := by ring
      _ = ‖G‖ / ‖F‖ * ‖F‖ ^ 2 := by rw [ht2]
      _ = ‖F‖ * ‖G‖ := by field_simp).symm
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
    refine le_trans (le_of_eq ?_) hbound
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    refine (calc t⁻¹ * ‖G‖ * (t⁻¹ * ‖G‖) = ‖G‖ ^ 2 / t ^ 2 := by field_simp
      _ = ‖G‖ ^ 2 / (‖G‖ / ‖F‖) := by rw [ht2]
      _ = ‖F‖ * ‖G‖ := by field_simp).symm

end

end QCertBench.SK
