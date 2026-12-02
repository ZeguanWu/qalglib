import QCertBench.QDLBM.Statement
import QCertBench.DLBMINEXACT.Main

/-!
# QDLBM: Eq. (3), the sine identity, Lemma 3.5 and Proposition 3.4

With `a = S⁻¹AᵀΔy` and `w = S⁻¹AᵀΔȳ`:
* `dot_nesMatrix`: `(AS⁻²Aᵀv)ᵀw' = (S⁻¹Aᵀv)ᵀ(S⁻¹Aᵀw')`, and `r_p = μAS⁻²AᵀΔy` (the NES), so
  `λ* = aᵀw/‖w‖²` (`lamStar_eq_ratio`);
* `sum_sq_sub_smul`: `‖a − λw‖² = ‖a‖² − 2λaᵀw + λ²‖w‖²`, hence Eq. (3) and the sine identity
  `‖a − λ*w‖ = ‖a‖ sin∠(a, w)` (`sin_core_real`);
* `quad_of_decomp`, `le_rayleigh`, `rayleigh_le`: for a symmetric `M = U diag(λ) Uᵀ` (Mathlib's
  spectral theorem), `λ_min‖x‖² ≤ xᵀMx ≤ λ_max‖x‖²`;
* Lemma 3.5 from the weighted Cauchy–Schwarz inequality `(uᵀMv)² ≤ (uᵀMu)(vᵀMv)`;
* Proposition 3.4: with `u = Δy/‖Δy‖`, `Δȳ = u + E`, `â = S⁻¹Aᵀu`, `e = S⁻¹AᵀE`:
  `‖â‖² ≥ λ_min`, `‖e‖² ≤ λ_max‖E‖² ≤ (0.005/1.995)²λ_min`, so `‖e‖ ≤ γ‖â‖` with `γ = 1/399`, and
  `cos∠ ≥ (‖â‖² − ‖â‖‖e‖)/(‖â‖(‖â‖ + ‖e‖)) ≥ (1 − γ)/(1 + γ) = 0.995`, so `sin∠ ≤ 0.1`. (The source's
  third "=" in the display for `cos ψ` is this "≥", QDLBM-7.)
-/

namespace QCertBench.QDLBM

open Matrix QCertBench.CENTRALPATH QCertBench.DLBMINEXACT

noncomputable section

variable {m n d : ℕ}

/-! ## `S⁻¹Aᵀ` and the NES matrix -/

section Vec

variable {A : Matrix (Fin m) (Fin n) ℝ} {s : Fin n → ℝ}

lemma sAt_sub_smul (v w : Fin m → ℝ) (l : ℝ) :
    sAt A s (v - l • w) = fun j => sAt A s v j - l * sAt A s w j := by
  funext j
  simp only [sAt, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma sAt_add (v w : Fin m → ℝ) : sAt A s (v + w) = fun j => sAt A s v j + sAt A s w j := by
  funext j
  simp only [sAt, mulVec_add, Pi.add_apply]
  ring

lemma sAt_smul (l : ℝ) (v : Fin m → ℝ) : sAt A s (l • v) = fun j => l * sAt A s v j := by
  funext j
  simp only [sAt, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma sAt_zero : sAt A s 0 = 0 := by
  funext j
  simp [sAt]

/-- `(AS⁻²Aᵀv)ᵀw = (S⁻¹Aᵀv)ᵀ(S⁻¹Aᵀw)`. -/
lemma dot_nesMatrix (v w : Fin m → ℝ) :
    (nesMatrix A s *ᵥ v) ⬝ᵥ w = ∑ j, sAt A s v j * sAt A s w j := by
  rw [nesMatrix_mulVec, mulVec_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sAt]
  ring

lemma quad_nesMatrix (v : Fin m → ℝ) : v ⬝ᵥ (nesMatrix A s *ᵥ v) = ∑ j, sAt A s v j ^ 2 := by
  rw [dotProduct_comm, dot_nesMatrix]
  exact Finset.sum_congr rfl fun j _ => (sq _).symm

lemma norm2_zero_fn : norm2 (0 : Fin n → ℝ) = 0 := by
  simp [norm2]

lemma sum_sAt_sq_pos (hA : A.rank = m) (hs : EntrywisePos s) {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < ∑ j, sAt A s v j ^ 2 := by
  rcases (sum_sq_nonneg (sAt A s v)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (sAt A s v j)).1 h.symm
    apply hv
    apply transpose_mulVec_eq_zero hA
    funext j
    have hj := hterm j (Finset.mem_univ j)
    have hsj : s j ≠ 0 := (hs j).ne'
    simp only [sAt, pow_eq_zero_iff (two_ne_zero), div_eq_zero_iff] at hj
    rcases hj with hj | hj
    · simpa using hj
    · exact absurd hj hsj

lemma nesMatrix_posDef (hA : A.rank = m) (hs : EntrywisePos s) : (nesMatrix A s).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (nesMatrix_isHermitian A s) fun x hx => ?_
  rw [star_trivial, quad_nesMatrix]
  exact sum_sAt_sq_pos hA hs hx

variable {b : Fin m → ℝ} {μ : ℝ}

lemma proximity_eq_sAt : proximity A b μ s = norm2 (sAt A s (newtonDy A b μ s)) := by
  unfold proximity norm2
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [scaledStep, newtonDs, sAt, Pi.neg_apply]
  ring

lemma relErr_eq_sAt (l : ℝ) (dyb : Fin m → ℝ) :
    relErr A s (l • dyb - newtonDy A b μ s) =
      norm2 (fun j => sAt A s (newtonDy A b μ s) j - l * sAt A s dyb j) := by
  unfold relErr norm2
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [errS, sAt, mulVec_sub, mulVec_smul, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- `r_p = μ AS⁻²AᵀΔy`, the NES. -/
lemma rp_eq_smul (hA : A.rank = m) (hs : EntrywisePos s) (hμ : 0 < μ) :
    rp A b μ s = μ • (nesMatrix A s *ᵥ newtonDy A b μ s) := by
  rw [nes_newtonDy hA hs, smul_smul, mul_one_div_cancel hμ.ne', one_smul]

/-- `λ* = aᵀw/‖w‖²` (and `0` when `w = 0`). -/
lemma lamStar_eq_ratio (hA : A.rank = m) (hs : EntrywisePos s) (hμ : 0 < μ) (dyb : Fin m → ℝ) :
    lamStar A b μ s dyb =
      (∑ j, sAt A s (newtonDy A b μ s) j * sAt A s dyb j) / ∑ j, sAt A s dyb j ^ 2 := by
  rw [lamStar, rp_eq_smul hA hs hμ, smul_dotProduct, dot_nesMatrix, norm2_sq, smul_eq_mul,
    mul_div_mul_left _ _ hμ.ne']

end Vec

/-! ## Sums -/

lemma sum_sq_sub_smul (a w : Fin n → ℝ) (l : ℝ) :
    ∑ j, (a j - l * w j) ^ 2 = ∑ j, a j ^ 2 - 2 * l * ∑ j, a j * w j + l ^ 2 * ∑ j, w j ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sin_angleV (u v : Fin n → ℝ) :
    Real.sin (angleV u v) = Real.sqrt (1 - ((∑ j, u j * v j) / (norm2 u * norm2 v)) ^ 2) := by
  unfold angleV InnerProductGeometry.angle
  rw [Real.sin_arccos, ← norm2_eq_norm, ← norm2_eq_norm, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [Finset.sum_congr rfl fun j _ => mul_comm (v j) (u j)]

lemma sin_core_real (Aa P W : ℝ) (hA0 : 0 ≤ Aa) (hW0 : 0 ≤ W) (hcs : P ^ 2 ≤ Aa * W) :
    Real.sqrt (Aa - 2 * (P / W) * P + (P / W) ^ 2 * W) =
      Real.sqrt Aa * Real.sqrt (1 - (P / (Real.sqrt Aa * Real.sqrt W)) ^ 2) := by
  rcases hW0.eq_or_lt with hW | hW
  · have hP : P = 0 := by
      rw [← hW, mul_zero] at hcs
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hcs (sq_nonneg P))
    rw [← hW, hP]
    simp
  · rcases hA0.eq_or_lt with hA | hA
    · have hP : P = 0 := by
        rw [← hA, zero_mul] at hcs
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hcs (sq_nonneg P))
      rw [← hA, hP]
      simp
    · have h1 : (P / (Real.sqrt Aa * Real.sqrt W)) ^ 2 = P ^ 2 / (Aa * W) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hW0]
      rw [h1, ← Real.sqrt_mul hA0]
      congr 1
      field_simp
      ring

/-- `‖a − λ*w‖ = ‖a‖ sin∠(a, w)` with `λ* = aᵀw/‖w‖²`. -/
lemma sin_core (a w : Fin n → ℝ) :
    norm2 (fun j => a j - (∑ i, a i * w i) / (∑ i, w i ^ 2) * w j) =
      norm2 a * Real.sin (angleV a w) := by
  rw [sin_angleV, norm2, sum_sq_sub_smul]
  unfold norm2
  exact sin_core_real _ _ _ (sum_sq_nonneg a) (sum_sq_nonneg w)
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-! ## Eq. (3) and the sine identity -/

/-- **The claim `Eq3`.** -/
theorem eq3 : Eq3 := by
  intro m n A b μ s dyb hA hμ hs hdyb
  have hW := sum_sAt_sq_pos hA hs hdyb
  have hlam := lamStar_eq_ratio (b := b) hA hs hμ dyb
  have key : ∀ l : ℝ, ∑ j, sAt A s (newtonDy A b μ s - l • dyb) j ^ 2 =
      ∑ j, sAt A s (newtonDy A b μ s - lamStar A b μ s dyb • dyb) j ^ 2 +
        (l - lamStar A b μ s dyb) ^ 2 * ∑ j, sAt A s dyb j ^ 2 := by
    intro l
    rw [sAt_sub_smul, sAt_sub_smul]
    simp only
    rw [sum_sq_sub_smul, sum_sq_sub_smul, hlam]
    field_simp
    ring
  have hle : ∀ l : ℝ, ∑ j, sAt A s (newtonDy A b μ s - lamStar A b μ s dyb • dyb) j ^ 2 ≤
      ∑ j, sAt A s (newtonDy A b μ s - l • dyb) j ^ 2 := fun l => by
    rw [key l]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hW.le)
  refine ⟨fun l => Real.sqrt_le_sqrt (hle l), fun l hl => ?_, ?_, ?_⟩
  · unfold norm2 at hl
    rw [Real.sqrt_le_sqrt_iff (sum_sq_nonneg _), key l] at hl
    have h0 : (l - lamStar A b μ s dyb) ^ 2 * ∑ j, sAt A s dyb j ^ 2 ≤ 0 := by linarith
    have h1 : (l - lamStar A b μ s dyb) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_left (by linarith) hW
    have h2 : (l - lamStar A b μ s dyb) ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h2)
  · rw [hlam]
    simp only [dotProduct, sq]
  · rw [hlam, dot_nesMatrix, norm2_sq]

/-- **The claim `SinIdentity`.** -/
theorem sinIdentity : SinIdentity := by
  intro m n A b μ s dyb hA hμ hs
  rw [relErr_eq_sAt, proximity_eq_sAt, lamStar_eq_ratio hA hs hμ]
  exact sin_core _ _

/-! ## Symmetric matrices: the Rayleigh bounds -/

section Rayleigh

variable {M : Matrix (Fin d) (Fin d) ℝ}

lemma quad_of_decomp {U : Matrix (Fin d) (Fin d) ℝ} {ev : Fin d → ℝ}
    (hspec : M = U * diagonal ev * Uᵀ) (x y : Fin d → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = ∑ i, ev i * (Uᵀ *ᵥ x) i * (Uᵀ *ᵥ y) i := by
  rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, mulVec_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

lemma sum_sq_of_orth {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) (x : Fin d → ℝ) :
    ∑ i, (Uᵀ *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  have h : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [mulVec_dotProduct, transpose_transpose, mulVec_mulVec, hU, one_mulVec]
  simpa [dotProduct, sq] using h

lemma spectral_real (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) * diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  exact h

lemma orth_real (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

lemma le_rayleigh (hM : M.IsHermitian) (x : Fin d → ℝ) :
    (⨅ i, hM.eigenvalues i) * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [quad_of_decomp (spectral_real hM), ← sum_sq_of_orth (orth_real hM), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := ciInf_le (Set.finite_range hM.eigenvalues).bddBelow i
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma rayleigh_le (hM : M.IsHermitian) (x : Fin d → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ (⨆ i, hM.eigenvalues i) * ∑ i, x i ^ 2 := by
  rw [quad_of_decomp (spectral_real hM), ← sum_sq_of_orth (orth_real hM), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := le_ciSup (Set.finite_range hM.eigenvalues).bddAbove i
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma lmin_pos [Nonempty (Fin d)] (hM : M.PosDef) : 0 < ⨅ i, hM.isHermitian.eigenvalues i := by
  obtain ⟨i0, hi0⟩ := Finite.exists_min hM.isHermitian.eigenvalues
  exact lt_of_lt_of_le (hM.eigenvalues_pos i0) (le_ciInf hi0)

lemma lmin_le_lmax [Nonempty (Fin d)] (hM : M.IsHermitian) :
    (⨅ i, hM.eigenvalues i) ≤ ⨆ i, hM.eigenvalues i :=
  ciInf_le_ciSup (Set.finite_range _).bddBelow (Set.finite_range _).bddAbove

/-- The weighted Cauchy–Schwarz inequality `(xᵀMy)² ≤ (xᵀMx)(yᵀMy)` for positive semidefinite
`M`. -/
lemma quad_cs (hM : M.IsHermitian) (hpos : ∀ i, 0 ≤ hM.eigenvalues i) (x y : Fin d → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  rw [quad_of_decomp (spectral_real hM), quad_of_decomp (spectral_real hM),
    quad_of_decomp (spectral_real hM)]
  set U : Matrix (Fin d) (Fin d) ℝ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (hM.eigenvalues i) * (Uᵀ *ᵥ x) i)
    (fun i => Real.sqrt (hM.eigenvalues i) * (Uᵀ *ᵥ y) i)
  have e : ∀ i, Real.sqrt (hM.eigenvalues i) ^ 2 = hM.eigenvalues i := fun i =>
    Real.sq_sqrt (hpos i)
  convert h using 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-((Uᵀ *ᵥ x) i * (Uᵀ *ᵥ y) i)) * e i
  · refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-((Uᵀ *ᵥ x) i * (Uᵀ *ᵥ x) i)) * e i
  · refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-((Uᵀ *ᵥ y) i * (Uᵀ *ᵥ y) i)) * e i

end Rayleigh

/-! ## Lemma 3.5 -/

lemma nonempty_of_norm2 {u : Fin d → ℝ} (hu : norm2 u = 1) : Nonempty (Fin d) := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    simp [norm2] at hu
  · exact ⟨⟨0, h⟩⟩

lemma sum_sq_of_norm2 {u : Fin d → ℝ} (hu : norm2 u = 1) : ∑ i, u i ^ 2 = 1 := by
  rw [← norm2_sq, hu, one_pow]

/-- **The claim `Lemma35`.** -/
theorem lemma35 : Lemma35 := by
  intro d M hM u v γ₁ γ₂ hu hv hγ₁ hγ hγ₂ hγ₂1
  have := nonempty_of_norm2 hu
  set L := ⨅ i, hM.isHermitian.eigenvalues i with hL
  set H := ⨆ i, hM.isHermitian.eigenvalues i with hH'
  have hLpos : 0 < L := lmin_pos hM
  have hLH : L ≤ H := lmin_le_lmax hM.isHermitian
  have hHpos : 0 < H := lt_of_lt_of_le hLpos hLH
  have hev : ∀ i, 0 ≤ hM.isHermitian.eigenvalues i := fun i => (hM.eigenvalues_pos i).le
  set q := u ⬝ᵥ (M *ᵥ u)
  set r := v ⬝ᵥ (M *ᵥ v)
  set p := u ⬝ᵥ (M *ᵥ v)
  have hq : L ≤ q := by
    have := le_rayleigh hM.isHermitian u
    rwa [sum_sq_of_norm2 hu, mul_one] at this
  have hr : r ≤ H := by
    have := rayleigh_le hM.isHermitian v
    rwa [sum_sq_of_norm2 hv, mul_one] at this
  have hr0 : 0 ≤ r := by
    have := le_rayleigh hM.isHermitian v
    rw [sum_sq_of_norm2 hv, mul_one] at this
    linarith
  have hcs : p ^ 2 ≤ q * r := quad_cs hM.isHermitian hev u v
  -- `|p| ≤ √q √H`
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have hsH : Real.sqrt H ^ 2 = H := Real.sq_sqrt hHpos.le
  have hsL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  have hp : -(Real.sqrt q * Real.sqrt H) ≤ p := by
    have h1 : p ^ 2 ≤ (Real.sqrt q * Real.sqrt H) ^ 2 := by
      rw [mul_pow, hsq, hsH]
      exact hcs.trans (mul_le_mul_of_nonneg_left hr (by linarith))
    exact (abs_le.1 (abs_le_of_sq_le_sq' h1 (by positivity) |>.elim
      (fun a b => abs_le.2 ⟨a, b⟩))).1
  -- `γ₁√H ≤ γ₂√L`
  have hκ : condNum hM.isHermitian = H / L := rfl
  have hγH : γ₁ * Real.sqrt H ≤ γ₂ * Real.sqrt L := by
    rw [hκ, Real.sqrt_div hHpos.le] at hγ
    have hsHpos : 0 < Real.sqrt H := Real.sqrt_pos.2 hHpos
    have hsLpos : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
    rw [div_div_eq_mul_div, le_div_iff₀ hsHpos] at hγ
    linarith
  have hsqL : Real.sqrt L ≤ Real.sqrt q := Real.sqrt_le_sqrt hq
  have hsq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hsL0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  -- `γ₁p + q ≥ √q(√q − γ₁√H) ≥ 0`
  have h1 : γ₁ * p ≥ -(γ₁ * (Real.sqrt q * Real.sqrt H)) := by nlinarith
  have h2 : 0 ≤ Real.sqrt q - γ₁ * Real.sqrt H := by nlinarith
  nlinarith [mul_nonneg hsq0 h2]

/-! ## Proposition 3.4 -/

/-- The sine bound of Proposition 3.4. -/
lemma sin_bound {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {μ : ℝ} {s : Fin n → ℝ}
    {dyb : Fin m → ℝ} (hA : A.rank = m) (hs : EntrywisePos s)
    (hdy : newtonDy A b μ s ≠ 0) (hacc : norm2 (dyb - unitDy A b μ s) ≤ qAcc A s) :
    Real.sin (angleV (sAt A s (newtonDy A b μ s)) (sAt A s dyb)) ≤ 1 / 10 := by
  set dy := newtonDy A b μ s with hdydef
  have hne : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hdy (funext fun i => (IsEmpty.false i).elim)
  have hPD := nesMatrix_posDef hA hs
  set hM := nesMatrix_isHermitian A s
  set L := ⨅ i, hM.eigenvalues i with hLdef
  set H := ⨆ i, hM.eigenvalues i with hHdef
  have hLpos : 0 < L := lmin_pos hPD
  have hHpos : 0 < H := lt_of_lt_of_le hLpos (lmin_le_lmax hM)
  -- `N = ‖Δy‖`, `u = Δy/N`
  have hN2 : 0 < ∑ i, dy i ^ 2 := by
    rcases (sum_sq_nonneg dy).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hdy
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (dy j)).1 h.symm i
        (Finset.mem_univ i)
      simpa using this
  set N := norm2 dy with hNdef
  have hNpos : 0 < N := Real.sqrt_pos.2 hN2
  have hNsq : N ^ 2 = ∑ i, dy i ^ 2 := norm2_sq dy
  set u := unitDy A b μ s with hudef
  have hu : u = (1 / N) • dy := rfl
  have hu2 : ∑ i, u i ^ 2 = 1 := by
    rw [hu]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hNsq]
    field_simp
  set E := dyb - u with hEdef
  have hdyb : dyb = u + E := by rw [hEdef]; abel
  -- `â`, `e`, `w`
  set ah := sAt A s u
  set ep := sAt A s E
  have hw : sAt A s dyb = fun j => ah j + ep j := by rw [hdyb, sAt_add]
  have ha : sAt A s dy = fun j => N * ah j := by
    rw [show dy = N • u by rw [hu, smul_smul, mul_one_div_cancel hNpos.ne', one_smul], sAt_smul]
  -- `‖â‖² ≥ L`, `‖e‖² ≤ γ²L`
  have hah : L ≤ ∑ j, ah j ^ 2 := by
    have := le_rayleigh hM u
    rwa [hu2, mul_one, quad_nesMatrix] at this
  have hE2 : ∑ i, E i ^ 2 ≤ qAcc A s ^ 2 := by
    rw [← norm2_sq]
    exact pow_le_pow_left₀ (norm2_nonneg _) hacc 2
  have hκ : nesKappa A s = H / L := rfl
  have hq2 : qAcc A s ^ 2 = (5 / 1995) ^ 2 * (L / H) := by
    rw [qAcc, hκ, mul_pow, one_div, inv_pow, Real.sq_sqrt (div_pos hHpos hLpos).le, inv_div]
  have hep : ∑ j, ep j ^ 2 ≤ (5 / 1995) ^ 2 * L := by
    have h1 := rayleigh_le hM E
    rw [quad_nesMatrix] at h1
    calc ∑ j, ep j ^ 2 ≤ H * ∑ i, E i ^ 2 := h1
      _ ≤ H * qAcc A s ^ 2 := mul_le_mul_of_nonneg_left hE2 hHpos.le
      _ = (5 / 1995) ^ 2 * L := by rw [hq2]; field_simp
  -- norms
  set α := norm2 ah
  set ε := norm2 ep
  have hα2 : α ^ 2 = ∑ j, ah j ^ 2 := norm2_sq ah
  have hε2 : ε ^ 2 = ∑ j, ep j ^ 2 := norm2_sq ep
  have hα0 : 0 ≤ α := norm2_nonneg _
  have hε0 : 0 ≤ ε := norm2_nonneg _
  have hαpos : 0 < α := by
    have : 0 < α ^ 2 := by rw [hα2]; linarith
    exact lt_of_le_of_ne hα0 (fun h => by rw [← h] at this; norm_num at this)
  have hεα : ε ≤ 5 / 1995 * α := by
    have h1 : ε ^ 2 ≤ (5 / 1995 * α) ^ 2 := by
      rw [hε2, mul_pow]
      calc ∑ j, ep j ^ 2 ≤ (5 / 1995) ^ 2 * L := hep
        _ ≤ (5 / 1995) ^ 2 * α ^ 2 := by rw [hα2]; exact mul_le_mul_of_nonneg_left hah (by norm_num)
    rw [← Real.sqrt_sq hε0, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 / 1995 * α)]
    exact Real.sqrt_le_sqrt h1
  -- `X = âᵀw ≥ α² − αε`
  set X := ∑ j, ah j * (ah j + ep j)
  have hX : α ^ 2 - α * ε ≤ X := by
    have h1 : X = ∑ j, ah j ^ 2 + ∑ j, ah j * ep j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 := (abs_le.1 (dot_le_norm2 ah ep)).1
    rw [h1, ← hα2]
    linarith
  set ω := norm2 (fun j => ah j + ep j)
  have hω : ω ≤ α + ε := norm2_add_le ah ep
  have hXω : X ≤ α * ω := (abs_le.1 (dot_le_norm2 ah (fun j => ah j + ep j))).2
  have hXpos : 0 < X := by nlinarith
  have hωpos : 0 < ω := by
    rcases (norm2_nonneg (fun j => ah j + ep j)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : α * ω = 0 := by rw [show ω = 0 from h.symm, mul_zero]
      linarith
  -- the cosine
  have hcos : 199 / 200 ≤ (∑ j, sAt A s dy j * sAt A s dyb j) /
      (norm2 (sAt A s dy) * norm2 (sAt A s dyb)) := by
    rw [ha, hw, norm2_const_mul, abs_of_pos hNpos]
    have hsum : ∑ j, N * ah j * (ah j + ep j) = N * X := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, show N * α * ω = N * (α * ω) by ring, mul_div_mul_left _ _ hNpos.ne',
      le_div_iff₀ (by positivity)]
    nlinarith
  rw [sin_angleV]
  set t := (∑ j, sAt A s dy j * sAt A s dyb j) / (norm2 (sAt A s dy) * norm2 (sAt A s dyb))
  have ht2 : (199 / 200) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) hcos 2
  calc Real.sqrt (1 - t ^ 2) ≤ Real.sqrt ((1 / 10) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 / 10 := Real.sqrt_sq (by norm_num)

/-- **The claim `Prop34`.** -/
theorem prop34 : Prop34 := by
  intro m n A b μ s dyb hA hμ hs hacc
  have hrel := sinIdentity A b μ s dyb hA hμ hs
  have hδ0 : 0 ≤ proximity A b μ s := norm2_nonneg _
  by_cases hdy : newtonDy A b μ s = 0
  · refine ⟨fun h => absurd hdy h, ?_⟩
    have h0 : proximity A b μ s = 0 := by
      rw [proximity_eq_sAt, hdy, sAt_zero, norm2_zero_fn]
    rw [hrel, h0]
    simp
  · have hsin := sin_bound hA hs hdy hacc
    refine ⟨fun _ => hsin, ?_⟩
    rw [hrel]
    calc proximity A b μ s * Real.sin (angleV (sAt A s (newtonDy A b μ s)) (sAt A s dyb))
        ≤ proximity A b μ s * (1 / 10) := mul_le_mul_of_nonneg_left hsin hδ0
      _ = 1 / 10 * proximity A b μ s := by ring

end

end QCertBench.QDLBM
