import QCertBench.CTQWSEARCH.Statement
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed

/-!
# CTQWSEARCH: proof

Proofs of the claims in `Statement.lean`, by CG04's route (`ITEM.md`, R10):
* `GroundState`: `−L` is Mathlib's `lapMatrix`; its quadratic form over `ℂ` is
  `Σ_{i∼j} |x_i − x_j|²/2` (`lapMatrix_quadForm`), and its rows sum to 0.
* (9) and (10) from Mathlib's `lapMatrix_top`.
* At `γ = 1/N`, `H = I − |s⟩⟨s| − |w⟩⟨w|` (`critH_eq`); `|w⟩ ± |s⟩` are eigenvectors
  (`critH_plus`, `critH_minus`); the coordinates of `Hv = μv` force `μ = 1` or `μ² = 1/N`
  (`critH_eigenvalue`).
* The rotation: `|s⟩ = ½(|w⟩ + |s⟩) − ½(|w⟩ − |s⟩)` and `e^{zH}v = e^{zμ}v` for an eigenvector
  (`exp_mulVec_of_eigen`, from the exponential series).
-/

namespace QCertBench.CTQWSEARCH

open Matrix Finset
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The Laplacian of any graph -/

theorem laplacian_eq_neg_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacian G = -G.lapMatrix ℂ := by
  rw [laplacian, SimpleGraph.lapMatrix, neg_sub]

/-- The quadratic form of `D − A` over `ℂ`: `x† (D − A) x = Σ_{i∼j} |x_i − x_j|²/2`. -/
theorem lapMatrix_quadForm (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℂ) :
    star x ⬝ᵥ (G.lapMatrix ℂ *ᵥ x) =
      ∑ i, ∑ j, if G.Adj i j then ((Complex.normSq (x i - x j) / 2 : ℝ) : ℂ) else 0 := by
  have hdeg : star x ⬝ᵥ (G.degMatrix ℂ *ᵥ x) =
      ∑ i, ∑ j, if G.Adj i j then star (x i) * x i else 0 := by
    simp only [dotProduct, SimpleGraph.degMatrix_mulVec_apply, Pi.star_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [G.degree_eq_sum_if_adj (R := ℂ) i, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hT : star x ⬝ᵥ (G.lapMatrix ℂ *ᵥ x) =
      ∑ i, ∑ j, if G.Adj i j then star (x i) * (x i - x j) else 0 := by
    rw [SimpleGraph.lapMatrix, sub_mulVec, dotProduct_sub, hdeg,
      SimpleGraph.dotProduct_mulVec_adjMatrix, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Pi.star_apply, mul_sub]
  have hswap : (∑ i, ∑ j, if G.Adj i j then star (x i) * (x i - x j) else 0) =
      ∑ i, ∑ j, if G.Adj i j then star (x j) * (x j - x i) else 0 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [G.adj_comm j i]
  have h2 : (∑ i, ∑ j, if G.Adj i j then star (x i) * (x i - x j) else 0) =
      ((∑ i, ∑ j, if G.Adj i j then star (x i) * (x i - x j) else 0) +
        ∑ i, ∑ j, if G.Adj i j then star (x j) * (x j - x i) else 0) / 2 := by
    rw [← hswap]; ring
  rw [hT, h2, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · push_cast
    rw [Complex.normSq_eq_conj_mul_self, map_sub]
    simp only [Complex.star_def]
    ring
  · simp

theorem posSemidef_neg_laplacian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (-laplacian G).PosSemidef := by
  rw [laplacian_eq_neg_lapMatrix, neg_neg]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (G.isHermitian_lapMatrix (R := ℂ)) fun x => ?_
  rw [lapMatrix_quadForm]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split_ifs
  · exact Complex.zero_le_real.mpr (div_nonneg (Complex.normSq_nonneg _) zero_le_two)
  · exact le_rfl

omit [DecidableEq V] in
theorem uniform_apply (j : V) : uniform V j = ((invSqrtN V : ℝ) : ℂ) :=
  rfl

theorem laplacian_mulVec_uniform (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacian G *ᵥ uniform V = 0 := by
  have hs : uniform V = ((invSqrtN V : ℝ) : ℂ) • (1 : V → ℂ) := by
    ext j; simp [uniform_apply]
  rw [hs, mulVec_smul, laplacian_eq_neg_lapMatrix, neg_mulVec, G.lapMatrix_mulVec_one_eq_zero ℂ,
    neg_zero, smul_zero]

theorem groundState : GroundState V := by
  intro G _
  exact ⟨posSemidef_neg_laplacian G, laplacian_mulVec_uniform G⟩

/-! ## `√N` -/

omit [DecidableEq V] in
theorem sqrt_card_sq : ((Real.sqrt (Fintype.card V) : ℝ) : ℂ) ^ 2 = (Fintype.card V : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

omit [DecidableEq V] in
theorem sqrt_card_ne_zero (hN : 0 < Fintype.card V) :
    ((Real.sqrt (Fintype.card V) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact_mod_cast hN

omit [DecidableEq V] in
theorem invSqrtN_eq : ((invSqrtN V : ℝ) : ℂ) = ((Real.sqrt (Fintype.card V) : ℝ) : ℂ)⁻¹ := by
  rw [invSqrtN, Complex.ofReal_inv]

omit [DecidableEq V] in
theorem invSqrtN_pos (hN : 0 < Fintype.card V) : 0 < invSqrtN V :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN))

/-! ## The complete graph: (9) and (10) -/

omit [DecidableEq V] in
theorem card_smul_proj_apply (j k : V) :
    ((Fintype.card V : ℂ) • vecMulVec (uniform V) (star (uniform V))) j k = 1 := by
  have hN : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, uniform_apply, uniform_apply, Complex.star_def,
    Complex.conj_ofReal, invSqrtN_eq, smul_eq_mul, ← sqrt_card_sq]
  field_simp [sqrt_card_ne_zero hN]

omit [DecidableEq V] in
theorem proj_eq_ones :
    (Fintype.card V : ℂ) • vecMulVec (uniform V) (star (uniform V)) = Matrix.of fun _ _ => 1 := by
  ext j k
  rw [card_smul_proj_apply, of_apply]

theorem laplacian_top :
    laplacian (⊤ : SimpleGraph V) =
      (Matrix.of fun _ _ => (1 : ℂ)) - (Fintype.card V : ℂ) • (1 : Matrix V V ℂ) := by
  ext i j
  rw [laplacian_eq_neg_lapMatrix, SimpleGraph.lapMatrix_top]
  by_cases hij : i = j
  · subst hij; simp [Matrix.natCast_apply]
  · simp [hij, Matrix.natCast_apply, Matrix.one_apply_ne hij]

theorem eq9 : Eq9 V := by
  refine ⟨?_, proj_eq_ones⟩
  rw [laplacian_top, proj_eq_ones, sub_add_cancel]

theorem eq10 : Eq10 V := by
  intro γ w
  rw [searchH, oracleH, laplacian_top, ← proj_eq_ones]
  push_cast
  rw [smul_sub, smul_smul, smul_smul]
  abel

/-! ## The critical Hamiltonian `H = I − |s⟩⟨s| − |w⟩⟨w|` -/

theorem critH_eq (hN : 0 < Fintype.card V) (w : V) :
    searchH (⊤ : SimpleGraph V) (gammaC V) w =
      1 - vecMulVec (uniform V) (star (uniform V)) - Matrix.single w w 1 := by
  have h := eq10 (V := V) (gammaC V) w
  have h1 : ((gammaC V * Fintype.card V : ℝ) : ℂ) = 1 := by
    rw [gammaC, one_div, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), Complex.ofReal_one]
  rw [h, h1, one_smul, one_smul]
  abel

omit [DecidableEq V] in
theorem proj_mulVec_apply (hN : 0 < Fintype.card V) (v : V → ℂ) (j : V) :
    (vecMulVec (uniform V) (star (uniform V)) *ᵥ v) j = (∑ k, v k) / Fintype.card V := by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, uniform_apply, Complex.star_def,
    Complex.conj_ofReal]
  rw [← Finset.mul_sum, invSqrtN_eq, ← sqrt_card_sq]
  field_simp [sqrt_card_ne_zero hN]

theorem critH_mulVec_apply (hN : 0 < Fintype.card V) (w : V) (v : V → ℂ) (j : V) :
    (searchH (⊤ : SimpleGraph V) (gammaC V) w *ᵥ v) j =
      v j - (∑ k, v k) / Fintype.card V - if j = w then v w else 0 := by
  rw [critH_eq hN, sub_mulVec, sub_mulVec, one_mulVec, single_mulVec]
  simp only [Pi.sub_apply, Function.update_apply, Pi.zero_apply, one_mul]
  rw [proj_mulVec_apply hN]

theorem sum_ket (w : V) : ∑ k, ket w k = 1 := by
  simp [ket, Pi.single_apply]

omit [DecidableEq V] in
theorem sum_uniform : ∑ k, uniform V k = (Fintype.card V : ℂ) * ((invSqrtN V : ℝ) : ℂ) := by
  simp [uniform_apply]

theorem critH_plus (hN : 0 < Fintype.card V) (w : V) :
    searchH (⊤ : SimpleGraph V) (gammaC V) w *ᵥ (ket w + uniform V) =
      ((-invSqrtN V : ℝ) : ℂ) • (ket w + uniform V) := by
  have hr := sqrt_card_ne_zero hN
  ext j
  rw [critH_mulVec_apply hN]
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, sum_ket, sum_uniform]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniform_apply, ket, Pi.single_apply]
  push_cast
  rw [invSqrtN_eq, ← sqrt_card_sq]
  by_cases hj : j = w
  · subst hj; simp only [ite_true]; field_simp; ring
  · simp only [hj, ite_false]; field_simp; ring

theorem critH_minus (hN : 0 < Fintype.card V) (w : V) :
    searchH (⊤ : SimpleGraph V) (gammaC V) w *ᵥ (ket w - uniform V) =
      ((invSqrtN V : ℝ) : ℂ) • (ket w - uniform V) := by
  have hr := sqrt_card_ne_zero hN
  ext j
  rw [critH_mulVec_apply hN]
  simp only [Pi.sub_apply]
  rw [Finset.sum_sub_distrib, sum_ket, sum_uniform]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, uniform_apply, ket, Pi.single_apply]
  rw [invSqrtN_eq, ← sqrt_card_sq]
  by_cases hj : j = w
  · subst hj; simp only [ite_true]; field_simp; ring
  · simp only [hj, ite_false]; field_simp; ring

theorem plus_ne_zero (w : V) : ket w + uniform V ≠ 0 := by
  intro h
  have hc : 0 ≤ invSqrtN V := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h1 : ((1 + invSqrtN V : ℝ) : ℂ) = 0 := by
    have := congr_fun h w
    simp only [Pi.add_apply, ket, Pi.single_eq_same, uniform_apply, Pi.zero_apply] at this
    push_cast; exact this
  rw [Complex.ofReal_eq_zero] at h1
  linarith

theorem minus_ne_zero (h2 : 2 ≤ Fintype.card V) (w : V) : ket w - uniform V ≠ 0 := by
  intro h
  obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card (by omega) w
  have hc := invSqrtN_pos (V := V) (by omega)
  have h1 : ((invSqrtN V : ℝ) : ℂ) = 0 := by
    have := congr_fun h u
    simp only [Pi.sub_apply, ket, Pi.single_eq_of_ne hu, uniform_apply, Pi.zero_apply,
      zero_sub, neg_eq_zero] at this
    exact this
  rw [Complex.ofReal_eq_zero] at h1
  linarith

theorem dotProduct_ket_left (w : V) (v : V → ℂ) : star (ket w) ⬝ᵥ v = v w := by
  have : star (ket w) = ket w := by
    ext j; by_cases hj : j = w <;> simp [ket, hj]
  rw [this, ket, single_dotProduct, one_mul]

theorem dotProduct_ket_right (w : V) (v : V → ℂ) : v ⬝ᵥ ket w = v w := by
  rw [ket, dotProduct_single, mul_one]

omit [DecidableEq V] in
theorem uniform_dotProduct_self (hN : 0 < Fintype.card V) :
    star (uniform V) ⬝ᵥ uniform V = 1 := by
  simp only [dotProduct, Pi.star_apply, uniform_apply, Complex.star_def, Complex.conj_ofReal,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [invSqrtN_eq, ← sqrt_card_sq]
  field_simp [sqrt_card_ne_zero hN]

theorem norm_plus (hN : 0 < Fintype.card V) (w : V) :
    star (ket w + uniform V) ⬝ᵥ (ket w + uniform V) = ((2 * (1 + invSqrtN V) : ℝ) : ℂ) := by
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_ket_left,
    dotProduct_ket_left, dotProduct_ket_right, uniform_dotProduct_self hN]
  simp only [ket, Pi.single_eq_same, Pi.star_apply, uniform_apply, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring

theorem norm_minus (hN : 0 < Fintype.card V) (w : V) :
    star (ket w - uniform V) ⬝ᵥ (ket w - uniform V) = ((2 * (1 - invSqrtN V) : ℝ) : ℂ) := by
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_ket_left,
    dotProduct_ket_left, dotProduct_ket_right, uniform_dotProduct_self hN]
  simp only [ket, Pi.single_eq_same, Pi.star_apply, uniform_apply, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring

/-- Every eigenvalue of the critical Hamiltonian is `−1/√N`, `1/√N` or `1`. -/
theorem critH_eigenvalue (hN : 0 < Fintype.card V) (w : V) (μ : ℂ) (v : V → ℂ) (hv : v ≠ 0)
    (h : searchH (⊤ : SimpleGraph V) (gammaC V) w *ᵥ v = μ • v) :
    μ = ((-invSqrtN V : ℝ) : ℂ) ∨ μ = ((invSqrtN V : ℝ) : ℂ) ∨ μ = 1 := by
  have hNc : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set σ := ∑ k, v k with hσ
  set τ := σ / Fintype.card V with hτ
  have hστ : σ = Fintype.card V * τ := by rw [hτ]; field_simp
  have hcoord : ∀ j, v j - τ - (if j = w then v w else 0) = μ * v j := fun j => by
    rw [← critH_mulVec_apply hN, h]; rfl
  have hoff : ∀ j, j ≠ w → (1 - μ) * v j = τ := fun j hj => by
    have := hcoord j; rw [ite_eq_right hj, sub_zero] at this; linear_combination this
  have hon : μ * v w = -τ := by
    have := hcoord w; rw [ite_eq_left rfl] at this; linear_combination -this
  set S := ∑ j ∈ univ.erase w, v j with hS
  have hsplit : σ = v w + S := (Finset.add_sum_erase _ _ (mem_univ w)).symm
  have hoffsum : (1 - μ) * S = ((Fintype.card V : ℂ) - 1) * τ := by
    rw [hS, Finset.mul_sum, Finset.sum_congr rfl (fun j hj => hoff j (Finset.ne_of_mem_erase hj)),
      Finset.sum_const, Finset.card_erase_of_mem (mem_univ w), card_univ, nsmul_eq_mul,
      Nat.cast_pred hN]
  have key : σ * (1 - μ ^ 2 * Fintype.card V) = 0 := by
    linear_combination (1 - μ ^ 2 * Fintype.card V - Fintype.card V * μ * (1 - μ)) * hστ +
      (Fintype.card V * μ * (1 - μ)) * hsplit + (Fintype.card V * μ) * hoffsum +
      (Fintype.card V * (1 - μ)) * hon
  rcases mul_eq_zero.mp key with hσ0 | hμ
  · by_cases hμ1 : μ = 1
    · exact Or.inr (Or.inr hμ1)
    exfalso
    have hτ0 : τ = 0 := by rw [hτ, hσ0, zero_div]
    have hvj : ∀ j, j ≠ w → v j = 0 := fun j hj => by
      have := hoff j hj
      rw [hτ0] at this
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hμ1))
    have hS0 : S = 0 := Finset.sum_eq_zero fun j hj => hvj j (Finset.ne_of_mem_erase hj)
    have hvw : v w = 0 := by rw [hsplit, hS0, add_zero] at hσ0; exact hσ0
    apply hv
    funext j
    by_cases hj : j = w
    · rw [hj, hvw]; rfl
    · rw [hvj j hj]; rfl
  · have hr := sqrt_card_ne_zero hN
    have hsq : (μ * ((Real.sqrt (Fintype.card V) : ℝ) : ℂ) - 1) *
        (μ * ((Real.sqrt (Fintype.card V) : ℝ) : ℂ) + 1) = 0 := by
      have h1 : μ ^ 2 * (Fintype.card V : ℂ) = 1 := by linear_combination -hμ
      rw [← sqrt_card_sq] at h1
      linear_combination h1
    rcases mul_eq_zero.mp hsq with h1 | h1
    · right; left
      rw [invSqrtN_eq]; field_simp; linear_combination h1
    · left
      push_cast
      rw [invSqrtN_eq]; field_simp; linear_combination h1

theorem criticalSpectrum : CriticalSpectrum V := by
  intro h2 w
  have hN : 0 < Fintype.card V := by omega
  exact ⟨critH_plus hN w, critH_minus hN w, plus_ne_zero w, minus_ne_zero h2 w,
    fun μ v hv h => critH_eigenvalue hN w μ v hv h, norm_plus hN w, norm_minus hN w⟩

/-! ## The rotation -/

section Exp

theorem pow_mulVec_of_eigen {M : Matrix V V ℂ} {u : V → ℂ} {μ : ℂ} (h : M *ᵥ u = μ • u) (n : ℕ) :
    (M ^ n) *ᵥ u = μ ^ n • u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- `e^{zM}u = e^{zμ}u` for an eigenvector `u` of `M` with eigenvalue `μ` (from the series). -/
theorem exp_mulVec_of_eigen {M : Matrix V V ℂ} {u : V → ℂ} {μ : ℂ} (h : M *ᵥ u = μ • u) (z : ℂ) :
    NormedSpace.exp (z • M) *ᵥ u = NormedSpace.exp (z * μ) • u := by
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  have hzM : (z • M) *ᵥ u = (z * μ) • u := by rw [smul_mulVec, h, smul_smul]
  let Φ : Matrix V V ℂ →L[ℂ] (V → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun A => A *ᵥ u
      map_add' := fun A B => add_mulVec A B u
      map_smul' := fun c A => smul_mulVec c A u }
  let Ψ : ℂ →L[ℂ] (V → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u
  have h1 := Φ.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • M))
  have h2 := Ψ.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z * μ))
  have heq : (fun n => Φ (((n.factorial : ℂ)⁻¹) • (z • M) ^ n)) =
      fun n => Ψ (((n.factorial : ℂ)⁻¹) • (z * μ) ^ n) := by
    funext n
    simp only [Φ, Ψ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    rw [smul_mulVec, pow_mulVec_of_eigen hzM, smul_smul, smul_eq_mul]
  rw [heq] at h1
  have := h1.unique h2
  simp only [Φ, Ψ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at this
  convert this using 2
  rfl

end Exp

theorem exp_I_pi_div_two : NormedSpace.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I := by
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

theorem exp_neg_I_pi_div_two : NormedSpace.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
  rw [← Complex.exp_eq_exp_ℂ, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

theorem rotation : Rotation V := by
  intro w
  have hN : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  have hr := sqrt_card_ne_zero hN
  have hs : uniform V = (1 / 2 : ℂ) • (ket w + uniform V) - (1 / 2 : ℂ) • (ket w - uniform V) := by
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have e1 : -(Complex.I * ((Real.pi * Real.sqrt (Fintype.card V) / 2 : ℝ) : ℂ)) *
      ((-invSqrtN V : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast; rw [invSqrtN_eq]; field_simp
  have e2 : -(Complex.I * ((Real.pi * Real.sqrt (Fintype.card V) / 2 : ℝ) : ℂ)) *
      ((invSqrtN V : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) := by
    push_cast; rw [invSqrtN_eq]; field_simp
  have hev : evol (searchH (⊤ : SimpleGraph V) (gammaC V) w)
      (Real.pi * Real.sqrt (Fintype.card V) / 2) *ᵥ uniform V = Complex.I • ket w := by
    rw [evol]
    nth_rewrite 1 [hs]
    rw [mulVec_sub, mulVec_smul, mulVec_smul, exp_mulVec_of_eigen (critH_plus hN w),
      exp_mulVec_of_eigen (critH_minus hN w), e1, e2, exp_I_pi_div_two, exp_neg_I_pi_div_two]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  refine ⟨hev, ?_⟩
  rw [amplitude, hev]
  simp [ket]

end QCertBench.CTQWSEARCH
