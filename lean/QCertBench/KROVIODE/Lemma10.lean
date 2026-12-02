import QCertBench.KROVIODE.Lemma9

/-!
# KROVIODE: Kro22 Lemma 10 by the route of `ITEM.md` R8

The printed proof of Lemma 10 bounds `‖l₀⁻ʲ‖` by `e` (5.38), which is false for `j ≥ 2`. The claim follows from the
identity
`(L₁ − L₁′)L₀⁻¹ = (phiInt(A, h) − hS_k(Ah)) exp(−Ah) Σ_{i<m} uⁱ`,
proved for invertible `A` by multiplying both sides by `A` (Kro22 Lemma 11's identities `AL₁ = L₀ − I`,
`AL₁′ = L₀′ − I`) and for every `A` by continuity along `ε ↦ A + εI` (`A + εI` is invertible for all but finitely
many `ε`). Then `‖(L₁ − L₁′)L₀⁻¹‖ ≤ he/(k+1)! · e · me = Te³/(k+1)! ≤ mTe⁵/(k+1)!`.
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS Filter Topology
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

/-- `L₁′ = h Σ_{j<m} T_k(Ah)ʲ S_k(Ah)` (Eq. (5.8)). -/
def lOneP (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (h : ℂ) • ∑ j ∈ Finset.range m, tayT k ((h : ℂ) • A) ^ j * tayS k ((h : ℂ) • A)

/-- The left side `(L₁ − L₁′)L₀⁻¹`. -/
def idLeft (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (phiInt A (m * h) - lOneP A h m k) * NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A))

/-- The right side `(phiInt(A, h) − hS_k(Ah)) exp(−Ah) Σ_{i<m} uⁱ`. -/
def idRight (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (phiInt A h - (h : ℂ) • tayS k ((h : ℂ) • A)) * NormedSpace.exp (-((h : ℂ) • A)) *
    ∑ i ∈ Finset.range m, uMat k ((h : ℂ) • A) ^ i

lemma commute_A_tayT (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (k : ℕ) : Commute A (tayT k (c • A)) :=
  Commute.sum_right _ _ _ fun j _ => (((Commute.refl A).smul_right c).pow_right j).smul_right _

/-- `A L₁′ = L₀′ − I`. -/
lemma mul_lOneP (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) :
    A * lOneP A h m k = tayT k ((h : ℂ) • A) ^ m - 1 := by
  have hS : (h : ℂ) • (A * tayS k ((h : ℂ) • A)) = tayT k ((h : ℂ) • A) - 1 := by
    rw [← Matrix.smul_mul]
    exact mul_tayS k _
  rw [lOneP, Matrix.mul_smul, Finset.mul_sum, ← geom_sum_mul, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc, ((commute_A_tayT A (h : ℂ) k).pow_right j).eq, Matrix.mul_assoc,
    ← Matrix.mul_smul, hS]

/-- `A (L₁ − L₁′)L₀⁻¹ = I − u^m`. -/
lemma mul_idLeft (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) :
    A * idLeft A h m k = 1 - uMat k ((h : ℂ) • A) ^ m := by
  rw [idLeft, ← Matrix.mul_assoc, Matrix.mul_sub, mul_phiInt, mul_lOneP, sub_sub_sub_cancel_right,
    lemma9_eq]

/-- `A (phiInt(A, h) − hS_k(Ah)) exp(−Ah) Σ_{i<m} uⁱ = I − u^m`. -/
lemma mul_idRight (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) :
    A * idRight A h m k = 1 - uMat k ((h : ℂ) • A) ^ m := by
  have h1 : A * (phiInt A h - (h : ℂ) • tayS k ((h : ℂ) • A)) =
      NormedSpace.exp ((h : ℂ) • A) - tayT k ((h : ℂ) • A) := by
    rw [Matrix.mul_sub, mul_phiInt, Matrix.mul_smul, ← Matrix.smul_mul, mul_tayS,
      sub_sub_sub_cancel_right]
  rw [idRight, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, ← one_sub_uMat, mul_neg_geom_sum]

lemma idLeft_eq_idRight_of_isUnit {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsUnit A) (h : ℝ) (m k : ℕ) :
    idLeft A h m k = idRight A h m k :=
  hA.mul_left_cancel ((mul_idLeft A h m k).trans (mul_idRight A h m k).symm)

/-! ## From invertible `A` to every `A` -/

lemma det_add_smul_one (A : Matrix (Fin N) (Fin N) ℂ) (t : ℂ) :
    (A + t • (1 : Matrix (Fin N) (Fin N) ℂ)).det = Polynomial.eval t (-A).charpoly := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

lemma finite_not_isUnit (A : Matrix (Fin N) (Fin N) ℂ) :
    {ε : ℝ | ¬ IsUnit (A + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))}.Finite := by
  have hroots : {t : ℂ | (-A).charpoly.IsRoot t}.Finite :=
    Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero
  refine (hroots.preimage Complex.ofReal_injective.injOn).subset fun ε hε => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Polynomial.IsRoot.def] at hε ⊢
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, det_add_smul_one] at hε
  exact hε

lemma continuous_tayT_path (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (k : ℕ) :
    Continuous fun ε : ℝ => tayT k (c • (A + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
  unfold tayT
  exact continuous_finsetSum _ fun j _ => by fun_prop

lemma continuous_tayS_path (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (k : ℕ) :
    Continuous fun ε : ℝ => tayS k (c • (A + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
  unfold tayS
  exact continuous_finsetSum _ fun j _ => by fun_prop

lemma continuousOn_exp_path (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) :
    ContinuousOn (fun ε : ℝ =>
      NormedSpace.exp (-(c • (A + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))))) (Set.Icc (-1) 1) := by
  simp only [exp_eq_tsum']
  have hb : ∀ ε ∈ Set.Icc (-1 : ℝ) 1,
      ‖-(c • (A + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))‖ ≤ ‖c‖ * (‖A‖ + 1) := by
    intro ε hε
    have h1 : ‖(ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.2 ⟨by linarith [hε.1], hε.2⟩) norm_one_le' (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    rw [norm_neg, norm_smul]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_add_le A ((ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))])
      (norm_nonneg _)
  refine continuousOn_tsum (u := fun n => (‖c‖ * (‖A‖ + 1)) ^ n / n !) (fun n => ?_)
    (Real.summable_pow_div_factorial _) (fun n ε hε => ?_)
  · exact Continuous.continuousOn (by fun_prop)
  · refine (norm_expTerm_le _ n).trans ?_
    gcongr
    exact hb ε hε

lemma continuousOn_idDiff (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) :
    ContinuousOn (fun ε : ℝ => idLeft (A + (ε : ℂ) • 1) h m k - idRight (A + (ε : ℂ) • 1) h m k)
      (Set.Icc (-1) 1) := by
  have hT := continuous_tayT_path A (h : ℂ) k
  have hS := continuous_tayS_path A (h : ℂ) k
  have hE1 := continuousOn_exp_path A ((m * h : ℝ) : ℂ)
  have hE2 := continuousOn_exp_path A (h : ℂ)
  have hL : Continuous fun ε : ℝ => lOneP (A + (ε : ℂ) • 1) h m k := by
    unfold lOneP
    exact (continuous_finsetSum _ fun j _ => (hT.pow j).mul hS).const_smul (h : ℂ)
  have hU : ContinuousOn (fun ε : ℝ =>
      ∑ i ∈ Finset.range m, uMat k ((h : ℂ) • (A + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) ^ i)
      (Set.Icc (-1) 1) := by
    unfold uMat
    exact continuousOn_finsetSum _ fun i _ => (hT.continuousOn.mul hE2).pow i
  have h1 : ContinuousOn (fun ε : ℝ => idLeft (A + (ε : ℂ) • 1) h m k) (Set.Icc (-1) 1) := by
    unfold idLeft
    exact ((continuousOn_phiInt_path A (m * h)).sub hL.continuousOn).mul hE1
  have h2 : ContinuousOn (fun ε : ℝ => idRight (A + (ε : ℂ) • 1) h m k) (Set.Icc (-1) 1) := by
    unfold idRight
    exact (((continuousOn_phiInt_path A h).sub (hS.const_smul (h : ℂ)).continuousOn).mul
      hE2).mul hU
  exact h1.sub h2

/-- **The identity of R8**: `(L₁ − L₁′)L₀⁻¹ = (phiInt(A, h) − hS_k(Ah)) exp(−Ah) Σ_{i<m} uⁱ` for every `A`. -/
lemma idLeft_eq_idRight (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) :
    idLeft A h m k = idRight A h m k := by
  set F : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun ε => idLeft (A + (ε : ℂ) • 1) h m k - idRight (A + (ε : ℂ) • 1) h m k with hF
  have hcont := continuousOn_idDiff A h m k
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Icc (-1) 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    refine Eventually.of_forall fun n => ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlim : Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 1))) atTop (𝓝 (F 0)) :=
    ((hcont 0 ⟨by norm_num, by norm_num⟩).tendsto).comp hseq
  have hinj : Set.InjOn (fun n : ℕ => 1 / ((n : ℝ) + 1))
      ((fun n : ℕ => 1 / ((n : ℝ) + 1)) ⁻¹' {ε : ℝ | ¬ IsUnit (A + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))}) := by
    intro a _ b _ hab
    simp only [one_div, _root_.inv_inj, add_left_inj, Nat.cast_inj] at hab
    exact hab
  have hev : ∀ᶠ n : ℕ in atTop, F (1 / ((n : ℝ) + 1)) = 0 := by
    have hfin := (finite_not_isUnit A).preimage hinj
    rw [← Nat.cofinite_eq_atTop]
    refine hfin.eventually_cofinite_notMem.mono fun n hn => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hn
    simp only [hF, idLeft_eq_idRight_of_isUnit hn, sub_self]
  have h0 : F 0 = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm))
  have h0' := sub_eq_zero.1 h0
  simpa using h0'

/-! ## The bound -/

/-- `Σ_{i<m} (1 + x)ⁱ ≤ me` when `mx ≤ 1`, `x ≥ 0`. -/
lemma geom_one_add_le {x : ℝ} (hx0 : 0 ≤ x) {m : ℕ} (hmx : m * x ≤ 1) :
    ∑ i ∈ Finset.range m, (1 + x) ^ i ≤ m * Real.exp 1 := by
  have h1 : ∀ i ∈ Finset.range m, (1 + x) ^ i ≤ Real.exp 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hi).le
    calc (1 + x) ^ i ≤ Real.exp x ^ i := by
          gcongr
          linarith [Real.add_one_le_exp x]
      _ = Real.exp (i * x) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hi' hx0).trans hmx)
  calc ∑ i ∈ Finset.range m, (1 + x) ^ i ≤ ∑ _i ∈ Finset.range m, Real.exp 1 := Finset.sum_le_sum h1
    _ = m * Real.exp 1 := by simp

/-- `‖(L₁ − L₁′)L₀⁻¹‖ ≤ Te³/(k+1)!`. -/
lemma norm_idLeft_le {A : Matrix (Fin N) (Fin N) ℂ} {h : ℝ} (hh : 0 ≤ h) (hA : ‖(h : ℂ) • A‖ ≤ 1)
    {m k : ℕ} (hm : m * Real.exp 2 / (k + 1)! ≤ 1) :
    ‖idLeft A h m k‖ ≤ h * m * (Real.exp 1 * Real.exp 1 * Real.exp 1) / (k + 1)! := by
  rw [idLeft_eq_idRight, idRight]
  have hx0 : (0 : ℝ) ≤ Real.exp 2 / (k + 1)! := by positivity
  have hmx : (m : ℝ) * (Real.exp 2 / (k + 1)!) ≤ 1 := by rwa [mul_div_assoc']
  have h1 := norm_phiInt_sub_tayS_le hh hA k
  have h2 : ‖NormedSpace.exp (-((h : ℂ) • A))‖ ≤ Real.exp 1 := norm_exp_le_e (by rwa [norm_neg])
  have h3 := (norm_geom_uMat_le hA k m).trans (geom_one_add_le hx0 hmx)
  calc ‖(phiInt A h - (h : ℂ) • tayS k ((h : ℂ) • A)) * NormedSpace.exp (-((h : ℂ) • A)) *
        ∑ i ∈ Finset.range m, uMat k ((h : ℂ) • A) ^ i‖
      ≤ ‖phiInt A h - (h : ℂ) • tayS k ((h : ℂ) • A)‖ * ‖NormedSpace.exp (-((h : ℂ) • A))‖ *
          ‖∑ i ∈ Finset.range m, uMat k ((h : ℂ) • A) ^ i‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ h * (Real.exp 1 / (k + 1)!) * Real.exp 1 * (m * Real.exp 1) := by gcongr
    _ = h * m * (Real.exp 1 * Real.exp 1 * Real.exp 1) / (k + 1)! := by ring

/-- **Kro22 Lemma 10** (pp. 14–15), by the route of R8. -/
theorem lemma10 : Lemma10 := by
  intro N A h m k hh hA hm
  show ‖idLeft A h m k‖ ≤ _
  refine (norm_idLeft_le hh hA hm).trans ?_
  have he3 : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ Real.exp 5 := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by norm_num)
  have hm0 : (0 : ℝ) ≤ h * m := by positivity
  have hnum : h * m * (Real.exp 1 * Real.exp 1 * Real.exp 1) ≤ m * (m * h) * Real.exp 5 := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
      calc h * m * (Real.exp 1 * Real.exp 1 * Real.exp 1) ≤ h * m * Real.exp 5 :=
            mul_le_mul_of_nonneg_left he3 hm0
        _ ≤ m * (h * m * Real.exp 5) := le_mul_of_one_le_left (by positivity) hm1
        _ = m * (m * h) * Real.exp 5 := by ring
  exact div_le_div_of_nonneg_right hnum (by positivity)

end

end QCertBench.KROVIODE
