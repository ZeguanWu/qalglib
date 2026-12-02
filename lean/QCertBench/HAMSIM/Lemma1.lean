import QCertBench.HAMSIM.SuzukiOrder
import QCertBench.TROTTER.Corollary7
import QCertBench.TRACEDIST.Main

/-!
# HAMSIM: BACS Lemma 1, the trace distance, Theorem 1 and (2)

Route: for `s = |t|/r`, `suzuki_bound` of `QCertBench.HAMSIM.SuzukiOrder` bounds one step and the
hybrid argument (item `HYBRID`, through `QCertBench.TROTTER.norm_pow_sub_pow_le`) adds up the `r`
steps, so `‖e^{−itH} − [S_{2k}(−it/r)]^r‖ ≤ (5^{k−1} mτ)^{2k+1}/r^{2k}` (`word_error`). This replaces
BACS's term count, whose display sums the odd powers `λ^{2k'+1}` only (issue HAMSIM-2), and its bound
(7). The constant `5` of (5) and the conditions (6) are then more than the proof needs.
-/

namespace QCertBench.HAMSIM

open Matrix QCertBench.TROTTER
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- `S_{2k}(zs)` is `S_{2k}` with generators `z H_j` at the real time `s`. -/
theorem suzuki_mul_eq_suzPath (H : Fin m → Matrix ι ι ℂ) (z : ℂ) :
    ∀ (k : ℕ) (s : ℝ), 1 ≤ k → suzuki k H (z * (s : ℂ)) = suzPath k (fun j => z • H j) s
  | 0, _, h => by omega
  | 1, s, _ => by
    simp only [suzuki, S2, suzPath, suzList, s2List, listExp_append]
    have key : ∀ j, NormedSpace.exp ((z * (s : ℂ) / 2) • H j) =
        expPath ((1 / 2 : ℝ) • z • H j) s := fun j => by
      simp only [expPath]
      congr 1
      ext a b
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    simp only [listExp, List.map_reverse, List.map_ofFn, Function.comp_def, key]
  | k + 2, s, _ => by
    have ih := suzuki_mul_eq_suzPath H z (k + 1)
    have e1 : (pk (k + 2) : ℂ) * (z * (s : ℂ)) = z * ((pk (k + 2) * s : ℝ) : ℂ) := by
      push_cast; ring
    have e2 : (1 - 4 * (pk (k + 2) : ℂ)) * (z * (s : ℂ)) =
        z * (((1 - 4 * pk (k + 2)) * s : ℝ) : ℂ) := by push_cast; ring
    rw [suzuki, e1, e2, ih _ (Nat.succ_pos k), ih _ (Nat.succ_pos k), suzPath_succ]
    simp only [pow_two, mul_assoc]

/-- The sequence `fullWord` is `[S_{2k}(−it/r)]^r`. -/
theorem wordOp_fullWord (H : Fin m → Matrix ι ι ℂ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) (r : ℕ) :
    wordOp H (fullWord k m t r) = suzuki k H (-(Complex.I * (t : ℂ)) / (r : ℂ)) ^ r := by
  rw [fullWord, wordOp_replicate, wordOp_suzukiWord H k _ hk]
  congr 2
  push_cast
  ring

/-- **The error of the sequence** for signed time: if `‖H_j‖ |t| ≤ τ` for every `j`, then
`‖e^{−itH} − [S_{2k}(−it/r)]^r‖ ≤ (5^{k−1} mτ)^{2k+1}/r^{2k}`. -/
theorem word_error (H : Fin m → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian) {k : ℕ} (hk : 1 ≤ k)
    {r : ℕ} (hr : 1 ≤ r) {t τ : ℝ} (hτ : ∀ j, ‖H j‖ * |t| ≤ τ) (hτ0 : 0 ≤ τ) :
    ‖NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j, H j) - wordOp H (fullWord k m t r)‖ ≤
      ((5 : ℝ) ^ (k - 1) * m * τ) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) := by
  obtain ⟨σ, hσ, hσabs⟩ : ∃ σ : ℝ, σ * |t| = t ∧ |σ| = 1 := by
    rcases le_total 0 t with h | h
    · exact ⟨1, by simp [abs_of_nonneg h], by simp⟩
    · exact ⟨-1, by simp [abs_of_nonpos h], by simp⟩
  set z : ℂ := -(Complex.I * (σ : ℂ)) with hz
  have hznorm : ‖z‖ = 1 := by
    simp [hz, Complex.norm_real, hσabs]
  set A : Fin m → Matrix ι ι ℂ := fun j => z • H j with hA
  have hanti : ∀ j, (A j)ᴴ = -A j := fun j => by
    rw [hA]
    simp only [conjTranspose_smul, (hH j).eq]
    rw [← neg_smul]
    congr 1
    simp [hz, Complex.star_def]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr0 : r ≠ 0 := by omega
  have htC : (t : ℂ) = (σ : ℂ) * ((|t| : ℝ) : ℂ) := by exact_mod_cast hσ.symm
  set a : ℝ := |t| with ha
  set s : ℝ := a / r with hs
  have hs0 : 0 ≤ s := by positivity
  have hsum : ∑ j, A j = z • ∑ j, H j := by simp [hA, Finset.smul_sum]
  have hW : wordOp H (fullWord k m t r) = suzPath k A s ^ r := by
    rw [wordOp_fullWord H hk, ← suzuki_mul_eq_suzPath H z k s hk]
    congr 2
    rw [hz, hs, htC]
    push_cast
    ring
  have hE : NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j, H j) =
      expPath (∑ j, A j) s ^ r := by
    rw [hsum, expPath, hs, ← exp_smul_eq_pow (z • ∑ j, H j) a hr0]
    congr 1
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, hz, htC]
    ring
  have hU1 : expPath (∑ j, A j) s ∈ unitaryGroup ι ℂ := by
    refine expPath_mem_unitaryGroup ?_ s
    rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hanti j
  have hU2 : suzPath k A s ∈ unitaryGroup ι ℂ :=
    listExp_mem_unitaryGroup _ (antiHermitian_of_mem_suzList hanti k 1) s
  have hstep := suzuki_bound A hanti hk hs0
  have hsumA : (∑ j, ‖A j‖) * a ≤ m * τ := by
    rw [Finset.sum_mul]
    calc ∑ j, ‖A j‖ * a ≤ ∑ _j : Fin m, τ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hA]
          simp only [norm_smul, hznorm, one_mul]
          exact hτ j
      _ = m * τ := by simp
  have hbase : (5 : ℝ) ^ (k - 1) * (∑ j, ‖A j‖) * s ≤ (5 : ℝ) ^ (k - 1) * m * τ / r := by
    rw [hs]
    have : (5 : ℝ) ^ (k - 1) * (∑ j, ‖A j‖) * (a / r) =
        (5 : ℝ) ^ (k - 1) * ((∑ j, ‖A j‖) * a) / r := by ring
    rw [this, mul_assoc]
    gcongr
  have hG : 0 ≤ (5 : ℝ) ^ (k - 1) * (∑ j, ‖A j‖) * s := by
    have : 0 ≤ ∑ j, ‖A j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    positivity
  rw [hW, hE]
  calc ‖expPath (∑ j, A j) s ^ r - suzPath k A s ^ r‖
      ≤ r * ‖expPath (∑ j, A j) s - suzPath k A s‖ := norm_pow_sub_pow_le hU1 hU2 r
    _ ≤ r * ((5 : ℝ) ^ (k - 1) * m * τ / r) ^ (2 * k + 1) := by
        rw [norm_sub_rev]
        gcongr
        exact hstep.trans (pow_le_pow_left₀ hG hbase _)
    _ = ((5 : ℝ) ^ (k - 1) * m * τ) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) := by
        rw [div_pow, pow_succ (r : ℝ)]
        field_simp

/-- **BACS Lemma 1**. -/
theorem lemma1 : Lemma1 := by
  intro ι _ _ k m r H t hk hr hH hnorm ht _ _
  set τ := ‖∑ j, H j‖ * t with hτdef
  have hτ0 : 0 ≤ τ := by positivity
  have hτ : ∀ j, ‖H j‖ * |t| ≤ τ := fun j => by
    rw [abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (hnorm j) ht
  have h := word_error H hH hk hr hτ hτ0
  rw [wordOp_fullWord H hk] at h
  refine h.trans ?_
  have hrp : (0 : ℝ) < (r : ℝ) ^ (2 * k) := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  rw [mul_div_assoc]
  have hmono : ((5 : ℝ) ^ (k - 1) * m * τ) ^ (2 * k + 1) ≤
      (2 * (5 : ℝ) ^ (k - 1) * m * τ) ^ (2 * k + 1) := by
    apply pow_le_pow_left₀ (by positivity)
    have : 0 ≤ (5 : ℝ) ^ (k - 1) * m * τ := by positivity
    nlinarith
  have h2 : ((5 : ℝ) ^ (k - 1) * m * τ) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) ≤
      (2 * (5 : ℝ) ^ (k - 1) * m * τ) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) := by gcongr
  have h3 : 0 ≤ (2 * (5 : ℝ) ^ (k - 1) * m * τ) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) := by positivity
  linarith

/-! ## The trace distance -/

/-- `D(|u⟩⟨u|, |v⟩⟨v|) ≤ ‖u − v‖` for unit vectors. -/
theorem traceDist_ketbra_le {ι : Type} [Fintype ι] [DecidableEq ι] (u v : EuclideanSpace ℂ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    TRACEDIST.traceDist (DENSITY.ketbra u) (DENSITY.ketbra v) ≤ ‖u - v‖ := by
  rw [(TRACEDIST.statement.2.2 ι u v hu hv).2.2]
  set a := ‖⟪u, v⟫_ℂ‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) u v
    rwa [hu, hv, one_mul] at this
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  have hsq : ‖u - v‖ ^ 2 = 2 - 2 * (⟪u, v⟫_ℂ).re := by
    have := norm_sub_sq (𝕜 := ℂ) u v
    rw [hu, hv] at this
    simp only [RCLike.re_to_complex] at this
    rw [this]; ring
  have hre : (⟪u, v⟫_ℂ).re ≤ a := (Complex.re_le_norm _).trans le_rfl
  rw [hsq]
  nlinarith

/-- **BACS, the display before (8)**. -/
theorem traceDistanceBound : TraceDistanceBound := by
  intro ι _ _ U₁ U₂ ψ hU₁ hU₂ hψ
  set C₁ := toEuclideanCLM (𝕜 := ℂ) (n := ι) U₁ with hC₁
  set C₂ := toEuclideanCLM (𝕜 := ℂ) (n := ι) U₂ with hC₂
  have hnorm : ∀ {U : Matrix ι ι ℂ}, U ∈ unitaryGroup ι ℂ → ∀ φ : EuclideanSpace ℂ ι,
      ‖toEuclideanCLM (𝕜 := ℂ) (n := ι) U φ‖ = ‖φ‖ := by
    intro U hU φ
    have h1 : star (toEuclideanCLM (𝕜 := ℂ) (n := ι) U) * toEuclideanCLM (𝕜 := ℂ) (n := ι) U = 1 := by
      rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff'.1 hU, map_one]
    have h2 : ‖toEuclideanCLM (𝕜 := ℂ) (n := ι) U φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      have h3 := ContinuousLinearMap.adjoint_inner_right (toEuclideanCLM (𝕜 := ℂ) (n := ι) U)
        φ (toEuclideanCLM (𝕜 := ℂ) (n := ι) U φ)
      have h4 : ContinuousLinearMap.adjoint (toEuclideanCLM (𝕜 := ℂ) (n := ι) U)
          (toEuclideanCLM (𝕜 := ℂ) (n := ι) U φ) = φ := by
        have := congrArg (fun T => T φ) h1
        simpa [ContinuousLinearMap.star_eq_adjoint] using this
      rw [h4] at h3
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) φ, h3]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  refine ⟨?_, ?_⟩
  · have hsub : C₁ ψ - C₂ ψ = toEuclideanCLM (𝕜 := ℂ) (n := ι) (U₁ - U₂) ψ := by
      rw [map_sub]; rfl
    rw [hsub]
    have := (toEuclideanCLM (𝕜 := ℂ) (n := ι) (U₁ - U₂)).le_opNorm ψ
    rwa [hψ, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at this
  · exact traceDist_ketbra_le _ _ ((hnorm hU₁ ψ).trans hψ) ((hnorm hU₂ ψ).trans hψ)

/-! ## The number of steps -/

/-- The real number whose ceiling is `steps`. -/
theorem steps_arith {k m : ℕ} (hk : 1 ≤ k) {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrange : 1 ≤ 2 * m * (5 : ℝ) ^ (k - 1) * τ) :
    1 ≤ steps k m τ ε ∧
      ((5 : ℝ) ^ (k - 1) * m * τ) ^ (2 * k + 1) / (steps k m τ ε : ℝ) ^ (2 * k) ≤ ε ∧
      2 * (m : ℝ) * 5 ^ (k - 1) * (steps k m τ ε : ℝ) ≤
        2 * m * (5 : ℝ) ^ (2 * k) * (m * τ) ^ ((1 : ℝ) + 1 / (2 * k)) / ε ^ ((1 : ℝ) / (2 * k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hrange ⊢
  set kk : ℝ := ((j + 1 : ℕ) : ℝ) with hkk
  have hkk1 : (1 : ℝ) ≤ kk := by rw [hkk]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set y : ℝ := m * τ with hy
  have hy0 : 0 < y := by
    rcases (mul_nonneg (Nat.cast_nonneg m) hτ).eq_or_lt with h | h
    · exfalso
      have : (2 * (m : ℝ) * 5 ^ j * τ) = 2 * 5 ^ j * (m * τ) := by ring
      rw [this, ← h] at hrange
      norm_num at hrange
    · exact h
  have hw : (1 : ℝ) ≤ 2 * 5 ^ j * y := by
    calc (1 : ℝ) ≤ 2 * m * 5 ^ j * τ := hrange
      _ = 2 * 5 ^ j * y := by rw [hy]; ring
  set e : ℝ := (1 : ℝ) / (2 * kk) with he
  have he0 : 0 < e := by positivity
  set Q : ℝ := y ^ ((1 : ℝ) + e) / ε ^ e with hQ
  have hQ0 : 0 < Q := by positivity
  set P : ℝ := (5 : ℝ) ^ (kk - 1 / 2) with hP
  have hP0 : 0 < P := by positivity
  set Z : ℝ := 4 * P * Q with hZ
  have hZ0 : 0 < Z := by positivity
  have hsteps : steps (j + 1) m τ ε = ⌈Z⌉₊ := by
    simp only [steps, hkk, he, hy, hQ, hZ, hP, mul_div_assoc]
  rw [hsteps]
  have hZr : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil Z
  have hrZ : (⌈Z⌉₊ : ℝ) < Z + 1 := Nat.ceil_lt_add_one hZ0.le
  have hrpos : 0 < (⌈Z⌉₊ : ℝ) := lt_of_lt_of_le hZ0 hZr
  -- `P² = 5^{2k−1}`
  have hPsq : P * P = (5 : ℝ) ^ (2 * j + 1) := by
    rw [hP, ← Real.rpow_add (by norm_num)]
    have : kk - 1 / 2 + (kk - 1 / 2) = ((2 * j + 1 : ℕ) : ℝ) := by
      rw [hkk]; push_cast; ring
    rw [this, Real.rpow_natCast]
  -- `P ≤ (9/20) 5^k`
  have hPle : P ≤ 9 / 20 * (5 : ℝ) ^ (j + 1) := by
    have h5 : (0 : ℝ) ≤ 9 / 20 * (5 : ℝ) ^ (j + 1) := by positivity
    refine (pow_le_pow_iff_left₀ hP0.le h5 (two_ne_zero)).1 ?_
    have e : (9 / 20 * (5 : ℝ) ^ (j + 1)) ^ 2 = 81 / 80 * 5 ^ (2 * j + 1) := by ring
    rw [pow_two P, hPsq, e]
    have : (0 : ℝ) < 5 ^ (2 * j + 1) := by positivity
    linarith
  -- `Q^{2k} = y^{2k+1}/ε`
  have hk2 : ((2 * (j + 1) : ℕ) : ℝ) = 2 * kk := by rw [hkk]; push_cast; ring
  have he2 : e * ((2 * (j + 1) : ℕ) : ℝ) = 1 := by
    rw [hk2, he]; field_simp
  have hQpow : Q ^ (2 * (j + 1)) = y ^ (2 * (j + 1) + 1) / ε := by
    rw [hQ, div_pow, ← Real.rpow_natCast (y ^ _), ← Real.rpow_natCast (ε ^ _),
      ← Real.rpow_mul hy0.le, ← Real.rpow_mul hε.le, he2, Real.rpow_one, add_mul, one_mul, he2]
    congr 1
    rw [← Real.rpow_natCast y]
    congr 1
    push_cast
    ring
  have hPpow : P ^ (2 * (j + 1)) = (5 : ℝ) ^ (j * (2 * j + 3) + 1) := by
    rw [pow_mul, pow_two, hPsq, ← pow_mul]
    congr 1
    ring
  have hZpow : Z ^ (2 * (j + 1)) =
      4 ^ (2 * (j + 1)) * ((5 : ℝ) ^ (j * (2 * j + 3)) * 5) * (y ^ (2 * (j + 1) + 1) / ε) := by
    rw [hZ, mul_pow, mul_pow, hPpow, hQpow, pow_succ (5 : ℝ) (j * (2 * j + 3))]
  have hN : ((5 : ℝ) ^ j * m * τ) ^ (2 * (j + 1) + 1) =
      (5 : ℝ) ^ (j * (2 * j + 3)) * y ^ (2 * (j + 1) + 1) := by
    rw [mul_assoc, mul_pow, ← pow_mul, hy]
    congr 2
  have hY : 0 < y ^ (2 * (j + 1) + 1) := by positivity
  have h5E : (0 : ℝ) < 5 ^ (j * (2 * j + 3)) := by positivity
  refine ⟨Nat.ceil_pos.2 hZ0, ?_, ?_⟩
  · have hr2 : Z ^ (2 * (j + 1)) ≤ (⌈Z⌉₊ : ℝ) ^ (2 * (j + 1)) :=
      pow_le_pow_left₀ hZ0.le hZr _
    rw [hN]
    calc (5 : ℝ) ^ (j * (2 * j + 3)) * y ^ (2 * (j + 1) + 1) / (⌈Z⌉₊ : ℝ) ^ (2 * (j + 1))
        ≤ (5 : ℝ) ^ (j * (2 * j + 3)) * y ^ (2 * (j + 1) + 1) / Z ^ (2 * (j + 1)) := by
          gcongr
      _ = ε / (4 ^ (2 * (j + 1)) * 5) := by
          rw [hZpow]
          field_simp
      _ ≤ ε / 1 := by
          gcongr
          have : (1 : ℝ) ≤ 4 ^ (2 * (j + 1)) := one_le_pow₀ (by norm_num)
          linarith
      _ = ε := div_one ε
  · -- `Q ≥ 1/(6·5^j)`
    have hεe : ε ^ e ≤ 1 := Real.rpow_le_one hε.le hε1 he0.le
    have hεe0 : 0 < ε ^ e := by positivity
    have hQge : y ^ ((1 : ℝ) + e) ≤ Q := by
      rw [hQ]
      exact (le_div_iff₀ hεe0).2 (mul_le_of_le_one_right (by positivity) hεe)
    have hye : 1 / 3 ≤ y ^ e := by
      have h9 : ((1 : ℝ) / 3) ^ (2 * (j + 1)) ≤ y := by
        have h95 : (2 : ℝ) * 5 ^ j ≤ 9 ^ (j + 1) := by
          have : (5 : ℝ) ^ j ≤ 9 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
          have h0 : (0 : ℝ) < 9 ^ j := by positivity
          rw [pow_succ]
          nlinarith
        have h3 : ((1 : ℝ) / 3) ^ (2 * (j + 1)) = 1 / 9 ^ (j + 1) := by
          rw [pow_mul, _root_.one_div_pow, _root_.one_div_pow]; norm_num
        rw [h3, div_le_iff₀ (by positivity)]
        have : (0 : ℝ) < 5 ^ j := by positivity
        calc (1 : ℝ) ≤ 2 * 5 ^ j * y := hw
          _ = y * (2 * 5 ^ j) := by ring
          _ ≤ y * 9 ^ (j + 1) := by gcongr
      have h4 := Real.rpow_le_rpow (by positivity) h9 he0.le
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, he2, Real.rpow_one] at h4
      exact h4
    have hQlow : 1 / (6 * (5 : ℝ) ^ j) ≤ Q := by
      refine le_trans ?_ hQge
      rw [Real.rpow_add hy0, Real.rpow_one, div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) / 3 * (2 * 5 ^ j * y) ≤ y ^ e * (2 * 5 ^ j * y) := by gcongr
      have h2 : (1 : ℝ) / 3 * 1 ≤ 1 / 3 * (2 * 5 ^ j * y) := by gcongr
      nlinarith
    have h5j : (0 : ℝ) < 5 ^ j := by positivity
    -- the final count
    have hgoal : (5 : ℝ) ^ j * (⌈Z⌉₊ : ℝ) ≤ (5 : ℝ) ^ (2 * (j + 1)) * Q := by
      have e1 : (5 : ℝ) ^ (2 * (j + 1)) = 25 * (5 ^ j * 5 ^ j) := by
        rw [show 2 * (j + 1) = 2 + (j + j) by ring, pow_add, pow_add]; norm_num
      have e2 : (5 : ℝ) ^ (j + 1) = 5 * 5 ^ j := by ring
      rw [e2] at hPle
      have h1 : (5 : ℝ) ^ j * (⌈Z⌉₊ : ℝ) ≤ 5 ^ j * (4 * P * Q + 1) :=
        mul_le_mul_of_nonneg_left hrZ.le h5j.le
      have h2 : 4 * P * Q ≤ 9 * 5 ^ j * Q := by
        have : 4 * P ≤ 9 * (5 : ℝ) ^ j := by linarith
        exact mul_le_mul_of_nonneg_right this hQ0.le
      have h3 : 1 ≤ 6 * (5 : ℝ) ^ j * Q := by
        rwa [div_le_iff₀' (by positivity)] at hQlow
      have h6 : 4 * P * Q + 1 ≤ 25 * (5 ^ j * Q) := by
        have : 0 < (5 : ℝ) ^ j * Q := by positivity
        linarith
      calc (5 : ℝ) ^ j * (⌈Z⌉₊ : ℝ) ≤ 5 ^ j * (4 * P * Q + 1) := h1
        _ ≤ 5 ^ j * (25 * (5 ^ j * Q)) := mul_le_mul_of_nonneg_left h6 h5j.le
        _ = (5 : ℝ) ^ (2 * (j + 1)) * Q := by rw [e1]; ring
    have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
    calc 2 * (m : ℝ) * 5 ^ j * (⌈Z⌉₊ : ℝ) = 2 * m * (5 ^ j * (⌈Z⌉₊ : ℝ)) := by ring
      _ ≤ 2 * m * ((5 : ℝ) ^ (2 * (j + 1)) * Q) := mul_le_mul_of_nonneg_left hgoal hm0
      _ = _ := by rw [hQ]; ring

/-- The sequence of `[S_{2k}(−it/r)]^r` with `r = steps k m τ ε`, for signed time and any `τ` with
`‖H_j‖ |t| ≤ τ`. -/
theorem seq_core (H : Fin m → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian) {k : ℕ} (hk : 1 ≤ k)
    {t τ ε : ℝ} (hτ : ∀ j, ‖H j‖ * |t| ≤ τ) (hτ0 : 0 ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrange : 1 ≤ 2 * m * (5 : ℝ) ^ (k - 1) * τ) :
    ‖NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j, H j) -
        wordOp H (fullWord k m t (steps k m τ ε))‖ ≤ ε ∧
      ((fullWord k m t (steps k m τ ε)).length : ℝ) ≤
        2 * m * (5 : ℝ) ^ (2 * k) * (m * τ) ^ ((1 : ℝ) + 1 / (2 * k)) / ε ^ ((1 : ℝ) / (2 * k)) := by
  obtain ⟨h1, h2, h3⟩ := steps_arith (m := m) hk hτ0 hε hε1 hrange
  refine ⟨(word_error H hH hk h1 hτ hτ0).trans h2, ?_⟩
  rw [length_fullWord _ _ _ _ hk]
  push_cast
  exact h3

theorem exp_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • A) ∈ unitaryGroup ι ℂ := by
  have h : NormedSpace.exp ((-(Complex.I * (t : ℂ))) • A) = expPath ((-Complex.I) • A) t := by
    simp only [expPath]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  rw [h]
  refine expPath_mem_unitaryGroup ?_ t
  rw [conjTranspose_smul, hA.eq, ← neg_smul]
  congr 1
  simp [Complex.star_def]

theorem wordOp_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {H : Fin m → Matrix ι ι ℂ} (hH : ∀ j, (H j).IsHermitian) (w : List (Fin m × ℝ)) :
    wordOp H w ∈ unitaryGroup ι ℂ := by
  induction w with
  | nil => exact one_mem _
  | cons e w ih =>
    have : wordOp H (e :: w) = NormedSpace.exp ((-(Complex.I * (e.2 : ℂ))) • H e.1) * wordOp H w := by
      simp [wordOp]
    rw [this]
    exact mul_mem (exp_mem_unitary (hH e.1) e.2) ih

/-- **BACS Theorem 1**. -/
theorem theorem1 : Theorem1 := by
  intro ι _ _ k m H t ε hk hH hnorm ht hε hε1 hrange
  intro r
  have hτ : ∀ j, ‖H j‖ * |t| ≤ ‖∑ j, H j‖ * t := fun j => by
    rw [abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (hnorm j) ht
  obtain ⟨h1, h2⟩ := seq_core H hH hk hτ (by positivity) hε hε1 hrange
  refine ⟨h1, wordOp_fullWord H hk t r, length_fullWord _ _ _ _ hk, h2, fun ψ hψ => ?_⟩
  have hsumH : (∑ j, H j).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => hH j
  obtain ⟨h3, h4⟩ := traceDistanceBound ι _ _ ψ (exp_mem_unitary hsumH t) (wordOp_mem_unitary hH _) hψ
  exact h4.trans (h3.trans h1)

/-! ## BACS (2) -/

theorem log_two_ge : 43 / 100 * Real.log 5 ≤ Real.log 2 := by
  have h : (43 : ℝ) * Real.log 5 ≤ 100 * Real.log 2 := by
    have := Real.log_le_log (by norm_num) (show ((5 : ℝ) ^ 43) ≤ 2 ^ 100 by norm_num)
    simpa [Real.log_pow] using this
  linarith

/-- The rounding in (2): `(2K − s)² ≤ 0.86 K`. -/
theorem round_excess {K s : ℝ} (hK : (K = 1 ∧ 1.4 ≤ s ∧ s ≤ 2.83) ∨ (K = 2 ∧ 2.8 ≤ s ∧ s ≤ 4.9) ∨
      (3 ≤ K ∧ 2 * K - 1.5 ≤ s ∧ s ≤ 2 * K + 1)) :
    (2 * K - s) ^ 2 ≤ 0.86 * K := by
  rcases hK with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨h, h1, h2⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- What the choice `k = round[½√(u + 1)]` gives, for `u ≥ 2`. -/
theorem round_facts {u : ℝ} (hu2 : 2 ≤ u) {k : ℕ} (hk : k = (round ((1 / 2 : ℝ) * √(u + 1))).toNat) :
    1 ≤ k ∧ (2 * (k : ℝ) - √u) ^ 2 ≤ 0.86 * (k : ℝ) := by
  set x : ℝ := (1 / 2 : ℝ) * √(u + 1) with hx
  have hxlow : 0.8 ≤ x := by
    have : (1.6 : ℝ) ≤ √(u + 1) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [hx]; linarith
  have hround := abs_sub_round x
  rw [abs_le] at hround
  set n : ℤ := round x with hn
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := by linarith [hround.2]
    exact_mod_cast this
  have hkn : ((k : ℕ) : ℤ) = n := by rw [hk]; exact Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k := by
    have : (1 : ℤ) ≤ (k : ℤ) := by rw [hkn]; exact hn1
    exact_mod_cast this
  have hKn : (k : ℝ) = (n : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hkn
    simpa using this
  refine ⟨hk1, ?_⟩
  set K : ℝ := (k : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hk1
  have hup : √(u + 1) ≤ 2 * K + 1 := by rw [hKn]; rw [hx] at hround; linarith [hround.2]
  have hlow : 2 * K - 1 ≤ √(u + 1) := by rw [hKn]; rw [hx] at hround; linarith [hround.1]
  have hsq : √(u + 1) ^ 2 = u + 1 := Real.sq_sqrt (by linarith)
  have hu1 : 4 * K ^ 2 - 4 * K ≤ u := by nlinarith
  have hu3 : u ≤ 4 * K ^ 2 + 4 * K := by
    have h0 : 0 ≤ √(u + 1) := Real.sqrt_nonneg _
    nlinarith
  apply round_excess
  have hsl : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ u → a ≤ √u := fun a _ h => Real.le_sqrt_of_sq_le h
  have hsu : ∀ b : ℝ, 0 ≤ b → u ≤ b ^ 2 → √u ≤ b := fun b hb h =>
    Real.sqrt_le_iff.2 ⟨hb, h⟩
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with h | h
    · left
      have hK' : K = 1 := by rw [hK, h]; norm_num
      rw [hK'] at hu3
      exact ⟨hK', hsl _ (by norm_num) (by nlinarith), hsu _ (by norm_num) (by nlinarith)⟩
    · right; left
      have hK' : K = 2 := by rw [hK, h]; norm_num
      rw [hK'] at hu1 hu3
      exact ⟨hK', hsl _ (by norm_num) (by nlinarith), hsu _ (by norm_num) (by nlinarith)⟩
  · right; right
    have hK3 : (3 : ℝ) ≤ K := by rw [hK]; exact_mod_cast h3
    exact ⟨hK3, hsl _ (by linarith) (by nlinarith), hsu _ (by linarith) (by nlinarith)⟩

/-- `2Kℓ + uℓ/(2K) ≤ ln 2 + 2√(ℓ·uℓ)` when `(2K − √u)² ≤ 0.86 K`, `ℓ = ln 5`. -/
theorem exp_arith {K u : ℝ} (hK : 1 ≤ K) (hu : 0 ≤ u) (hb : (2 * K - √u) ^ 2 ≤ 0.86 * K) :
    2 * K * Real.log 5 + u * Real.log 5 / (2 * K) ≤
      Real.log 2 + 2 * √(Real.log 5 * (u * Real.log 5)) := by
  have hlog := log_two_ge
  have hl0 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  set l := Real.log 5 with hl
  set s := √u with hs
  have hss : s ^ 2 = u := Real.sq_sqrt hu
  have hKp : 0 < K := by linarith
  have hsqrt : √(l * (u * l)) = l * s := by
    rw [show l * (u * l) = l ^ 2 * u by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hl0.le]
  rw [hsqrt]
  have key : 2 * K * l + u * l / (2 * K) - 2 * (l * s) = l * ((2 * K - s) ^ 2 / (2 * K)) := by
    rw [← hss]
    field_simp
    ring
  have hb' : (2 * K - s) ^ 2 / (2 * K) ≤ 43 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 : l * ((2 * K - s) ^ 2 / (2 * K)) ≤ l * (43 / 100) :=
    mul_le_mul_of_nonneg_left hb' hl0.le
  linarith

/-- The count in (2), from the count (1). -/
theorem count_arith {m k : ℕ} {y ε : ℝ} (hk : 1 ≤ k) (hy : 0 < y) (hε : 0 < ε)
    (hu : 0 ≤ Real.logb 5 (y / ε))
    (hb : (2 * (k : ℝ) - √(Real.logb 5 (y / ε))) ^ 2 ≤ 0.86 * (k : ℝ)) :
    2 * (m : ℝ) * (5 : ℝ) ^ (2 * k) * y ^ ((1 : ℝ) + 1 / (2 * k)) / ε ^ ((1 : ℝ) / (2 * k)) ≤
      2 * m * y * (2 * Real.exp (2 * √(Real.log 5 * Real.log (y / ε)))) := by
  have hK1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl0 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hY0 : 0 < y / ε := div_pos hy hε
  have hL : Real.log (y / ε) = Real.logb 5 (y / ε) * Real.log 5 := by
    rw [Real.logb, div_mul_cancel₀ _ hl0.ne']
  have harith := exp_arith hK1 hu hb
  rw [← hL] at harith
  set e : ℝ := (1 : ℝ) / (2 * (k : ℝ)) with he
  have heq : y ^ ((1 : ℝ) + e) / ε ^ e = y * (y / ε) ^ e := by
    rw [Real.rpow_add hy, Real.rpow_one, Real.div_rpow hy.le hε.le]
    ring
  have h5pow : (5 : ℝ) ^ (2 * k) = Real.exp (2 * (k : ℝ) * Real.log 5) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    push_cast
    ring
  have hYe : (y / ε) ^ e = Real.exp (Real.log (y / ε) / (2 * (k : ℝ))) := by
    rw [Real.rpow_def_of_pos hY0, he]
    congr 1
    ring
  have hexp2 : Real.exp (2 * (k : ℝ) * Real.log 5 + Real.log (y / ε) / (2 * (k : ℝ))) ≤
      2 * Real.exp (2 * √(Real.log 5 * Real.log (y / ε))) := by
    calc _ ≤ Real.exp (Real.log 2 + 2 * √(Real.log 5 * Real.log (y / ε))) :=
          Real.exp_le_exp.2 harith
      _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hm0 : (0 : ℝ) ≤ 2 * m * y := by positivity
  calc 2 * (m : ℝ) * 5 ^ (2 * k) * y ^ ((1 : ℝ) + e) / ε ^ e
      = 2 * m * y * Real.exp (2 * (k : ℝ) * Real.log 5 + Real.log (y / ε) / (2 * (k : ℝ))) := by
        rw [mul_div_assoc, heq, h5pow, hYe, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp2 hm0

/-- **BACS (2)**. -/
theorem eq2 : Eq2 := by
  intro ι _ _ m H t ε hH hnorm ht hε hε1 hrange
  dsimp only
  set τ := ‖∑ j, H j‖ * t with hτdef
  have hτ0 : 0 ≤ τ := by positivity
  set y : ℝ := m * τ with hy
  have hy25 : 25 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hY25 : 25 ≤ y / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hu2 : 2 ≤ Real.logb 5 (y / ε) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num
    linarith
  generalize hk : (round ((1 / 2 : ℝ) * √(Real.logb 5 (y / ε) + 1))).toNat = k
  obtain ⟨hk1, hb⟩ := round_facts hu2 hk.symm
  have hτj : ∀ j, ‖H j‖ * |t| ≤ τ := fun j => by
    rw [abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (hnorm j) ht
  have hrange' : 1 ≤ 2 * m * (5 : ℝ) ^ (k - 1) * τ := by
    have h5 : (1 : ℝ) ≤ 5 ^ (k - 1) := one_le_pow₀ (by norm_num)
    have : 2 * (m : ℝ) * 5 ^ (k - 1) * τ = 2 * 5 ^ (k - 1) * y := by rw [hy]; ring
    rw [this]
    nlinarith
  obtain ⟨h1, h2⟩ := seq_core H hH hk1 hτj hτ0 hε hε1 hrange'
  refine ⟨hk1, h1, h2.trans ((count_arith hk1 hy0 hε (by linarith) hb).trans (le_of_eq ?_))⟩
  rw [hy]; ring

end

end QCertBench.HAMSIM
