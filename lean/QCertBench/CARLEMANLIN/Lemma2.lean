import QCertBench.CARLEMANLIN.Decay
import QCertBench.CARLEMANLIN.Compare

/-!
# CARLEMANLIN: the error system and Lemma 2

* `hasDerivWithinAt_eta`: the error `ηⱼ = u^{⊗j} − ŷⱼ` obeys (4.14)–(4.15),
  `dηⱼ/dt = A^j_{j+1}η_{j+1} + A^j_jηⱼ + A^j_{j−1}η_{j−1}`, with `η₀ = 0` and `η_{N+1} = u^{⊗(N+1)}`.
* `quad_sum`: the quadratic form of the tridiagonal matrix `G` of (4.18) is controlled by its row
  sums (the diagonal-dominance step before (4.19)), leaving only the forcing term.
* `lemma2`: LKK20 Lemma 2, (4.12), in the reading of `Statement.lean`.
-/

namespace QCertBench.CARLEMANLIN.P

open Set
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The error `ηⱼ(t) = u^{⊗j}(t) − ŷⱼ(t)`. -/
noncomputable def eta (u : ℝ → Vec n) (y : (j : ℕ) → ℝ → TVec n j) (j : ℕ) (t : ℝ) : TVec n j :=
  tpow (u t) j - y j t

section errorSystem

variable {F2 : Vec2 n →L[ℝ] Vec n} {F1 : Vec n →L[ℝ] Vec n} {F0 : ℝ → Vec n} {uin : Vec n}
  {u : ℝ → Vec n} {y : (j : ℕ) → ℝ → TVec n j} {T : ℝ} {N : ℕ}

theorem eta_zero (hy : SolvesTrunc F2 F1 F0 uin T N y) (t : ℝ) : eta u y 0 t = 0 := by
  simp [eta, hy.1 t, tpow_zero (u t) uin]

theorem eta_top (hy : SolvesTrunc F2 F1 F0 uin T N y) (t : ℝ) :
    eta u y (N + 1) t = tpow (u t) (N + 1) := by
  simp [eta, hy.2.1 t]

theorem eta_init (hu : SolvesQuad F2 F1 F0 uin T u) (hy : SolvesTrunc F2 F1 F0 uin T N y) (j : ℕ)
    (h1 : 1 ≤ j) (hj : j ≤ N) : eta u y j 0 = 0 := by
  simp [eta, hu.1, hy.2.2.1 j h1 hj]

/-- (4.14)–(4.15): the error system. -/
theorem hasDerivWithinAt_eta (hu : SolvesQuad F2 F1 F0 uin T u)
    (hy : SolvesTrunc F2 F1 F0 uin T N y) (m : ℕ) (hm : m + 1 ≤ N) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (eta u y (m + 1))
      (upOp F2 (m + 1) (eta u y (m + 1 + 1) t) + diagOp F1 (m + 1) (eta u y (m + 1) t) +
        lowOp (F0 t) m (eta u y m t)) (Icc 0 T) t := by
  have h1 := hasDerivWithinAt_tpow_hier F2 F1 (hu.2 t ht) m
  have h2 := hy.2.2.2 m hm t ht
  refine (h1.sub h2).congr_deriv ?_
  simp only [eta, map_sub]
  abel

end errorSystem

/-- The row-sum bound for the tridiagonal form of (4.18): with `Y₀ = 0`, `f₀ ≤ f₂` and
`ℓ + f₂ + f₀ ≤ 0`, the partial sums are bounded by the last coupling term plus a multiple of
`Y_M²`. -/
theorem quad_sum (ℓ f2 f0 : ℝ) (hf2 : 0 ≤ f2) (hf0 : 0 ≤ f0) (h20 : f0 ≤ f2)
    (hν : ℓ + f2 + f0 ≤ 0) (Y : ℕ → ℝ) (hY0 : Y 0 = 0) :
    ∀ M : ℕ, ∑ k ∈ Finset.range M,
        (((k : ℝ) + 1) * ℓ * Y (k + 1) ^ 2 + ((k : ℝ) + 1) * f2 * Y (k + 1) * Y (k + 2) +
          ((k : ℝ) + 1) * f0 * Y (k + 1) * Y k) ≤
      M * f2 * Y M * Y (M + 1) + (M * ℓ + (M * f2 - f2 + M * f0) / 2) * Y M ^ 2
  | 0 => by simp [hY0]
  | M + 1 => by
    rw [Finset.sum_range_succ]
    have ih := quad_sum ℓ f2 f0 hf2 hf0 h20 hν Y hY0 M
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    set w : ℝ := (M * f2 + (M + 1) * f0) / 2 with hw_def
    have hw : 0 ≤ w := by positivity
    have hwc : w + (M * ℓ + (M * f2 - f2 + M * f0) / 2) ≤ 0 := by
      have : (M : ℝ) * (ℓ + f2 + f0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM hν
      rw [hw_def]
      linarith
    have q1 : 0 ≤ w * (Y (M + 1) - Y M) ^ 2 := mul_nonneg hw (sq_nonneg _)
    have q2 : 0 ≤ -(w + (M * ℓ + (M * f2 - f2 + M * f0) / 2)) * Y M ^ 2 :=
      mul_nonneg (neg_nonneg.mpr hwc) (sq_nonneg _)
    push_cast
    nlinarith

/-- `Σ_{j=1}^N f j = Σ_{k<N} f (k + 1)`. -/
theorem sum_Icc_one (f : ℕ → ℝ) : ∀ N : ℕ,
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ k ∈ Finset.range N, f (k + 1)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, sum_Icc_one f N]

/-- **LKK20 Lemma 2**, (4.12). -/
theorem lemma2 : Lemma2 := by
  intro n N F2 F1 F0 uin u y T ℓ f0 hℓ hF1 hf0 hF0 huin hR h20 h23 hu hy t ht
  have hdec := (decay F2 F1 F0 uin u T ℓ f0 hℓ hF1 hF0 huin hR hu).1
  have hν : ℓ + ‖F2‖ + f0 ≤ 0 := by
    rw [abs_of_neg hℓ] at h23
    linarith
  set ε : ℝ := N * ‖F2‖ * ‖uin‖ ^ (N + 1) with hε_def
  have hε : 0 ≤ ε := by positivity
  set Ψ : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, ‖eta u y (k + 1) s‖ ^ 2 with hΨ_def
  have herr : ∀ s, errNorm N u y s = √(Ψ s) := fun s => by
    rw [errNorm, sum_Icc_one (fun j => ‖tpow (u s) j - y j s‖ ^ 2) N]
    rfl
  -- the derivative of `Ψ`
  set Ψ' : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, 2 * ⟪eta u y (k + 1) s,
      upOp F2 (k + 1) (eta u y (k + 1 + 1) s) + diagOp F1 (k + 1) (eta u y (k + 1) s) +
        lowOp (F0 s) k (eta u y k s)⟫ with hΨ'_def
  have hΨd : ∀ s ∈ Icc 0 T, HasDerivWithinAt Ψ (Ψ' s) (Icc 0 T) s := fun s hs =>
    HasDerivWithinAt.fun_sum fun k hk =>
      (hasDerivWithinAt_eta hu hy k (Finset.mem_range.mp hk) s hs).norm_sq
  have hΨnn : ∀ s ∈ Icc 0 T, 0 ≤ Ψ s := fun s _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hΨ0 : Ψ 0 = 0 := Finset.sum_eq_zero fun k hk => by
    rw [eta_init hu hy (k + 1) (by omega) (Finset.mem_range.mp hk), norm_zero]
    ring
  -- the bound on `Ψ'`
  have hbound : ∀ s ∈ Icc 0 T, Ψ' s ≤ 2 * 0 * Ψ s + 2 * ε * √(Ψ s) := by
    intro s hs
    set Y : ℕ → ℝ := fun j => ‖eta u y j s‖ with hY_def
    have hY0 : Y 0 = 0 := by simp [Y, eta_zero hy s]
    have hterm : ∀ k ∈ Finset.range N, ⟪eta u y (k + 1) s,
        upOp F2 (k + 1) (eta u y (k + 1 + 1) s) + diagOp F1 (k + 1) (eta u y (k + 1) s) +
          lowOp (F0 s) k (eta u y k s)⟫ ≤
        ((k : ℝ) + 1) * ℓ * Y (k + 1) ^ 2 + ((k : ℝ) + 1) * ‖F2‖ * Y (k + 1) * Y (k + 2) +
          ((k : ℝ) + 1) * f0 * Y (k + 1) * Y k := by
      intro k _
      rw [inner_add_right, inner_add_right]
      have a1 : ⟪eta u y (k + 1) s, upOp F2 (k + 1) (eta u y (k + 1 + 1) s)⟫ ≤
          ((k : ℝ) + 1) * ‖F2‖ * Y (k + 1) * Y (k + 2) := by
        calc _ ≤ Y (k + 1) * ‖upOp F2 (k + 1) (eta u y (k + 1 + 1) s)‖ :=
              real_inner_le_norm _ _
          _ ≤ Y (k + 1) * (((k + 1 : ℕ) : ℝ) * ‖F2‖ * Y (k + 2)) :=
              mul_le_mul_of_nonneg_left (norm_upOp_le F2 (k + 1) _) (norm_nonneg _)
          _ = _ := by push_cast; ring
      have a2 : ⟪eta u y (k + 1) s, diagOp F1 (k + 1) (eta u y (k + 1) s)⟫ ≤
          ((k : ℝ) + 1) * ℓ * Y (k + 1) ^ 2 := by
        have := inner_diagOp_le F1 ℓ hF1 (k + 1) (eta u y (k + 1) s)
        push_cast at this
        exact this
      have a3 : ⟪eta u y (k + 1) s, lowOp (F0 s) k (eta u y k s)⟫ ≤
          ((k : ℝ) + 1) * f0 * Y (k + 1) * Y k := by
        calc _ ≤ Y (k + 1) * ‖lowOp (F0 s) k (eta u y k s)‖ := real_inner_le_norm _ _
          _ ≤ Y (k + 1) * (((k : ℝ) + 1) * ‖F0 s‖ * Y k) :=
              mul_le_mul_of_nonneg_left (norm_lowOp_le (F0 s) k _) (norm_nonneg _)
          _ ≤ Y (k + 1) * (((k : ℝ) + 1) * f0 * Y k) := by
              gcongr
              exact hF0 s hs
          _ = _ := by ring
      linarith
    have hsum := Finset.sum_le_sum hterm
    have hq := quad_sum ℓ ‖F2‖ f0 (norm_nonneg _) hf0 h20 hν Y hY0 N
    have hcN : (N * ℓ + (N * ‖F2‖ - ‖F2‖ + N * f0) / 2) * Y N ^ 2 ≤ 0 := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have : (N : ℝ) * (ℓ + ‖F2‖ + f0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN hν
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg F2]) (sq_nonneg _)
    have htop : Y (N + 1) ≤ ‖uin‖ ^ (N + 1) := by
      simp only [Y, eta_top hy s, norm_tpow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdec s hs) _
    have hYN : (N : ℝ) * Y N ≤ N * √(Ψ s) := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hN]
      · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        refine Real.le_sqrt_of_sq_le ?_
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        simp only [Ψ, Finset.sum_range_succ]
        have : 0 ≤ ∑ k ∈ Finset.range M, ‖eta u y (k + 1) s‖ ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        simp only [Y]
        linarith
    have hYNn : 0 ≤ Y N := norm_nonneg _
    have hF2n : 0 ≤ ‖F2‖ := norm_nonneg _
    have hfin : (N : ℝ) * ‖F2‖ * Y N * Y (N + 1) ≤ ε * √(Ψ s) := by
      calc (N : ℝ) * ‖F2‖ * Y N * Y (N + 1) ≤ (N : ℝ) * ‖F2‖ * Y N * ‖uin‖ ^ (N + 1) := by
            gcongr
        _ = ‖F2‖ * ‖uin‖ ^ (N + 1) * ((N : ℝ) * Y N) := by ring
        _ ≤ ‖F2‖ * ‖uin‖ ^ (N + 1) * ((N : ℝ) * √(Ψ s)) := by gcongr
        _ = ε * √(Ψ s) := by rw [hε_def]; ring
    simp only [Ψ', ← Finset.mul_sum]
    linarith
  have hB : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => ε * s) (0 * (ε * s) + ε) (Icc 0 T) s :=
    fun s _ => by
      simpa using ((hasDerivWithinAt_id s (Icc 0 T)).const_mul ε)
  have hcmp := compare (K := 0) (g := fun _ => ε) (B := fun s => ε * s) le_rfl hΨd hΨ0 hΨnn
    hbound (fun _ _ => hε) hB (by simp) t ht
  have hΨt := hΨnn t ht
  refine ⟨fun j hj1 hjN => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [herr, ← Real.sqrt_sq (norm_nonneg (tpow (u t) (i + 1) - y (i + 1) t))]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun k => ‖eta u y (k + 1) t‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  · rw [herr]
    calc √(Ψ t) ≤ ε * t := hcmp
      _ = t * N * ‖F2‖ * ‖uin‖ ^ (N + 1) := by rw [hε_def]; ring

end QCertBench.CARLEMANLIN.P
