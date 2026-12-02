import QCertBench.CARLEMANLIN.Lemma2

/-!
# CARLEMANLIN: Corollary 1

LKK20 Corollary 1 (`F₀ = 0`) by backward substitution, as in its proof (4.30)–(4.41), with each step a
comparison (`level_step`, from `compare`) instead of the integral formula (4.32)–(4.36).

* (4.28): time-uniform bounds `‖η_k‖ ≤ ‖u_in‖^k R^{N+1−k}`, from `k = N + 1` (`‖u^{⊗(N+1)}‖ ≤
  ‖u_in‖^{N+1}`, Lemma 1) down to `k = 1` (`cor428`).
* (4.29): time-dependent bounds `‖η_k(t)‖ ≤ γ_k J_k(t)`, `γ_k = N!/(k−1)! ‖F₂‖^{N+1−k}‖u_in‖^{N+1}`, where
  `J₀ = 0`, `J_{k+1}(t) = e^{kℓt} w_{N−k}(t) − kℓ J_k(t)`, `w_m = E^m/m!`, `E(t) = (1 − e^{ℓt})/(−ℓ)`.
  These satisfy the backward chain `J_k' = kℓ J_k + J_{k+1}`, `J_{N+1} ≡ 1`, and `J₁ = E^N/N!`, which is
  the nested-integral identity (4.40) that the source cites (Lemma 5.2 of [30]); here it is proved
  (`cor429`).
-/

namespace QCertBench.CARLEMANLIN.P

open Set
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ## The functions `E`, `w_m`, `J_k` -/

/-- `E(t) = (1 − e^{ℓt})/(−ℓ)`, so `E' = e^{ℓt}` and `E(0) = 0`. -/
noncomputable def Ef (ℓ t : ℝ) : ℝ := (1 - Real.exp (ℓ * t)) / (-ℓ)

/-- `w_m(t) = E(t)^m / m!`. -/
noncomputable def wf (ℓ : ℝ) (m : ℕ) (t : ℝ) : ℝ := Ef ℓ t ^ m / (m.factorial : ℝ)

/-- `J₀ = 0`, `J_{k+1}(t) = e^{kℓt} w_{N−k}(t) − kℓ J_k(t)`. -/
noncomputable def Jf (ℓ : ℝ) (N : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun t => Real.exp ((k : ℝ) * ℓ * t) * wf ℓ (N - k) t - (k : ℝ) * ℓ * Jf ℓ N k t

theorem hasDerivAt_expMul (K t : ℝ) :
    HasDerivAt (fun s => Real.exp (K * s)) (K * Real.exp (K * t)) t := by
  have h := (Real.hasDerivAt_exp (K * t)).comp t ((hasDerivAt_id t).const_mul K)
  have h' : HasDerivAt (fun s => Real.exp (K * s)) (Real.exp (K * id t) * (K * 1)) t := h
  convert h' using 1
  simp only [id, mul_one]
  ring

theorem hasDerivAt_Ef {ℓ : ℝ} (hℓ : ℓ ≠ 0) (t : ℝ) : HasDerivAt (Ef ℓ) (Real.exp (ℓ * t)) t := by
  have h := ((hasDerivAt_expMul ℓ t).const_sub 1).div_const (-ℓ)
  refine h.congr_deriv ?_
  field_simp

theorem hasDerivAt_wf_succ {ℓ : ℝ} (hℓ : ℓ ≠ 0) (m : ℕ) (t : ℝ) :
    HasDerivAt (wf ℓ (m + 1)) (Real.exp (ℓ * t) * wf ℓ m t) t := by
  have h := ((hasDerivAt_Ef hℓ t).pow (m + 1)).div_const ((m + 1).factorial : ℝ)
  refine h.congr_deriv ?_
  simp only [wf, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem wf_zero (ℓ t : ℝ) : wf ℓ 0 t = 1 := by simp [wf]

theorem wf_succ_at_zero (ℓ : ℝ) (m : ℕ) : wf ℓ (m + 1) 0 = 0 := by simp [wf, Ef]

theorem wf_nonneg {ℓ : ℝ} (hℓ : ℓ < 0) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ wf ℓ m t := by
  have hE : 0 ≤ Ef ℓ t := by
    refine div_nonneg ?_ (by linarith)
    have : Real.exp (ℓ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  unfold wf
  positivity

/-- `J_k' = e^{kℓt} w_{N−k}` for `1 ≤ k ≤ N`. -/
theorem hasDerivAt_Jf {ℓ : ℝ} (hℓ : ℓ ≠ 0) {N : ℕ} :
    ∀ k : ℕ, k < N → ∀ t : ℝ,
      HasDerivAt (Jf ℓ N (k + 1)) (Real.exp (((k : ℝ) + 1) * ℓ * t) * wf ℓ (N - (k + 1)) t) t
  | 0, hk, t => by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hJ : Jf ℓ (M + 1) (0 + 1) = wf ℓ (M + 1) := by
      funext s
      simp [Jf]
    rw [hJ]
    refine (hasDerivAt_wf_succ hℓ M t).congr_deriv ?_
    simp
  | k + 1, hk, t => by
    obtain ⟨M, hM⟩ : ∃ M, N - (k + 1) = M + 1 := ⟨N - (k + 1) - 1, by omega⟩
    have hJ : Jf ℓ N (k + 1 + 1) = fun s => Real.exp (((k + 1 : ℕ) : ℝ) * ℓ * s) *
        wf ℓ (N - (k + 1)) s - ((k + 1 : ℕ) : ℝ) * ℓ * Jf ℓ N (k + 1) s := rfl
    rw [hJ, hM]
    have h1 := hasDerivAt_expMul (((k + 1 : ℕ) : ℝ) * ℓ) t
    have h2 := hasDerivAt_wf_succ hℓ M t
    have h3 := hasDerivAt_Jf hℓ (N := N) k (by omega) t
    have h := (h1.mul h2).sub (h3.const_mul (((k + 1 : ℕ) : ℝ) * ℓ))
    refine h.congr_deriv ?_
    rw [hM, show N - (k + 1 + 1) = M by omega]
    have he : Real.exp ((((k + 1 : ℕ) : ℝ) + 1) * ℓ * t) =
        Real.exp (((k + 1 : ℕ) : ℝ) * ℓ * t) * Real.exp (ℓ * t) := by
      rw [← Real.exp_add]
      ring_nf
    rw [he]
    push_cast
    ring

theorem Jf_at_zero (ℓ : ℝ) {N : ℕ} : ∀ k : ℕ, k ≤ N → Jf ℓ N k 0 = 0
  | 0, _ => rfl
  | k + 1, hk => by
    obtain ⟨M, hM⟩ : ∃ M, N - k = M + 1 := ⟨N - k - 1, by omega⟩
    show Real.exp ((k : ℝ) * ℓ * 0) * wf ℓ (N - k) 0 - (k : ℝ) * ℓ * Jf ℓ N k 0 = 0
    rw [hM, wf_succ_at_zero, Jf_at_zero ℓ k (by omega)]
    ring

theorem Jf_nonneg {ℓ : ℝ} (hℓ : ℓ < 0) {N : ℕ} : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ Jf ℓ N k t
  | 0, _, _ => le_rfl
  | k + 1, t, ht => by
    show 0 ≤ Real.exp ((k : ℝ) * ℓ * t) * wf ℓ (N - k) t - (k : ℝ) * ℓ * Jf ℓ N k t
    have h1 := mul_nonneg (Real.exp_pos ((k : ℝ) * ℓ * t)).le (wf_nonneg hℓ (N - k) ht)
    have h2 : 0 ≤ -((k : ℝ) * ℓ) * Jf ℓ N k t :=
      mul_nonneg (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (Jf_nonneg hℓ k t ht)
    linarith

/-- `J_{N+1} ≡ 1`. -/
theorem Jf_top {ℓ : ℝ} (hℓ : ℓ ≠ 0) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) : Jf ℓ N (N + 1) t = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hJ : Jf ℓ (M + 1) (M + 1 + 1) = fun s => Real.exp (((M + 1 : ℕ) : ℝ) * ℓ * s) *
      wf ℓ (M + 1 - (M + 1)) s - ((M + 1 : ℕ) : ℝ) * ℓ * Jf ℓ (M + 1) (M + 1) s := rfl
  have hd : ∀ s, HasDerivAt (Jf ℓ (M + 1) (M + 1 + 1)) 0 s := by
    intro s
    have hw : Jf ℓ (M + 1) (M + 1 + 1) = fun s => Real.exp (((M + 1 : ℕ) : ℝ) * ℓ * s) -
        ((M + 1 : ℕ) : ℝ) * ℓ * Jf ℓ (M + 1) (M + 1) s := by
      funext s
      rw [hJ]
      simp [wf]
    rw [hw]
    have h1 := hasDerivAt_expMul (((M + 1 : ℕ) : ℝ) * ℓ) s
    have h3 := hasDerivAt_Jf hℓ (N := M + 1) M (by omega) s
    refine (h1.sub (h3.const_mul (((M + 1 : ℕ) : ℝ) * ℓ))).congr_deriv ?_
    simp only [Nat.sub_self, wf_zero]
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hc]
  show Real.exp (((M + 1 : ℕ) : ℝ) * ℓ * 0) * wf ℓ (M + 1 - (M + 1)) 0 -
    ((M + 1 : ℕ) : ℝ) * ℓ * Jf ℓ (M + 1) (M + 1) 0 = 1
  rw [Nat.sub_self, wf_zero, Jf_at_zero ℓ (M + 1) le_rfl]
  simp

/-! ## The backward substitution -/

section

variable {F2 : Vec2 n →L[ℝ] Vec n} {F1 : Vec n →L[ℝ] Vec n} {uin : Vec n}
  {u : ℝ → Vec n} {y : (j : ℕ) → ℝ → TVec n j} {T ℓ : ℝ} {N : ℕ}

/-- One step of the backward substitution (`F₀ = 0`): a bound `b` on `‖η_{m+2}‖` gives a bound `B` on
`‖η_{m+1}‖` whenever `B' = (m+1)ℓB + (m+1)‖F₂‖b` and `B(0) ≥ 0`. -/
theorem level_step (hℓ : ℓ < 0) (hF1 : ∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2)
    (hu : SolvesQuad F2 F1 (fun _ => 0) uin T u) (hy : SolvesTrunc F2 F1 (fun _ => 0) uin T N y)
    (m : ℕ) (hm : m + 1 ≤ N) (b B : ℝ → ℝ)
    (hb : ∀ t ∈ Icc 0 T, ‖eta u y (m + 1 + 1) t‖ ≤ b t)
    (hB : ∀ t ∈ Icc 0 T, HasDerivWithinAt B
      (((m : ℝ) + 1) * ℓ * B t + ((m : ℝ) + 1) * ‖F2‖ * b t) (Icc 0 T) t)
    (hB0 : 0 ≤ B 0) :
    ∀ t ∈ Icc 0 T, ‖eta u y (m + 1) t‖ ≤ B t := by
  set Ψ : ℝ → ℝ := fun s => ‖eta u y (m + 1) s‖ ^ 2 with hΨ_def
  have hΨd := fun s (hs : s ∈ Icc 0 T) => (hasDerivWithinAt_eta hu hy m hm s hs).norm_sq
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, eta_init hu hy (m + 1) (by omega) hm]
  have hΨnn : ∀ s ∈ Icc 0 T, 0 ≤ Ψ s := fun s _ => sq_nonneg _
  have hb0 : ∀ s ∈ Icc 0 T, 0 ≤ b s := fun s hs => (norm_nonneg _).trans (hb s hs)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hcmp := compare (K := ((m : ℝ) + 1) * ℓ) (g := fun s => ((m : ℝ) + 1) * ‖F2‖ * b s) (B := B)
    (mul_nonpos_of_nonneg_of_nonpos hm0 hℓ.le) hΨd hΨ0 hΨnn
    (fun s hs => by
      have hsq : √(Ψ s) = ‖eta u y (m + 1) s‖ := Real.sqrt_sq (norm_nonneg _)
      rw [hsq]
      simp only [lowOp_zero', LinearMap.zero_apply, add_zero, inner_add_right]
      have a1 : ⟪eta u y (m + 1) s, upOp F2 (m + 1) (eta u y (m + 1 + 1) s)⟫ ≤
          ‖eta u y (m + 1) s‖ * (((m : ℝ) + 1) * ‖F2‖ * b s) := by
        calc _ ≤ ‖eta u y (m + 1) s‖ * ‖upOp F2 (m + 1) (eta u y (m + 1 + 1) s)‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖eta u y (m + 1) s‖ * (((m + 1 : ℕ) : ℝ) * ‖F2‖ * ‖eta u y (m + 1 + 1) s‖) :=
              mul_le_mul_of_nonneg_left (norm_upOp_le F2 (m + 1) _) (norm_nonneg _)
          _ ≤ ‖eta u y (m + 1) s‖ * (((m + 1 : ℕ) : ℝ) * ‖F2‖ * b s) := by
              gcongr
              exact hb s hs
          _ = _ := by push_cast; ring
      have a2 := inner_diagOp_le F1 ℓ hF1 (m + 1) (eta u y (m + 1) s)
      push_cast at a2
      linarith)
    (fun s hs => mul_nonneg (mul_nonneg hm0 (norm_nonneg _)) (hb0 s hs)) hB hB0
  intro t ht
  have h := hcmp t ht
  rwa [show √(Ψ t) = ‖eta u y (m + 1) t‖ from Real.sqrt_sq (norm_nonneg _)] at h

theorem Rnum_zero (hℓ : ℓ < 0) : Rnum F2 uin ℓ 0 = ‖uin‖ * ‖F2‖ / (-ℓ) := by
  simp [Rnum, abs_of_neg hℓ]

/-- (4.28), by backward induction: `‖η_k‖ ≤ ‖u_in‖^k R^d` when `k + d = N + 1`. -/
theorem cor428 (hℓ : ℓ < 0) (hF1 : ∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2) (huin : uin ≠ 0)
    (hR : Rnum F2 uin ℓ 0 < 1) (hu : SolvesQuad F2 F1 (fun _ => 0) uin T u)
    (hy : SolvesTrunc F2 F1 (fun _ => 0) uin T N y) :
    ∀ d k : ℕ, k + d = N + 1 → ∀ t ∈ Icc 0 T,
      ‖eta u y k t‖ ≤ ‖uin‖ ^ k * Rnum F2 uin ℓ 0 ^ d := by
  have hdec := (decay F2 F1 (fun _ => 0) uin u T ℓ 0 hℓ hF1 (fun _ _ => by simp) huin hR hu).1
  have hR0 : 0 ≤ Rnum F2 uin ℓ 0 := by
    rw [Rnum_zero hℓ]
    exact div_nonneg (by positivity) (by linarith)
  intro d
  induction d with
  | zero =>
    intro k hk t ht
    obtain rfl : k = N + 1 := by omega
    rw [eta_top hy t, norm_tpow, pow_zero, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdec t ht) _
  | succ d ih =>
    intro k hk t ht
    rcases k with _ | m
    · rw [eta_zero hy t, norm_zero]
      positivity
    · have hm : m + 1 ≤ N := by omega
      set C : ℝ := ‖uin‖ ^ (m + 1 + 1) * Rnum F2 uin ℓ 0 ^ d with hC_def
      have hC : 0 ≤ C := by positivity
      set c : ℝ := ‖F2‖ * C / (-ℓ) with hc_def
      have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith)
      set K : ℝ := ((m : ℝ) + 1) * ℓ with hK_def
      have h := level_step hℓ hF1 hu hy m hm (fun _ => C) (fun s => c * (1 - Real.exp (K * s)))
        (fun s hs => ih (m + 1 + 1) (by omega) s hs)
        (fun s _ => by
          refine (((hasDerivAt_expMul K s).const_sub 1).const_mul c).hasDerivWithinAt.congr_deriv ?_
          have hl : ℓ ≠ 0 := hℓ.ne
          rw [hc_def, hK_def]
          field_simp
          ring)
        (by simp) t ht
      have hle1 : 1 - Real.exp (K * t) ≤ 1 := by linarith [Real.exp_pos (K * t)]
      calc ‖eta u y (m + 1) t‖ ≤ c * (1 - Real.exp (K * t)) := h
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left hle1 hc
        _ = ‖uin‖ ^ (m + 1) * Rnum F2 uin ℓ 0 ^ (d + 1) := by
          rw [hc_def, hC_def, Rnum_zero hℓ]
          have : -ℓ ≠ 0 := by linarith
          field_simp
          ring

/-- (4.29), by backward induction: `‖η_k(t)‖ ≤ N!/(k−1)! ‖F₂‖^d ‖u_in‖^{N+1} J_k(t)` when
`k + d = N + 1` (`N!/(k−1)!` is `N.descFactorial d`). -/
theorem cor429 (hℓ : ℓ < 0) (hF1 : ∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2) (huin : uin ≠ 0)
    (hR : Rnum F2 uin ℓ 0 < 1) (hu : SolvesQuad F2 F1 (fun _ => 0) uin T u)
    (hy : SolvesTrunc F2 F1 (fun _ => 0) uin T N y) (hN : 1 ≤ N) :
    ∀ d k : ℕ, k + d = N + 1 → ∀ t ∈ Icc 0 T,
      ‖eta u y k t‖ ≤ (N.descFactorial d : ℝ) * ‖F2‖ ^ d * ‖uin‖ ^ (N + 1) * Jf ℓ N k t := by
  have hdec := (decay F2 F1 (fun _ => 0) uin u T ℓ 0 hℓ hF1 (fun _ _ => by simp) huin hR hu).1
  intro d
  induction d with
  | zero =>
    intro k hk t ht
    obtain rfl : k = N + 1 := by omega
    rw [eta_top hy t, norm_tpow, Jf_top hℓ.ne hN]
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, one_mul, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdec t ht) _
  | succ d ih =>
    intro k hk t ht
    rcases k with _ | m
    · rw [eta_zero hy t, norm_zero]
      simp [Jf]
    · have hm : m + 1 ≤ N := by omega
      set γ0 : ℝ := (N.descFactorial d : ℝ) * ‖F2‖ ^ d * ‖uin‖ ^ (N + 1) with hγ0
      set γ1 : ℝ := (N.descFactorial (d + 1) : ℝ) * ‖F2‖ ^ (d + 1) * ‖uin‖ ^ (N + 1) with hγ1
      have hdesc : (N.descFactorial (d + 1) : ℝ) = ((m : ℝ) + 1) * N.descFactorial d := by
        rw [Nat.descFactorial_succ, show N - d = m + 1 by omega]
        push_cast
        ring
      have h := level_step hℓ hF1 hu hy m hm (fun s => γ0 * Jf ℓ N (m + 1 + 1) s)
        (fun s => γ1 * Jf ℓ N (m + 1) s)
        (fun s hs => ih (m + 1 + 1) (by omega) s hs)
        (fun s _ => by
          refine ((hasDerivAt_Jf hℓ.ne m (by omega) s).const_mul γ1).hasDerivWithinAt.congr_deriv ?_
          have hJ : Jf ℓ N (m + 1 + 1) s = Real.exp (((m + 1 : ℕ) : ℝ) * ℓ * s) *
              wf ℓ (N - (m + 1)) s - ((m + 1 : ℕ) : ℝ) * ℓ * Jf ℓ N (m + 1) s := rfl
          rw [hJ, hγ1, hγ0, hdesc]
          push_cast
          ring)
        (by rw [Jf_at_zero ℓ (m + 1) hm]; simp) t ht
      simpa [hγ1] using h

/-- **LKK20 Corollary 1**, (4.28) and (4.29). -/
theorem corollary1 : Corollary1 := by
  intro n N F2 F1 uin u y T ℓ hℓ hF1 huin hR hu hy t ht
  refine ⟨fun j hj1 hjN => ?_, fun hN => ?_⟩
  · exact cor428 hℓ hF1 huin hR hu hy (N + 1 - j) j (by omega) t ht
  · have h := cor429 hℓ hF1 huin hR hu hy hN N 1 (by omega) t ht
    have hJ1 : Jf ℓ N 1 t = wf ℓ N t := by simp [Jf]
    rw [hJ1, Nat.descFactorial_self] at h
    refine h.trans (le_of_eq ?_)
    rw [Rnum_zero hℓ, wf, Ef]
    have key : ∀ (L E a f k : ℝ), L ≠ 0 → k ≠ 0 →
        k * f ^ N * a ^ (N + 1) * ((E / L) ^ N / k) = a * (a * f / L) ^ N * E ^ N := by
      intro L E a f k hL hk
      rw [div_pow, div_pow, mul_pow]
      field_simp
      ring
    exact key (-ℓ) (1 - Real.exp (ℓ * t)) ‖uin‖ ‖F2‖ (N.factorial : ℝ) (by linarith)
      (by positivity)

end

end QCertBench.CARLEMANLIN.P
