import QCertBench.QUNIONBOUND.Pure

/-!
# QUNIONBOUND: (1-b) for pure states, through Lemma 2

Gao (arXiv:1410.5688v2), pp. 8–9 and Appendices A–B, in terms of the cosines and sines of Gao's
angles: `c = cos θ_k = ‖P_kψ_{k−1}‖`, `s = sin θ_k`, `cb = cos β_k = |⟨ψ_k, ψ⟩|`,
`sa = sin α_k = ‖(I − P_k)ψ‖`, `ca = cos α_N = ‖P_Nψ‖`.
* `cs_bound`: `pt + qr ≤ √((p²/W + q²)(Wt² + r²))`, which completes Appendix A's minimization.
* `base13`: (13) as `cos θ_N ≥ cos α_N cos β_{N−1} − sin α_N sin β_{N−1}`.
* `lemma2_real`: **Lemma 2**, `cos θ_k a_k ≥ a_{k−1}`, for `1 ≤ k ≤ N − 1` (QUB-1), with Appendix A's
  substitution `cos β_k cos θ_k ≥ cos β_{k−1} − sin θ_k sin α_k ≥ 0`.
* `appB`: (15), Appendix B; `ineq16`: (16).
* `chain`: (13), (14) along the list of measurements (`aSeq` is Gao's `a_k`); `prob_lower`: the
  probability bound for pure states, with the case of an undefined `ψ_k` handled by the prefix.
-/

namespace QCertBench.QUNIONBOUND

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY
open scoped InnerProductSpace

noncomputable section

/-! ## Real inequalities -/

/-- Cauchy–Schwarz: `pt + qr ≤ √((p²/W + q²)(Wt² + r²))` for `W > 0`. -/
lemma cs_bound {p q t r W : ℝ} (hW : 0 < W) :
    p * t + q * r ≤ √((p ^ 2 / W + q ^ 2) * (W * t ^ 2 + r ^ 2)) := by
  have hid : (p ^ 2 / W + q ^ 2) * (W * t ^ 2 + r ^ 2) - (p * t + q * r) ^ 2 =
      (p * r - q * W * t) ^ 2 / W := by
    field_simp
    ring
  have h : (p * t + q * r) ^ 2 ≤ (p ^ 2 / W + q ^ 2) * (W * t ^ 2 + r ^ 2) := by
    have : 0 ≤ (p * r - q * W * t) ^ 2 / W := div_nonneg (sq_nonneg _) hW.le
    linarith
  calc p * t + q * r ≤ |p * t + q * r| := le_abs_self _
    _ = √((p * t + q * r) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

/-- **(13)**: from Gao's (10) with `cos γ ≤ 1`, `cos α cos β' − sin α sin β' ≤ cos θ`. -/
lemma base13 {c s ca sa cb : ℝ} (_hc : 0 ≤ c) (_hs : 0 ≤ s) (hca : 0 ≤ ca) (hsa : 0 ≤ sa)
    (hcs : c ^ 2 + s ^ 2 = 1) (hcas : ca ^ 2 + sa ^ 2 = 1) (hcb : 0 ≤ cb)
    (h : cb ≤ c * ca + s * sa) : ca * cb - sa * √(1 - cb ^ 2) ≤ c := by
  have hlag : (c * ca + s * sa) ^ 2 + (s * ca - c * sa) ^ 2 = 1 := by
    have : (c * ca + s * sa) ^ 2 + (s * ca - c * sa) ^ 2 = (c ^ 2 + s ^ 2) * (ca ^ 2 + sa ^ 2) := by
      ring
    rw [this, hcs, hcas, one_mul]
  have hsb : s * ca - c * sa ≤ √(1 - cb ^ 2) := by
    have h1 : (s * ca - c * sa) ^ 2 ≤ 1 - cb ^ 2 := by
      have : cb ^ 2 ≤ (c * ca + s * sa) ^ 2 := pow_le_pow_left₀ hcb h 2
      linarith
    calc s * ca - c * sa ≤ |s * ca - c * sa| := le_abs_self _
      _ = √((s * ca - c * sa) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(1 - cb ^ 2) := Real.sqrt_le_sqrt h1
  have h1 := mul_le_mul_of_nonneg_left h hca
  have h2 := mul_le_mul_of_nonneg_left hsb hsa
  have h3 : ca * (c * ca + s * sa) - sa * (s * ca - c * sa) = c * (ca ^ 2 + sa ^ 2) := by ring
  rw [hcas, mul_one] at h3
  linarith

/-- Appendix A's quadratic in `x = sin θ_k`, completed: with `t = s − cb' sa/W`,
`W t² + (c²(1 + U) − (cb' − s sa)²) = (1 + U)V/W` when `c² + s² = 1`. -/
lemma appA_square {c s cb' sa U : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hW : 0 < 1 + (sa ^ 2 + U)) :
    (1 + (sa ^ 2 + U)) * (s - cb' * sa / (1 + (sa ^ 2 + U))) ^ 2 +
        (c ^ 2 * (1 + U) - (cb' - s * sa) ^ 2) =
      (1 + U) * (1 - cb' ^ 2 + (sa ^ 2 + U)) / (1 + (sa ^ 2 + U)) := by
  rw [show c ^ 2 = 1 - s ^ 2 by linarith]
  field_simp
  ring

/-- `cos²α_N sin²α_k/W + ∑_{k+1}^N ε = (1 + U) ∑_k^N ε / W` (`cos²α_N = 1 − ε_N`). -/
lemma appA_coef {sa ca e U : ℝ} (hcae : ca ^ 2 + e = 1) (hW : 0 < 1 + (sa ^ 2 + U)) :
    (ca * sa) ^ 2 / (1 + (sa ^ 2 + U)) + (U + e) =
      (1 + U) * (sa ^ 2 + (U + e)) / (1 + (sa ^ 2 + U)) := by
  rw [mul_pow, show ca ^ 2 = 1 - e by linarith]
  field_simp
  ring

/-- Appendix A's minimum, by Cauchy–Schwarz: for `R = c²(1 + U) − (cb' − s sa)² ≥ 0`,
`ca sa s + √T √R ≤ ca sa² cb'/W + (1 + U)/W · √T' √V`. -/
lemma appA_min {c s cb' sa ca e U : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (_hca : 0 ≤ ca) (he : 0 ≤ e)
    (hcae : ca ^ 2 + e = 1) (hU : 0 ≤ U) (_hV : 0 ≤ 1 - cb' ^ 2 + (sa ^ 2 + U))
    (hR : 0 ≤ c ^ 2 * (1 + U) - (cb' - s * sa) ^ 2) :
    ca * sa * s + √(U + e) * √(c ^ 2 * (1 + U) - (cb' - s * sa) ^ 2) ≤
      ca * sa ^ 2 * cb' / (1 + (sa ^ 2 + U)) +
        (1 + U) / (1 + (sa ^ 2 + U)) *
          (√(sa ^ 2 + (U + e)) * √(1 - cb' ^ 2 + (sa ^ 2 + U))) := by
  have hW : 0 < 1 + (sa ^ 2 + U) := by positivity
  have hcs' := cs_bound (p := ca * sa) (q := √(U + e))
    (t := s - cb' * sa / (1 + (sa ^ 2 + U))) (r := √(c ^ 2 * (1 + U) - (cb' - s * sa) ^ 2)) hW
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hR, appA_coef hcae hW, appA_square hcs hW] at hcs'
  have hroot : √((1 + U) * (sa ^ 2 + (U + e)) / (1 + (sa ^ 2 + U)) *
      ((1 + U) * (1 - cb' ^ 2 + (sa ^ 2 + U)) / (1 + (sa ^ 2 + U)))) =
      (1 + U) / (1 + (sa ^ 2 + U)) *
        (√(sa ^ 2 + (U + e)) * √(1 - cb' ^ 2 + (sa ^ 2 + U))) := by
    rw [show (1 + U) * (sa ^ 2 + (U + e)) / (1 + (sa ^ 2 + U)) *
        ((1 + U) * (1 - cb' ^ 2 + (sa ^ 2 + U)) / (1 + (sa ^ 2 + U))) =
        ((1 + U) / (1 + (sa ^ 2 + U))) ^ 2 * ((sa ^ 2 + (U + e)) * (1 - cb' ^ 2 + (sa ^ 2 + U)))
        by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
  rw [hroot] at hcs'
  have hsplit : ca * sa * s = ca * sa * (s - cb' * sa / (1 + (sa ^ 2 + U))) +
      ca * sa ^ 2 * cb' / (1 + (sa ^ 2 + U)) := by
    field_simp
    ring
  rw [hsplit]
  linarith

/-- **Lemma 2** (Gao p. 9, proof in Appendix A), for `1 ≤ k ≤ N − 1`: with
`a_k = (cos α_N cos β_k − √(∑_{k+1}^N sin²α_i) √(sin²β_k + ∑_{k+1}^{N−1} sin²α_i)) / (1 + ∑_{k+1}^{N−1} sin²α_i)`,
`cos θ_k · a_k ≥ a_{k−1}`. Here `U = ∑_{k+1}^{N−1} sin²α_i`, `e = sin²α_N`, `sa = sin α_k`,
`cb = cos β_k`, `cb' = cos β_{k−1}`; the hypotheses are Gao's (10) (`h10`) and Appendix A's
`cos β_{k−1} − sin θ_k sin α_k ≥ 0` (`hL`). -/
lemma lemma2_real {c s cb cb' sa ca e U : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hcb0 : 0 ≤ cb) (hcb1 : cb ≤ 1) (hcb'1 : cb' ≤ 1) (hsa : 0 ≤ sa) (hca : 0 ≤ ca) (he : 0 ≤ e)
    (hcae : ca ^ 2 + e = 1) (hU : 0 ≤ U) (h10 : cb' ≤ c * cb + s * sa) (hL : s * sa ≤ cb') :
    (ca * cb' - √(sa ^ 2 + (U + e)) * √(1 - cb' ^ 2 + (sa ^ 2 + U))) / (1 + (sa ^ 2 + U)) ≤
      c * ((ca * cb - √(U + e) * √(1 - cb ^ 2 + U)) / (1 + U)) := by
  have hW : 0 < 1 + (sa ^ 2 + U) := by positivity
  have hU1 : 0 < 1 + U := by linarith
  have hL0 : 0 ≤ cb' - s * sa := by linarith
  have hcb'0 : 0 ≤ cb' := le_trans (mul_nonneg hs hsa) hL
  have hLy : cb' - s * sa ≤ c * cb := by linarith
  have hy : c * cb ≤ c := mul_le_of_le_one_right hc hcb1
  have hcc : c ≤ 1 := by nlinarith
  -- `cos θ_k √(sin²β_k + U) = √(c²(1 + U) − y²)` with `y = cos θ_k cos β_k`
  have hsq : c * √(1 - cb ^ 2 + U) = √(c ^ 2 * (1 + U) - (c * cb) ^ 2) := by
    rw [show c ^ 2 * (1 + U) - (c * cb) ^ 2 = c ^ 2 * (1 - cb ^ 2 + U) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hLsq : (cb' - s * sa) ^ 2 ≤ (c * cb) ^ 2 := pow_le_pow_left₀ hL0 hLy 2
  have hysq : (c * cb) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (mul_nonneg hc hcb0) hy 2
  have hR0 : 0 ≤ c ^ 2 * (1 + U) - (cb' - s * sa) ^ 2 := by nlinarith [sq_nonneg c]
  -- Appendix A's substitution: the expression increases with `y ≥ cos β_{k−1} − sin θ_k sin α_k`
  have hmono : ca * (cb' - s * sa) - √(U + e) * √(c ^ 2 * (1 + U) - (cb' - s * sa) ^ 2) ≤
      ca * (c * cb) - √(U + e) * √(c ^ 2 * (1 + U) - (c * cb) ^ 2) := by
    have h1 : ca * (cb' - s * sa) ≤ ca * (c * cb) := mul_le_mul_of_nonneg_left hLy hca
    have h2 : √(c ^ 2 * (1 + U) - (c * cb) ^ 2) ≤ √(c ^ 2 * (1 + U) - (cb' - s * sa) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (U + e))
    linarith
  have hV : 0 ≤ 1 - cb' ^ 2 + (sa ^ 2 + U) := by
    have : cb' ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg sa]
  have hmin := appA_min hcs hca he hcae hU hV hR0
  have hfrac : (1 + U) / (1 + (sa ^ 2 + U)) * (ca * cb') =
      ca * cb' - ca * sa ^ 2 * cb' / (1 + (sa ^ 2 + U)) := by
    field_simp
    ring
  -- `(1 + U) a_{k−1} ≤ cos θ_k a_k (1 + U)`
  have hfin : (1 + U) / (1 + (sa ^ 2 + U)) *
      (ca * cb' - √(sa ^ 2 + (U + e)) * √(1 - cb' ^ 2 + (sa ^ 2 + U))) ≤
      c * (ca * cb - √(U + e) * √(1 - cb ^ 2 + U)) := by
    have hexp : c * (ca * cb - √(U + e) * √(1 - cb ^ 2 + U)) =
        ca * (c * cb) - √(U + e) * (c * √(1 - cb ^ 2 + U)) := by ring
    rw [hexp, hsq, mul_sub, hfrac]
    have hs' : ca * (cb' - s * sa) = ca * cb' - ca * sa * s := by ring
    rw [hs'] at hmono
    linarith
  have hlhs : (ca * cb' - √(sa ^ 2 + (U + e)) * √(1 - cb' ^ 2 + (sa ^ 2 + U))) /
      (1 + (sa ^ 2 + U)) = (1 + U) / (1 + (sa ^ 2 + U)) *
        (ca * cb' - √(sa ^ 2 + (U + e)) * √(1 - cb' ^ 2 + (sa ^ 2 + U))) / (1 + U) := by
    field_simp
  rw [hlhs, mul_div_assoc']
  exact div_le_div_of_nonneg_right hfin hU1.le

/-- **(15)**, Gao's Appendix B (with `cos β_0 = 1`): `a_0 ≥ (1 − ∑ε)/(1 + ∑ε)` when `∑ε ≤ ½`. -/
lemma appB {ca e U : ℝ} (hca : 0 ≤ ca) (he : 0 ≤ e) (hcae : ca ^ 2 + e = 1) (hU : 0 ≤ U)
    (hS : U + e ≤ 1 / 2) :
    (1 - (U + e)) / (1 + (U + e)) ≤ (ca * 1 - √(U + e) * √(1 - 1 ^ 2 + U)) / (1 + U) := by
  have hS0 : 0 ≤ U + e := by linarith
  rw [show (1 : ℝ) - 1 ^ 2 + U = U by ring, mul_one, ← Real.sqrt_mul hS0]
  set S := U + e with hSdef
  set A := √(S * U) with hAdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = S * U := Real.sq_sqrt (by positivity)
  have hca1 : ca ≤ 1 := by nlinarith
  -- `√(S(S − e)) ≤ S cos α_N`
  have hAS : A ≤ S * ca := by
    rw [hAdef]
    calc √(S * U) ≤ √((S * ca) ^ 2) := Real.sqrt_le_sqrt (by
          rw [mul_pow, show ca ^ 2 = 1 - e by linarith, show U = S - e by linarith]
          nlinarith [mul_nonneg (mul_nonneg hS0 he) (by linarith : (0 : ℝ) ≤ 1 - S)])
      _ = S * ca := Real.sqrt_sq (by positivity)
  -- `1 − cos α_N ≤ S − √(S(S − e))`
  have hkey : 1 - ca ≤ S - A := by
    by_cases hz : S + A = 0
    · have hS' : S = 0 := by linarith
      have he' : e = 0 := by linarith
      have hca' : ca = 1 := by nlinarith
      rw [hca', hS']
      linarith
    · have hpos : 0 < (S + A) * (1 + ca) := by
        have : 0 < S + A := lt_of_le_of_ne (by positivity) (Ne.symm hz)
        positivity
      refine le_of_mul_le_mul_right ?_ hpos
      have h1 : (1 - ca) * (1 + ca) = e := by nlinarith
      have h2 : (S - A) * (S + A) = S * e := by nlinarith
      have h3 : e * A ≤ e * (S * ca) := mul_le_mul_of_nonneg_left hAS he
      calc (1 - ca) * ((S + A) * (1 + ca)) = e * (S + A) := by rw [← h1]; ring
        _ ≤ S * e * (1 + ca) := by nlinarith
        _ = (S - A) * ((S + A) * (1 + ca)) := by rw [← h2]; ring
  have hnum : 1 - S ≤ ca - A := by linarith
  have h1S : 0 ≤ 1 - S := by linarith
  calc (1 - S) / (1 + S) ≤ (1 - S) / (1 + U) :=
        div_le_div_of_nonneg_left h1S (by linarith) (by linarith)
    _ ≤ (ca - A) / (1 + U) := div_le_div_of_nonneg_right hnum (by linarith)

/-- **(16)**: `(1 − S)/(1 + S) ≥ 1 − 2S`. -/
lemma ineq16 {S : ℝ} (hS : 0 ≤ S) : 1 - 2 * S ≤ (1 - S) / (1 + S) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-! ## Along the measurements -/

variable {n : ℕ}

/-- Gao's `cos β` for a state `u`: `|⟨u, ψ⟩|`. -/
def cbeta (ψ u : State n) : ℝ :=
  ‖⟪u, ψ⟫_ℂ‖

/-- Gao's `a_k` for the state `u = ψ_k` and the remaining measurements `L ++ [R]` (`R` is `P_N`):
`(cos α_N cos β_k − √(∑_{L ++ [R]} ε) √(sin²β_k + ∑_L ε)) / (1 + ∑_L ε)`. -/
def aSeq (ψ u : State n) (L : List (Op n)) (R : Op n) : ℝ :=
  (‖act R ψ‖ * cbeta ψ u - √(epsL ψ (L ++ [R])) * √(1 - cbeta ψ u ^ 2 + epsL ψ L)) /
    (1 + epsL ψ L)

lemma cbeta_le_one {ψ u : State n} (hψ : ‖ψ‖ = 1) (hu : ‖u‖ = 1) : cbeta ψ u ≤ 1 := by
  have := norm_inner_le_norm (𝕜 := ℂ) u ψ
  rw [hu, hψ, one_mul] at this
  exact this

lemma cbeta_self {ψ : State n} (hψ : ‖ψ‖ = 1) : cbeta ψ ψ = 1 := by
  rw [cbeta, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, hψ, one_pow]

/-- **(13) and (14)**: along the measurements `L ++ [R]` from a unit state `u` with the states
before `R` defined, `a(u) ≤ ‖P_N ⋯ u‖`, under `sin²β(u) + ∑ ε ≤ ½` (Gao's (11)). -/
theorem chain {ψ : State n} (hψ : ‖ψ‖ = 1) {R : Op n} (hR : IsProj R) :
    ∀ (L : List (Op n)) (u : State n), (∀ P ∈ L, IsProj P) → ‖u‖ = 1 → run L u ≠ 0 →
      (1 - cbeta ψ u ^ 2) + epsL ψ (L ++ [R]) ≤ 1 / 2 →
      aSeq ψ u L R ≤ ‖run (L ++ [R]) u‖
  | [], u, _, hu, _, _ => by
    have hcs := hR.norm_sq_split u
    have hcas := hR.norm_sq_split ψ
    rw [hu, one_pow] at hcs
    rw [hψ, one_pow] at hcas
    have h := base13 (norm_nonneg (act R u)) (norm_nonneg (act (1 - R) u))
      (norm_nonneg (act R ψ)) (norm_nonneg (act (1 - R) ψ)) hcs hcas (norm_nonneg _)
      (overlap_le' hR u ψ)
    simp only [aSeq, List.nil_append, epsL_cons, epsL_nil, add_zero, run_cons, run_nil]
    rw [Real.sqrt_sq (norm_nonneg _), div_one]
    unfold cbeta
    linarith
  | P :: L, u, hL, hu, hrun, hsum => by
    have hP : IsProj P := hL P List.mem_cons_self
    obtain ⟨hPu, heq⟩ := run_cons_unit hrun
    have hpos : 0 < ‖act P u‖ := norm_pos_iff.mpr hPu
    have hv : ‖unit (act P u)‖ = 1 := norm_unit hPu
    have hrun' : run L (unit (act P u)) ≠ 0 := by
      intro h0
      rw [heq, h0, smul_zero] at hrun
      exact hrun rfl
    have h1 := lemma1_vec hP ψ hu hPu
    have hsum' : (1 - cbeta ψ (unit (act P u)) ^ 2) + epsL ψ (L ++ [R]) ≤ 1 / 2 := by
      rw [List.cons_append, epsL_cons] at hsum
      unfold cbeta at hsum ⊢
      linarith
    have ih := chain hψ hR L (unit (act P u)) (fun Q hQ => hL Q (List.mem_cons_of_mem P hQ)) hv
      hrun' hsum'
    -- the norm of the run
    have hnorm : ‖run (P :: L ++ [R]) u‖ = ‖act P u‖ * ‖run (L ++ [R]) (unit (act P u))‖ := by
      rw [List.cons_append, run_cons]
      conv_lhs => rw [← smul_unit hPu]
      rw [run_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    -- Lemma 2
    have hcs := hP.norm_sq_split u
    rw [hu, one_pow] at hcs
    have hcae : ‖act R ψ‖ ^ 2 + ‖act (1 - R) ψ‖ ^ 2 = 1 := by
      rw [hR.norm_sq_split ψ, hψ, one_pow]
    have hsa_le : ‖act (1 - P) ψ‖ ≤ cbeta ψ u := by
      have hge : ‖act (1 - P) ψ‖ ^ 2 ≤ epsL ψ (P :: L ++ [R]) := by
        rw [List.cons_append, epsL_cons]
        linarith [epsL_nonneg ψ (L ++ [R])]
      have hsq : ‖act (1 - P) ψ‖ ^ 2 ≤ cbeta ψ u ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
    have hs1 : ‖act (1 - P) u‖ ≤ 1 := by nlinarith [norm_nonneg (act P u), norm_nonneg (act (1 - P) u)]
    have hL' : ‖act (1 - P) u‖ * ‖act (1 - P) ψ‖ ≤ cbeta ψ u :=
      (mul_le_of_le_one_left (norm_nonneg _) hs1).trans hsa_le
    have h2 := lemma2_real (norm_nonneg (act P u)) (norm_nonneg (act (1 - P) u)) hcs
      (norm_nonneg _) (cbeta_le_one hψ hv) (cbeta_le_one hψ hu) (norm_nonneg (act (1 - P) ψ))
      (norm_nonneg (act R ψ)) (sq_nonneg ‖act (1 - R) ψ‖) hcae (epsL_nonneg ψ L)
      (overlap_le hP ψ hPu) hL'
    have hT : epsL ψ (L ++ [R]) = epsL ψ L + ‖act (1 - R) ψ‖ ^ 2 := by
      rw [epsL_append, epsL_cons, epsL_nil, add_zero]
    have hT' : epsL ψ (P :: L ++ [R]) = ‖act (1 - P) ψ‖ ^ 2 + (epsL ψ L + ‖act (1 - R) ψ‖ ^ 2) := by
      rw [List.cons_append, epsL_cons, hT]
    have hU' : epsL ψ (P :: L) = ‖act (1 - P) ψ‖ ^ 2 + epsL ψ L := epsL_cons ψ P L
    have ha : aSeq ψ u (P :: L) R ≤ ‖act P u‖ * aSeq ψ (unit (act P u)) L R := by
      simp only [aSeq, hT', hU', hT]
      unfold cbeta
      exact h2
    rw [hnorm]
    exact ha.trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- The probability bound for pure states, Gao pp. 8–9: if `∑ ε ≤ ½`,
`‖P_N ⋯ P_1 ψ‖ ≥ (1 − ∑ε)/(1 + ∑ε)`. If some `ψ_k` were undefined, the prefix up to it would contradict
this bound. -/
theorem prob_lower {ψ : State n} (hψ : ‖ψ‖ = 1) (L : List (Op n)) (hL : ∀ P ∈ L, IsProj P)
    (hS : epsL ψ L ≤ 1 / 2) : (1 - epsL ψ L) / (1 + epsL ψ L) ≤ ‖run L ψ‖ := by
  induction L using List.reverseRecOn with
  | nil =>
    rw [run_nil, hψ, epsL_nil]
    norm_num
  | append_singleton L₀ R ih =>
    have hL₀ : ∀ P ∈ L₀, IsProj P := fun P hP => hL P (List.mem_append_left _ hP)
    have hR : IsProj R := hL R (List.mem_append_right _ List.mem_cons_self)
    have hS₀ : epsL ψ L₀ ≤ 1 / 2 := by
      rw [epsL_append] at hS
      linarith [epsL_nonneg ψ [R]]
    have hpos : 0 < ‖run L₀ ψ‖ := by
      have := ih hL₀ hS₀
      have h0 := epsL_nonneg ψ L₀
      have : 0 < (1 - epsL ψ L₀) / (1 + epsL ψ L₀) := div_pos (by linarith) (by linarith)
      linarith
    have hrun : run L₀ ψ ≠ 0 := norm_pos_iff.mp hpos
    have hch := chain hψ hR L₀ ψ hL₀ hψ hrun (by rw [cbeta_self hψ]; linarith)
    have hcae : ‖act R ψ‖ ^ 2 + ‖act (1 - R) ψ‖ ^ 2 = 1 := by
      rw [hR.norm_sq_split ψ, hψ, one_pow]
    have hT : epsL ψ (L₀ ++ [R]) = epsL ψ L₀ + ‖act (1 - R) ψ‖ ^ 2 := by
      rw [epsL_append, epsL_cons, epsL_nil, add_zero]
    have hB := appB (norm_nonneg (act R ψ)) (sq_nonneg ‖act (1 - R) ψ‖) hcae
      (epsL_nonneg ψ L₀) (by rw [← hT]; exact hS)
    have ha : aSeq ψ ψ L₀ R = (‖act R ψ‖ * 1 - √(epsL ψ L₀ + ‖act (1 - R) ψ‖ ^ 2) *
        √(1 - 1 ^ 2 + epsL ψ L₀)) / (1 + epsL ψ L₀) := by
      rw [aSeq, cbeta_self hψ, hT]
    rw [hT]
    linarith

/-- **(1-b) for pure states**: `‖P_N ⋯ P_1 ψ‖² ≥ 1 − 4∑ε`. -/
theorem probB_pure {ψ : State n} (hψ : ‖ψ‖ = 1) (L : List (Op n)) (hL : ∀ P ∈ L, IsProj P) :
    1 - 4 * epsL ψ L ≤ ‖run L ψ‖ ^ 2 := by
  by_cases hS : epsL ψ L ≤ 1 / 2
  · have h1 := prob_lower hψ L hL hS
    have h2 := ineq16 (epsL_nonneg ψ L)
    have h3 : 1 - 2 * epsL ψ L ≤ ‖run L ψ‖ := h2.trans h1
    have h4 : (1 - 2 * epsL ψ L) ^ 2 ≤ ‖run L ψ‖ ^ 2 := by
      by_cases h0 : 0 ≤ 1 - 2 * epsL ψ L
      · exact pow_le_pow_left₀ h0 h3 2
      · nlinarith [norm_nonneg (run L ψ)]
    nlinarith [sq_nonneg (epsL ψ L)]
  · push_neg at hS
    nlinarith [sq_nonneg ‖run L ψ‖]

end

end QCertBench.QUNIONBOUND
