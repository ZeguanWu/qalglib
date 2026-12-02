import QCertBench.TAYLORGATES.Program
import QCertBench.TAYLORSIM.Final
import QCertBench.CPTP.Basic
import QCertBench.DIAMOND.TraceNorm

/-!
# TAYLORGATES: the error of the segments (proofs of `SegError` and `Order`)

* `seg_error_pow`: TAYLORSIM's `seg_error` for `2^d` labels, with the label register of `d` qubits
  (`Nat.clog 2 (2^d) = d`).
* `pure_bound`: for `t ∈ [0, t_max]` the segment `S_t`, compensated with `c = s_K(x)/2`, is within `28δ` of
  `e^{−iHt/r}` on every unit vector (`s/c = 2` exactly, and the tail at `x ≤ ln 2` is at most the tail at
  `ln 2`).
* `density_bound`: a bound on unit vectors extends to density operators (a density operator is a sum of
  `|v_k⟩⟨v_k|` with `∑_k ‖v_k‖² = 1`; the segment channel is linear; the trace norm is subadditive).
* `iterate_bound`: `k` segments are within `k e` (contractivity and the triangle inequality).
* `segError : SegError`, `orderClaim : Order`.
-/

namespace QCertBench.TAYLORGATES

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.DENSITY QCertBench.TRACEDIST
  QCertBench.TAYLORSIM

noncomputable section

/-! ## The parameters of `S_t` -/

lemma xSeg_eq (d : ℕ) (α t : ℝ) (r : ℕ) : (∑ _i : Fin (2 ^ d), α) * (t / r) = xSeg d α t r := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, xSeg]
  push_cast
  ring

lemma xSeg_mem {d r : ℕ} {α tmax t : ℝ} (hr : 1 ≤ r) (hα : 0 < α)
    (hcap : 2 ^ d * α * tmax ≤ r * Real.log 2) (ht : t ∈ Set.Icc 0 tmax) :
    0 ≤ xSeg d α t r ∧ xSeg d α t r ≤ Real.log 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h2 : (0 : ℝ) < 2 ^ d := by positivity
  refine ⟨div_nonneg (mul_nonneg (by positivity) ht.1) hr'.le, ?_⟩
  rw [xSeg, div_le_iff₀ hr']
  calc 2 ^ d * α * t ≤ 2 ^ d * α * tmax := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ ≤ r * Real.log 2 := hcap
    _ = Real.log 2 * r := mul_comm _ _

lemma sTrunc_le_two {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ Real.log 2) (K : ℕ) : sTrunc x K ≤ 2 := by
  calc sTrunc x K ≤ Real.exp x := sTrunc_le_exp hx K
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hx2
    _ = 2 := Real.exp_log two_pos

/-! ## One segment on a unit vector -/

/-- TAYLORSIM's `seg_error` for `2^d` labels and a label register of `d` qubits. -/
lemma seg_error_pow {n K d' d : ℕ} (hd : Nat.clog 2 (2 ^ d) = d') {α : ℝ} (hα : 0 < α)
    {τ c δ : ℝ} (hτ : 0 ≤ τ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (htail : DYSONTRUNC.expTail (K + 1) ((∑ _i : Fin (2 ^ d), α) * τ) ≤ δ)
    (hσ : |sTrunc ((∑ _i : Fin (2 ^ d), α) * τ) K / c - 2| ≤ δ)
    {B : Op (anc K d')} (hBr : DYSONSIM.Realizable B)
    (hB : act B (ket 0) = vB (fun _ : Fin (2 ^ d) => α) ((∑ _i : Fin (2 ^ d), α) * τ) c K d')
    {Hs : Fin (2 ^ d) → Op n} {O : Op (d' + n)} (hH : ∀ i, Hs i ∈ unitaryGroup (Qubits n) ℂ)
    (hherm : (ham (fun _ => α) Hs).IsHermitian) (hO : IsSelectH Hs O) (ξ : State n) (hξ : ‖ξ‖ = 1) :
    traceDist (segChannel (Program.eval (boxes O) (segProg (n := n) hBr)) (ketbra ξ))
      (ketbra (act (evol (ham (fun _ => α) Hs) τ) ξ)) ≤ 28 * δ := by
  subst hd
  exact seg_error (fun _ => hα) (by positivity) hτ hc0 hc1 htail hσ hBr hB hH hherm hO ξ hξ

/-- `S_t` on a unit vector. -/
theorem pure_bound {d n K r : ℕ} {α tmax δ : ℝ} (hr : 1 ≤ r) (hα : 0 < α)
    (hcap : 2 ^ d * α * tmax ≤ r * Real.log 2) (hδ : DYSONTRUNC.expTail (K + 1) (Real.log 2) ≤ δ)
    {Hs : Fin (2 ^ d) → Op n} {O : Op (d + n)} (hH : ∀ ℓ, Hs ℓ ∈ unitaryGroup (Qubits n) ℂ)
    (hherm : (ham (fun _ => α) Hs).IsHermitian) (hO : IsSelectH Hs O) {t : ℝ}
    (ht : t ∈ Set.Icc 0 tmax) (ξ : State n) (hξ : ‖ξ‖ = 1) :
    traceDist (segChannel (segOpT d n K r α t O) (ketbra ξ))
      (ketbra (act (evol (ham (fun _ => α) Hs) (t / r)) ξ)) ≤ 28 * δ := by
  obtain ⟨hx0, hx2⟩ := xSeg_mem hr hα hcap ht
  set x := xSeg d α t r with hxdef
  have hs1 := one_le_sTrunc hx0 K
  have hs2 := sTrunc_le_two hx0 hx2 K
  have hc0 : 0 < comp x K := by rw [comp]; linarith
  have hc1 : comp x K ≤ 1 := by rw [comp]; linarith
  have hδ0 : 0 ≤ δ := (DYSONTRUNC.expTail_nonneg (K + 1) (Real.log_pos one_lt_two).le).trans hδ
  have hxe := xSeg_eq d α t r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hBr : DYSONSIM.Realizable (MBU.gateOp (prepCirc x (comp x K) K d)) := ⟨_, rfl⟩
  have hs0 : sTrunc x K ≠ 0 := by linarith
  have hsc : sTrunc x K / comp x K = 2 := by
    rw [comp]
    field_simp
  have key := seg_error_pow (Nat.clog_pow 2 d one_lt_two) hα (τ := t / r) (δ := δ)
    (div_nonneg ht.1 hr'.le) hc0 hc1
    (by rw [hxe, ← hxdef]; exact (expTail_mono (K + 1) hx0 hx2).trans hδ)
    (by rw [hxe, ← hxdef, hsc, sub_self, abs_zero]; exact hδ0)
    hBr (by rw [hxe, ← hxdef]; exact act_prep hα hx0 (abs_le.2 ⟨by linarith, hc1⟩)) hH hherm hO ξ hξ
  rw [eval_segProg_eq] at key
  rw [segOpT, ← hxdef]
  exact key

/-! ## Density operators -/

section Channel

variable {m n : ℕ}

lemma segChannel_smul (A : Op (m + n)) (c : ℂ) (ρ : Op n) :
    segChannel A (c • ρ) = c • segChannel A ρ := by
  simp only [segChannel_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma segChannel_sum {ι : Type*} (A : Op (m + n)) (s : Finset ι) (ρ : ι → Op n) :
    segChannel A (∑ k ∈ s, ρ k) = ∑ k ∈ s, segChannel A (ρ k) := by
  simp only [segChannel_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma ketbra_smul' (c : ℂ) (ψ : State n) : ketbra (c • ψ) = (c * star c) • ketbra ψ := by
  ext x y
  simp only [ketbra, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  ring

lemma ketbra_zero' : ketbra (0 : State n) = 0 := by
  ext x y
  simp [ketbra]

/-- A unit-vector bound scales with `‖v‖²`. -/
lemma scaled_bound {A : Op (m + n)} {U : Op n} {e : ℝ}
    (h : ∀ ξ : State n, ‖ξ‖ = 1 → traceDist (segChannel A (ketbra ξ)) (ketbra (act U ξ)) ≤ e)
    (v : State n) :
    traceNorm (segChannel A (ketbra v) - ketbra (act U v)) ≤ 2 * e * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    rw [ketbra_zero', map_zero, ketbra_zero', sub_zero, show (0 : Op n) = (0 : ℂ) • (0 : Op n) by simp,
      segChannel_smul, zero_smul, DIAMOND.traceNorm_zero, norm_zero]
    simp
  · have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨ξ, hξ, hvξ⟩ : ∃ ξ : State n, ‖ξ‖ = 1 ∧ v = (‖v‖ : ℂ) • ξ := by
      refine ⟨((‖v‖ : ℂ))⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
          inv_mul_cancel₀ hn.ne']
      · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
    have hc : ((‖v‖ : ℂ) * star (‖v‖ : ℂ)) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    have e1 : segChannel A (ketbra v) - ketbra (act U v) =
        ((‖v‖ ^ 2 : ℝ) : ℂ) • (segChannel A (ketbra ξ) - ketbra (act U ξ)) := by
      conv_lhs => rw [hvξ, map_smul, ketbra_smul', ketbra_smul', hc, segChannel_smul]
      rw [smul_sub]
    have h2 := h ξ hξ
    rw [traceDist] at h2
    rw [e1, DIAMOND.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖v‖]

/-- **A bound on unit vectors holds on density operators.** -/
theorem density_bound {A : Op (m + n)} {U : Op n} {e : ℝ}
    (h : ∀ ξ : State n, ‖ξ‖ = 1 → traceDist (segChannel A (ketbra ξ)) (ketbra (act U ξ)) ≤ e)
    {σ : Op n} (hσ : IsDensity σ) : traceDist (segChannel A σ) (U * σ * Uᴴ) ≤ e := by
  obtain ⟨u, hu⟩ := CPTP.exists_sum_vecMulVec hσ.1
  set v : _ → State n := fun k => WithLp.toLp 2 (u k) with hvdef
  have hσv : σ = ∑ k, ketbra (v k) := by
    refine hu.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [ketbra_eq_vecMulVec]
  have hsum : ∑ k, ‖v k‖ ^ 2 = 1 := by
    have h1 : (∑ k, ketbra (v k)).trace = 1 := by
      rw [← hσv]
      exact hσ.2
    rw [Matrix.trace_sum] at h1
    simp only [trace_ketbra] at h1
    exact_mod_cast h1
  have hdiff : segChannel A σ - U * σ * Uᴴ =
      ∑ k, (segChannel A (ketbra (v k)) - ketbra (act U (v k))) := by
    rw [Finset.sum_sub_distrib, ← segChannel_sum, ← hσv]
    simp only [ketbra_act]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hσv]
  rw [traceDist, hdiff]
  have hle := DIAMOND.traceNorm_sum_le Finset.univ
    (fun k => segChannel A (ketbra (v k)) - ketbra (act U (v k)))
  have hk : ∑ k, traceNorm (segChannel A (ketbra (v k)) - ketbra (act U (v k))) ≤
      ∑ k, 2 * e * ‖v k‖ ^ 2 := Finset.sum_le_sum fun k _ => scaled_bound h (v k)
  rw [← Finset.mul_sum, hsum, mul_one] at hk
  linarith

/-- **`k` segments**: within `k e` of `U^k σ U^{k†}`. -/
theorem iterate_bound {A : Op (m + n)} (hA : A ∈ unitaryGroup (Qubits (m + n)) ℂ) {U : Op n}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) {e : ℝ}
    (h1 : ∀ σ : Op n, IsDensity σ → traceDist (segChannel A σ) (U * σ * Uᴴ) ≤ e) :
    ∀ (k : ℕ) (σ : Op n), IsDensity σ →
      IsDensity ((segChannel A)^[k] σ) ∧
        traceDist ((segChannel A)^[k] σ) (U ^ k * σ * (U ^ k)ᴴ) ≤ k * e
  | 0, σ, hσ => by
    refine ⟨hσ, ?_⟩
    simp [traceDist, DIAMOND.traceNorm_zero]
  | k + 1, σ, hσ => by
    obtain ⟨hd, hb⟩ := iterate_bound hA hU h1 k σ hσ
    have hUk : U ^ k ∈ unitaryGroup (Qubits n) ℂ := pow_mem hU k
    have hρ : IsDensity (U ^ k * σ * (U ^ k)ᴴ) := hσ.unitary_conj hUk
    refine ⟨by rw [Function.iterate_succ_apply']; exact isDensity_segChannel hA hd, ?_⟩
    rw [Function.iterate_succ_apply']
    have e1 : U ^ (k + 1) * σ * (U ^ (k + 1))ᴴ = U * (U ^ k * σ * (U ^ k)ᴴ) * Uᴴ := by
      rw [pow_succ', conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1]
    have hc : traceDist (segChannel A ((segChannel A)^[k] σ)) (segChannel A (U ^ k * σ * (U ^ k)ᴴ)) ≤
        traceDist ((segChannel A)^[k] σ) (U ^ k * σ * (U ^ k)ᴴ) := by
      simp only [traceDist]
      rw [segChannel_sub]
      exact div_le_div_of_nonneg_right (traceNorm_segChannel_le hA _) (by norm_num)
    have := traceDist_triangle (segChannel A ((segChannel A)^[k] σ))
      (segChannel A (U ^ k * σ * (U ^ k)ᴴ)) (U * (U ^ k * σ * (U ^ k)ᴴ) * Uᴴ)
    have h2 := h1 _ hρ
    push_cast
    linarith

end Channel

/-! ## The claims -/

lemma segOpT_mem_unitaryGroup {d n K r : ℕ} {α t : ℝ} {O : Op (d + n)}
    (hO : O ∈ unitaryGroup (Qubits (d + n)) ℂ) :
    segOpT d n K r α t O ∈ unitaryGroup (Qubits (anc K d + n)) ℂ := by
  have hBr : DYSONSIM.Realizable
      (MBU.gateOp (prepCirc (xSeg d α t r) (comp (xSeg d α t r) K) K d)) := ⟨_, rfl⟩
  rw [segOpT, ← eval_segProg_eq O hBr]
  exact eval_mem_unitaryGroup hO _

/-- **(3) `SegError`.** -/
theorem segError : SegError := by
  intro d n K r α tmax δ hr hα _ hcap hδ Hs O hH hherm hO t ht σ hσ
  have hAu := segOpT_mem_unitaryGroup (K := K) (r := r) (α := α) (t := t) hO.1
  have hUu := evol_mem_unitaryGroup hherm (t / r)
  have h1 : ∀ σ' : Op n, IsDensity σ' →
      traceDist (segChannel (segOpT d n K r α t O) σ')
        (evol (ham (fun _ => α) Hs) (t / r) * σ' * (evol (ham (fun _ => α) Hs) (t / r))ᴴ) ≤ 28 * δ :=
    fun σ' hσ' => density_bound (pure_bound hr hα hcap hδ hH hherm hO ht) hσ'
  obtain ⟨hd, hb⟩ := iterate_bound hAu hUu h1 r σ hσ
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  rw [evol_pow, mul_div_cancel₀ t hr'] at hb
  refine ⟨isDensity_segChannel hAu hσ, h1 σ hσ, hd, ?_⟩
  linarith

/-- **`Order`.** -/
theorem orderClaim : Order :=
  ⟨fun T _ hε => order_facts T hε (Real.log_pos one_lt_two).le le_rfl, orderBound⟩

end

end QCertBench.TAYLORGATES
