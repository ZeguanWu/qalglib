import QCertBench.TROTTER.Corollary7
import QCertBench.DUHAMEL.Main

/-!
# TROTTER: LL Eqs. (5.17) and (5.4)–(5.5)

LL's route (§5.2), with `e^{−itA} = QCertBench.DUHAMEL.evol A t`:
* (5.11): `Ũ(t) = e^{−itH₁} e^{−itH₂}` solves `i∂ₜŨ = HŨ + B(t)` with
  `B(t) = [e^{−itH₁}, H₂] e^{−itH₂}` and `Ũ(0) = I`;
* (5.12)–(5.13): Duhamel's principle (item `DUHAMEL`, LL Prop. 1.13) gives
  `‖Ũ(t) − U(t)‖ ≤ ∫₀ᵗ ‖B(s)‖ ds ≤ ∫₀ᵗ ‖[e^{−isH₁}, H₂]‖ ds`;
* (5.14)–(5.15): `G(s) = e^{−isH₁} H₂ e^{isH₁} − H₂` has `G(0) = 0` and
  `i∂ₛG = e^{−isH₁} [H₁, H₂] e^{isH₁}`, so `‖[e^{−isH₁}, H₂]‖ = ‖G(s) e^{−isH₁}‖ ≤ ‖G(s)‖ ≤ s ‖[H₁, H₂]‖`
  (mean value inequality);
* (5.16)–(5.17): `∫₀ᵗ s ‖[H₁, H₂]‖ ds = (t²/2) ‖[H₁, H₂]‖ ≤ t² ν²`, by `‖[H₁, H₂]‖ ≤ 2ν²`.
(5.4)–(5.5): `e^{−itH} = (e^{−i(t/L)H})^L`, and the `L` errors add up by LL Prop. 1.12 (item
`HYBRID`), since both factors are unitary.
-/

namespace QCertBench.TROTTER

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

open QCertBench.DUHAMEL (evol hasDerivAt_evol continuous_evol evol_zero commute_evol
  evol_mem_unitaryGroup norm_evol_le_one evol_neg_mul SolvesOn)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem evol_neg_eq (A : Matrix ι ι ℂ) (s : ℝ) : evol (-A) s = evol A (-s) := by
  unfold evol
  congr 1
  rw [smul_neg, neg_smul, smul_neg]

/-- LL (5.14)–(5.15): `‖[e^{−isH₁}, H₂]‖ ≤ s ‖[H₁, H₂]‖` for `s ≥ 0`. -/
theorem norm_comm_evol_le {H₁ H₂ : Matrix ι ι ℂ} (h₁ : H₁.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    ‖evol H₁ s * H₂ - H₂ * evol H₁ s‖ ≤ s * ‖H₁ * H₂ - H₂ * H₁‖ := by
  -- `G(u) = e^{−iuH₁} H₂ e^{iuH₁} − H₂`
  set G : ℝ → Matrix ι ι ℂ := fun u => evol H₁ u * H₂ * evol (-H₁) u - H₂ with hG
  set G' : ℝ → Matrix ι ι ℂ :=
    fun u => -(Complex.I • (evol H₁ u * (H₁ * H₂ - H₂ * H₁) * evol (-H₁) u)) with hG'
  have hderiv : ∀ u, HasDerivAt G (G' u) u := by
    intro u
    have h1 := hasDerivAt_evol H₁ u
    have h2 := hasDerivAt_evol (-H₁) u
    have hc : H₁ * evol H₁ u = evol H₁ u * H₁ := (commute_evol H₁ u).eq
    have := ((h1.mul_const H₂).fun_mul h2).sub_const H₂
    convert this using 1
    simp only [hG', smul_neg, neg_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    rw [hc]
    have hexp : evol H₁ u * (H₁ * H₂ - H₂ * H₁) * evol (-H₁) u =
        evol H₁ u * H₁ * H₂ * evol (-H₁) u - evol H₁ u * H₂ * (H₁ * evol (-H₁) u) := by
      noncomm_ring
    rw [hexp, smul_sub]
    abel
  have hG0 : G 0 = 0 := by simp [hG, evol_zero]
  have hbound : ∀ u, ‖G' u‖ ≤ ‖H₁ * H₂ - H₂ * H₁‖ := by
    intro u
    have hn1 := norm_evol_le_one h₁ u
    have hn2 := norm_evol_le_one h₁.neg u
    rw [hG', norm_neg, norm_smul, Complex.norm_I, one_mul]
    calc ‖evol H₁ u * (H₁ * H₂ - H₂ * H₁) * evol (-H₁) u‖
        ≤ ‖evol H₁ u‖ * ‖H₁ * H₂ - H₂ * H₁‖ * ‖evol (-H₁) u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖H₁ * H₂ - H₂ * H₁‖ * 1 := by gcongr
      _ = ‖H₁ * H₂ - H₂ * H₁‖ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (f := G)
    (fun u _ => (hderiv u).hasDerivWithinAt) (fun u _ => hbound u) s (right_mem_Icc.2 hs)
  rw [hG0, sub_zero, sub_zero, mul_comm] at hmvt
  -- `[e^{−isH₁}, H₂] = G(s) e^{−isH₁}`
  have hcomm : evol H₁ s * H₂ - H₂ * evol H₁ s = G s * evol H₁ s := by
    simp only [hG, Matrix.sub_mul, Matrix.mul_assoc, evol_neg_eq, evol_neg_mul, Matrix.mul_one]
  rw [hcomm]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_evol_le_one h₁ s) (norm_nonneg _)).trans
      (by rw [mul_one]; exact hmvt))

/-- **LL Eq. (5.17).** -/
theorem eq517 : Eq517 := by
  intro ι _ _ H₁ H₂ Δt h₁ h₂ hΔt
  set C := H₁ * H₂ - H₂ * H₁ with hC
  -- (5.11): the Trotter propagator solves the perturbed equation with `B(t)`
  set V : ℝ → Matrix ι ι ℂ := fun t => evol H₁ t * evol H₂ t with hV
  set B : ℝ → Matrix ι ι ℂ := fun t => (evol H₁ t * H₂ - H₂ * evol H₁ t) * evol H₂ t with hB
  have hUsol : SolvesOn Δt (H₁ + H₂) 0 (evol (H₁ + H₂)) := by
    intro t _
    convert (hasDerivAt_evol (H₁ + H₂) t).hasDerivWithinAt using 1
    rw [Pi.zero_apply, add_zero, neg_mul, smul_mul_assoc]
  have hVsol : SolvesOn Δt (H₁ + H₂) B V := by
    intro t _
    convert ((hasDerivAt_evol H₁ t).fun_mul (hasDerivAt_evol H₂ t)).hasDerivWithinAt using 1
    have hkey : (H₁ + H₂) * (evol H₁ t * evol H₂ t) +
        (evol H₁ t * H₂ - H₂ * evol H₁ t) * evol H₂ t =
        H₁ * evol H₁ t * evol H₂ t + evol H₁ t * (H₂ * evol H₂ t) := by
      noncomm_ring
    simp only [hV, hB]
    rw [hkey]
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add, neg_add, Matrix.mul_assoc]
  have hBc : Continuous B := by
    simp only [hB]
    have := continuous_evol H₁
    have := continuous_evol H₂
    fun_prop
  have hduh := (QCertBench.DUHAMEL.prop113 ι (H₁ + H₂) (evol (H₁ + H₂)) V B Δt (h₁.add h₂) hUsol
    hVsol (evol_zero _) (by simp [hV, evol_zero]) (hBc.intervalIntegrable 0 Δt) Δt
    (right_mem_Icc.2 hΔt)).2
  -- (5.13)–(5.16)
  have hBs : ∀ s ∈ Icc 0 Δt, ‖B s‖ ≤ s * ‖C‖ := by
    intro s hs
    calc ‖B s‖ ≤ ‖evol H₁ s * H₂ - H₂ * evol H₁ s‖ * ‖evol H₂ s‖ := norm_mul_le _ _
      _ ≤ (s * ‖C‖) * 1 :=
          mul_le_mul (norm_comm_evol_le h₁ hs.1) (norm_evol_le_one h₂ s) (norm_nonneg _)
            (by have := hs.1; positivity)
      _ = s * ‖C‖ := mul_one _
  have hint : ∫ s in (0 : ℝ)..Δt, ‖B s‖ ≤ Δt ^ 2 / 2 * ‖C‖ := by
    calc ∫ s in (0 : ℝ)..Δt, ‖B s‖ ≤ ∫ s in (0 : ℝ)..Δt, s * ‖C‖ :=
          intervalIntegral.integral_mono_on hΔt (hBc.norm.intervalIntegrable 0 Δt)
            ((continuous_id.mul continuous_const).intervalIntegrable 0 Δt) hBs
      _ = Δt ^ 2 / 2 * ‖C‖ := by
          rw [intervalIntegral.integral_mul_const, integral_id]
          ring
  have hCle : ‖C‖ ≤ 2 * (max ‖H₁‖ ‖H₂‖) ^ 2 := by
    have ha := le_max_left ‖H₁‖ ‖H₂‖
    have hb := le_max_right ‖H₁‖ ‖H₂‖
    calc ‖C‖ ≤ ‖H₁ * H₂‖ + ‖H₂ * H₁‖ := norm_sub_le _ _
      _ ≤ ‖H₁‖ * ‖H₂‖ + ‖H₂‖ * ‖H₁‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ max ‖H₁‖ ‖H₂‖ * max ‖H₁‖ ‖H₂‖ + max ‖H₁‖ ‖H₂‖ * max ‖H₁‖ ‖H₂‖ := by
          gcongr
      _ = 2 * (max ‖H₁‖ ‖H₂‖) ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · calc ‖NormedSpace.exp (Δt • -(Complex.I • (H₁ + H₂))) -
          NormedSpace.exp (Δt • -(Complex.I • H₁)) * NormedSpace.exp (Δt • -(Complex.I • H₂))‖
        = ‖V Δt - evol (H₁ + H₂) Δt‖ := norm_sub_rev _ _
      _ ≤ ∫ s in (0 : ℝ)..Δt, ‖B s‖ := hduh
      _ ≤ Δt ^ 2 / 2 * ‖C‖ := hint
  · calc Δt ^ 2 / 2 * ‖C‖ ≤ Δt ^ 2 / 2 * (2 * (max ‖H₁‖ ‖H₂‖) ^ 2) := by gcongr
      _ = (Δt * max ‖H₁‖ ‖H₂‖) ^ 2 := by ring

/-- **LL Eqs. (5.4)–(5.5)**, with the constants of (5.17). -/
theorem eqs54_55 : Eqs54_55 := by
  intro ι _ _ H₁ H₂ t L h₁ h₂ ht hL
  set C := H₁ * H₂ - H₂ * H₁ with hC
  set ν := max ‖H₁‖ ‖H₂‖ with hν
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have htL : 0 ≤ t / L := div_nonneg ht hLpos.le
  obtain ⟨h517a, h517b⟩ := eq517 ι H₁ H₂ (t / L) h₁ h₂ htL
  -- `e^{−itH} = (e^{−i(t/L)H})^L`, and both one-step factors are unitary
  have hpow : NormedSpace.exp (t • -(Complex.I • (H₁ + H₂))) =
      NormedSpace.exp ((t / L) • -(Complex.I • (H₁ + H₂))) ^ L :=
    exp_smul_eq_pow _ t (r := L) (by omega)
  have hU : NormedSpace.exp ((t / L) • -(Complex.I • (H₁ + H₂))) ∈ unitaryGroup ι ℂ :=
    evol_mem_unitaryGroup (h₁.add h₂) (t / L)
  have hV : NormedSpace.exp ((t / L) • -(Complex.I • H₁)) *
      NormedSpace.exp ((t / L) • -(Complex.I • H₂)) ∈ unitaryGroup ι ℂ :=
    mul_mem (evol_mem_unitaryGroup h₁ (t / L)) (evol_mem_unitaryGroup h₂ (t / L))
  have hmain : ‖NormedSpace.exp (t • -(Complex.I • (H₁ + H₂))) -
      (NormedSpace.exp ((t / L) • -(Complex.I • H₁)) *
        NormedSpace.exp ((t / L) • -(Complex.I • H₂))) ^ L‖ ≤ t ^ 2 / (2 * L) * ‖C‖ := by
    rw [hpow]
    refine (norm_pow_sub_pow_le hU hV L).trans ?_
    calc (L : ℝ) * ‖NormedSpace.exp ((t / L) • -(Complex.I • (H₁ + H₂))) -
          NormedSpace.exp ((t / L) • -(Complex.I • H₁)) *
            NormedSpace.exp ((t / L) • -(Complex.I • H₂))‖
        ≤ L * ((t / L) ^ 2 / 2 * ‖C‖) := by gcongr
      _ = t ^ 2 / (2 * L) * ‖C‖ := by field_simp
  have hsecond : t ^ 2 / (2 * L) * ‖C‖ ≤ (t * ν) ^ 2 / L := by
    have hCle : ‖C‖ ≤ 2 * ν ^ 2 := by
      -- (5.17) at the time step `1`
      have h1 : (1 : ℝ) ^ 2 / 2 * ‖C‖ ≤ (1 * ν) ^ 2 := (eq517 ι H₁ H₂ 1 h₁ h₂ zero_le_one).2
      norm_num at h1
      linarith
    calc t ^ 2 / (2 * L) * ‖C‖ ≤ t ^ 2 / (2 * L) * (2 * ν ^ 2) := by gcongr
      _ = (t * ν) ^ 2 / L := by field_simp
  refine ⟨hmain, hsecond, fun ε hε hLε => ?_⟩
  refine hmain.trans (hsecond.trans ?_)
  rcases (sq_nonneg (t * ν)).eq_or_lt with h0 | h0
  · rw [← h0, zero_div]; exact hε.le
  · rw [div_le_iff₀ hLpos]
    calc (t * ν) ^ 2 = (t * ν) ^ 2 / ε * ε := by field_simp
      _ ≤ L * ε := by gcongr
      _ = ε * L := mul_comm _ _

end QCertBench.TROTTER
