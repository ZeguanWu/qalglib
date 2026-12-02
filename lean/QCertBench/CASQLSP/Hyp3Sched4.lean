import QCertBench.CASQLSP.Hyp3Sched3

/-!
# CASQLSP: `Hyp3` for the walk along the schedule (`hyp3_sched`)
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc)
open scoped Matrix.Norms.L2Operator

noncomputable section

section Real

variable {a : ℝ} (ha : 0 ≤ a)
include ha

lemma c1s_anti {T i j : ℕ} (h : i ≤ j) : c1s a T j ≤ c1s a T i := by
  unfold c1s
  have hi := uu_pos ha (tj_nonneg T i)
  have hle : uu a (tj T i) ≤ uu a (tj T j) := uu_mono ha (tj_mono h)
  have := rho_pos ha
  gcongr

lemma c2s_anti {T i j : ℕ} (h : i ≤ j) : c2s a T j ≤ c2s a T i := by
  unfold c2s
  have hi := uu_pos ha (tj_nonneg T i)
  have hle : uu a (tj T i) ≤ uu a (tj T j) := uu_mono ha (tj_mono h)
  have := rho_pos ha
  have : 0 ≤ 24 * rho a * a + 160 * rho a ^ 2 := by positivity
  gcongr

lemma gaps_anti {T i j : ℕ} (h : i ≤ j) : gaps a T j ≤ gaps a T i := by
  unfold gaps
  have hi := uu_pos ha (tj_nonneg T (min (i + 2) T))
  have hle : uu a (tj T (min (i + 2) T)) ≤ uu a (tj T (min (j + 2) T)) :=
    uu_mono ha (tj_mono (min_le_min_right T (by omega)))
  gcongr

lemma gaps_pos {T : ℕ} (j : ℕ) : 0 < gaps a T j := by
  unfold gaps; have := uu_pos ha (tj_nonneg T (min (j + 2) T)); positivity

lemma gaps_le_half {T : ℕ} (j : ℕ) : gaps a T j ≤ 1 / 2 := by
  unfold gaps
  have := one_le_uu ha (tj_nonneg T (min (j + 2) T))
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma hatc_c1s_le {T : ℕ} (n : ℕ) : hatc T 1 (c1s a T) n ≤ c1s a T (n - 1) := by
  unfold hatc
  refine Real.sSup_le ?_ ?_
  · rintro x ⟨j, ⟨hj1, hj2, hj3⟩, rfl⟩
    exact c1s_anti ha (by omega)
  · unfold c1s; have := uu_pos ha (tj_nonneg T (n - 1)); have := rho_pos ha; positivity

lemma hatc_c2s_le {T : ℕ} (n : ℕ) : hatc T 2 (c2s a T) n ≤ c2s a T (n - 1) := by
  unfold hatc
  refine Real.sSup_le ?_ ?_
  · rintro x ⟨j, ⟨hj1, hj2, hj3⟩, rfl⟩
    exact c2s_anti ha (by omega)
  · unfold c2s; have := uu_pos ha (tj_nonneg T (n - 1)); have := rho_pos ha; positivity

lemma checkΔ_gaps_ge {T : ℕ} {n : ℕ} (hn : n ≤ T) : gaps a T (n + 1) ≤ checkΔ T (gaps a T) n := by
  unfold checkΔ
  refine le_csInf ⟨gaps a T n, n, ⟨by omega, by omega, hn⟩, rfl⟩ ?_
  rintro x ⟨j, ⟨hj1, hj2, hj3⟩, rfl⟩
  exact gaps_anti ha (by omega)

/-- `Δ(n + 1) ≥ 1/(8u(t_{n−1})²)`. -/
lemma gaps_succ_ge {T : ℕ} (hT : 0 < T) (hTa : 4 * a ≤ T) {n : ℕ} (hn : n ≤ T) :
    1 / (8 * uu a (tj T (n - 1)) ^ 2) ≤ gaps a T (n + 1) := by
  unfold gaps
  have h0 := uu_pos ha (tj_nonneg T (n - 1))
  have hr : uu a (tj T (min (n + 1 + 2) T)) ≤ 2 * uu a (tj T (n - 1)) :=
    uu_ratio ha hT hTa (le_min (by omega) (by omega)) ((min_le_left _ _).trans (by omega))
  have h1 := uu_pos ha (tj_nonneg T (min (n + 1 + 2) T))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hr hr h1.le (by positivity)]

end Real

variable {s n : ℕ}

/-- **CAS22 Theorem 3's hypotheses for the walk along the schedule.** -/
theorem hyp3_sched {UA : Op (s + n)} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ) {b' : State n}
    (hb : ‖b'‖ = 1) (hAunit : IsUnit (block UA)) {a : ℝ} (ha : 0 ≤ a)
    (hAinv : ‖(block UA)⁻¹‖ ≤ (a + 1) ^ 2) {T : ℕ} (hT : 0 < T) (hTa : 4 * a ≤ T)
    (hTb : 256 * (a + 1) ≤ T) :
    Hyp3 T (walk (Rw s n) (Vw UA b' (phis a T))) sigI (c1s a T) (c2s a T) (gaps a T) where
  T_pos := hT
  unitary := fun j _ => (walkData hUA hb (phis a T)).walk_mem j
  diff₁ := fun j _ => (walk_diff1 hUA hb (phis a T) j).trans (c1s_step ha hT j)
  diff₂ := fun j _ => (walk_diff2 hUA hb (phis a T) j).trans (c2s_step ha hT j)
  gap := by
    intro m hm
    refine ⟨gaps_pos ha m, Real.pi / 2 - gaps a T m / 2, Real.pi / 2 + gaps a T m / 2, fun l hl => ?_⟩
    have hml : m + l ≤ T := by omega
    have hpi : gaps a T m ≤ Real.pi / 2 := by
      have := gaps_le_half ha (T := T) m; have := Real.pi_gt_three; linarith
    refine separates_of_im_le ((walkData hUA hb (phis a T)).walk_mem (m + l)) (gaps_pos ha m) hpi ?_
    refine walk_im_le (Vw_ct _ hUA hb (m + l)) (Vw_sq _ hUA hb (m + l)) (gaps_pos ha m)
      ((gaps_le_half ha m).trans (by norm_num)) ?_
    intro μ p₀ hp₀ hev hμ
    rw [block_Vw] at hev
    have hg := step_gap ha hAunit hAinv (Pb_sq hb) (Pb_ct b') (tj_nonneg T (m + l))
      (tj_le_one hT hml) hμ hp₀ hev
    refine le_trans ?_ hg
    unfold gaps
    have h1 := uu_pos ha (tj_nonneg T (m + l))
    have hle : uu a (tj T (m + l)) ≤ uu a (tj T (min (m + 2) T)) :=
      uu_mono ha (tj_mono (le_min (by omega) hml))
    gcongr
  large := by
    intro m hm
    have h1 := hatc_c1s_le ha (T := T) m
    have h2 := checkΔ_gaps_ge ha hm
    have h3 := gaps_succ_ge ha hT hTa hm
    have hu := one_le_uu ha (tj_nonneg T (m - 1))
    have hu0 := uu_pos ha (tj_nonneg T (m - 1))
    have hρ := rho_le ha
    have hρ0 := rho_pos ha
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    -- `4 c₁(m−1) ≤ T/(8u²)`
    have key : 4 * c1s a T (m - 1) ≤ T * (1 / (8 * uu a (tj T (m - 1)) ^ 2)) := by
      unfold c1s
      set u := uu a (tj T (m - 1))
      have e : 4 * (8 * rho a / u ^ 3) = 32 * rho a / u ^ 3 := by ring
      rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hu3 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu (by norm_num)
      have hT256 : 256 * rho a ≤ T := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hu3 (by positivity : (0 : ℝ) ≤ T),
        mul_le_mul_of_nonneg_right hT256 (by positivity : (0 : ℝ) ≤ u ^ 2)]
    calc 4 * hatc T 1 (c1s a T) m ≤ 4 * c1s a T (m - 1) := by linarith
      _ ≤ T * (1 / (8 * uu a (tj T (m - 1)) ^ 2)) := key
      _ ≤ T * checkΔ T (gaps a T) m := by gcongr; exact h3.trans h2

end

end QCertBench.CASQLSP
