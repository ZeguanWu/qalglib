import QCertBench.DMELOWER.Distinguish
import QCertBench.DMELOWER.Compose
import QCertBench.DMELOWER.Upper

/-!
# DMELOWER: (27) and Theorem 5

KLLR17 (arXiv:1608.00281v1), proof of Theorem 5 (p. 7), (33)–(35): with `m = ⌈1/(6δ)⌉`,
`mδ ≤ 1/6 + δ ≤ 1/3` and `mt ≥ t/(6δ) ≥ π`, so (32) and (31) give
`nm ≥ f(mt, mδ) ≥ C(mt)²`, hence `n ≥ Cmt² ≥ Ct²/(6δ)`. Here `C = 1/(9π²)` (`Distinguish.lean`),
so `c = 1/(54π²)`. The upper half is `achieves_of_theorem1` (from DME's `Theorem1`).
-/

namespace QCertBench.DMELOWER

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY QCertBench.HELSTROM

noncomputable section

/-- **The claim `Eq27`.** -/
theorem eq27 : Eq27 := by
  refine ⟨fun x => ?_, fun x h0 h1 => isDensity_rhoX h0 h1⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhoX, pauliZ, diagonal_apply] <;> ring

theorem achieves_mono {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {t δ δ' : ℝ}
    (h : Achieves A n t δ) (hδ : δ ≤ δ') : Achieves A n t δ' := by
  obtain ⟨Φ, hΦ, himp⟩ := h
  exact ⟨Φ, hΦ, fun ρ σ hρ hσ => (himp ρ σ hρ hσ).trans hδ⟩

theorem tEps_eq {T : ℝ} (hT : 0 < T) : tEps (Real.pi / (2 * T)) = T := by
  have := Real.pi_pos
  unfold tEps
  field_simp

/-- **The lower half of Theorem 5**: every number of copies that suffices for `(t, δ)` on a qubit is
at least `t²/(54π²δ)`. -/
theorem lower_bound {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδ6 : δ ≤ 1 / 6)
    (hdt : δ / t ≤ 1 / (6 * Real.pi)) {n : ℕ} (h : Achieves (Fin 2) n t δ) :
    1 / (54 * Real.pi ^ 2) * t ^ 2 / δ ≤ n := by
  have hp := Real.pi_pos
  set m := ⌈1 / (6 * δ)⌉₊ with hm_def
  have hm1 : 1 / (6 * δ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : (m : ℝ) < 1 / (6 * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  have h6δm : 1 ≤ 6 * δ * m := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ 6 * δ)
    rwa [mul_one_div_cancel (by positivity)] at this
  have hmδ : (m : ℝ) * δ ≤ 1 / 3 := by
    have := mul_lt_mul_of_pos_right hm2 hδ
    rw [add_mul, one_div_mul_eq_div] at this
    have e : δ / (6 * δ) = 1 / 6 := by field_simp
    rw [e, one_mul] at this
    linarith
  have h6π : 6 * Real.pi * δ ≤ t := by
    rw [div_le_div_iff₀ ht (by positivity)] at hdt
    linarith
  set T := (m : ℝ) * t with hT_def
  have hT0 : 0 < T := mul_pos hm0 ht
  have hTπ : Real.pi ≤ T := by
    have h1 : 6 * δ * T = (6 * δ * m) * t := by rw [hT_def]; ring
    have h2 : t ≤ 6 * δ * T := by rw [h1]; nlinarith
    have h3 : 6 * δ * Real.pi ≤ 6 * δ * T := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  set ε := Real.pi / (2 * T) with hε_def
  have hε0 : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε_def, div_le_iff₀ (by positivity)]
    linarith
  have h32 := eq32 (Fin 2) n m t δ h
  have h31 : Achieves (Fin 2) (n * m) (tEps ε) (1 / 3) := by
    rw [hε_def, tEps_eq hT0]
    exact achieves_mono h32 hmδ
  have hsq := sq_le_of_achieves hε0 hε2 h31
  have he : ε * (2 * T) = Real.pi := by rw [hε_def]; field_simp
  have key : (T ^ 2 : ℝ) ≤ 9 * ((n * m : ℕ) : ℝ) * Real.pi ^ 2 := by
    have h4 : ((n * m : ℕ) : ℝ) * Real.pi ^ 2 = ((n * m : ℕ) : ℝ) * ε ^ 2 * (4 * T ^ 2) := by
      rw [← he]
      ring
    have h5 := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 4 * T ^ 2)
    nlinarith
  push_cast at key
  have key2 : (m : ℝ) * t ^ 2 ≤ 9 * n * Real.pi ^ 2 := by
    have h7 : (m : ℝ) * ((m : ℝ) * t ^ 2) ≤ (m : ℝ) * (9 * n * Real.pi ^ 2) := by
      have : T ^ 2 = (m : ℝ) * ((m : ℝ) * t ^ 2) := by rw [hT_def]; ring
      nlinarith
    exact le_of_mul_le_mul_left h7 hm0
  have key3 : t ^ 2 ≤ 54 * Real.pi ^ 2 * δ * n := by
    have h8 : t ^ 2 ≤ 6 * δ * m * t ^ 2 := by nlinarith [sq_nonneg t]
    have h9 := mul_le_mul_of_nonneg_left key2 (by positivity : (0 : ℝ) ≤ 6 * δ)
    nlinarith
  rw [div_le_iff₀ hδ, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 5** (the claim `Theorem5`), given DME's `Theorem1`: `c = 1/(54π²)`, and `C` is
Theorem 1's constant. -/
theorem theorem5_of (h1 : DME.Theorem1) : Theorem5 := by
  obtain ⟨C, hC⟩ := achieves_of_theorem1 h1
  refine ⟨1 / (54 * Real.pi ^ 2), C, by positivity, fun t δ ht hδ hδ6 hdt => ?_⟩
  have hne : ∀ (A : Type) [Fintype A] [DecidableEq A], {n | Achieves A n t δ}.Nonempty :=
    fun A _ _ => ⟨⌈C * t ^ 2 / δ⌉₊, hC A t δ hδ _ (Nat.le_ceil _)⟩
  refine ⟨lower_bound ht hδ hδ6 hdt (Nat.sInf_mem (hne (Fin 2))), fun A _ _ =>
    ⟨Nat.sInf_mem (hne A), Nat.sInf_le (hC A t δ hδ _ (Nat.le_ceil _))⟩⟩

/-- **DML-3**: Theorem 5's upper half read literally, `f(t, δ) ≤ Ct²/δ`, is false in its range: at
`t = 6πδ`, `f(t, δ) ≥ 1` by the lower half, while `Ct²/δ = 36π²Cδ` is below `1` for small `δ`. -/
theorem not_upper_printed (h1 : DME.Theorem1) :
    ¬ ∃ C : ℝ, ∀ t δ : ℝ, 0 < t → 0 < δ → δ ≤ 1 / 6 → δ / t ≤ 1 / (6 * Real.pi) →
      (copies (Fin 2) t δ : ℝ) ≤ C * t ^ 2 / δ := by
  rintro ⟨C, hC⟩
  obtain ⟨c, C', hc, h5⟩ := theorem5_of h1
  have hp := Real.pi_pos
  set δ : ℝ := min (1 / 6) (1 / (72 * Real.pi ^ 2 * (|C| + 1))) with hδ_def
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ6 : δ ≤ 1 / 6 := min_le_left _ _
  have hδC : δ ≤ 1 / (72 * Real.pi ^ 2 * (|C| + 1)) := min_le_right _ _
  set t := 6 * Real.pi * δ with ht_def
  have ht : 0 < t := by positivity
  have hdt : δ / t ≤ 1 / (6 * Real.pi) := by
    rw [div_le_div_iff₀ ht (by positivity), ht_def]
    linarith
  have hlow := (h5 t δ ht hδ0 hδ6 hdt).1
  have hpos : (0 : ℝ) < copies (Fin 2) t δ := lt_of_lt_of_le (by positivity) hlow
  have hpos' : 0 < copies (Fin 2) t δ := by exact_mod_cast hpos
  have hone : (1 : ℝ) ≤ copies (Fin 2) t δ := by exact_mod_cast hpos'
  have hup := hC t δ ht hδ0 hδ6 hdt
  have e : C * t ^ 2 / δ = 36 * Real.pi ^ 2 * C * δ := by
    rw [ht_def]
    field_simp
    ring
  have h3 : 36 * Real.pi ^ 2 * C * δ ≤ 36 * Real.pi ^ 2 * |C| * δ := by
    have := le_abs_self C
    have h36 : 0 ≤ 36 * Real.pi ^ 2 * δ := by positivity
    nlinarith
  have h4 : 36 * Real.pi ^ 2 * |C| * δ ≤ 1 / 2 := by
    have h6 := mul_le_mul_of_nonneg_left hδC (by positivity : (0 : ℝ) ≤ 36 * Real.pi ^ 2 * |C|)
    have e2 : 36 * Real.pi ^ 2 * |C| * (1 / (72 * Real.pi ^ 2 * (|C| + 1))) =
        |C| / (2 * (|C| + 1)) := by
      field_simp
      ring
    rw [e2] at h6
    have h7 : |C| / (2 * (|C| + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  linarith

end

end QCertBench.DMELOWER
