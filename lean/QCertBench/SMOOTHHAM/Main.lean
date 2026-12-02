import QCertBench.SMOOTHHAM.Spectral

/-!
# SMOOTHHAM: AGGW17 Theorem 40 (the main theorem)

With `C = 64`: `fourier_exists` gives `M ≤ 20 (r/δ) log(1/ε)` and coefficients `c` on `[−M, M]` with `‖c‖₁ ≤ B` and
`|∑_m c_m e^{imγx} − f(x)| ≤ Bε/2` on `[x₀ − r, x₀ + r]`; `J = ⌈log₂(M + 1)⌉`, so `[−M, M] ⊆ [−2^J, 2^J)` and
`2^J ≤ 2(M + 1)`; `lemma39` gives the circuit, with `‖f̃(H) − B · block(Ũ)‖ ≤ B ε/2`; the spectral step gives
`‖f̃(H) − f(H)‖ ≤ Bε/2` (AGGW17 p. 53's error chain).
-/

namespace QCertBench.SMOOTHHAM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

noncomputable section

lemma two_pow_clog_le (M : ℕ) : 2 ^ Nat.clog 2 (M + 1) ≤ 2 * (M + 1) := by
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h
    simp [Nat.clog_one_right]
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := M + 1) (by omega)
    have h2 := Nat.clog_pos (b := 2) (by norm_num) (n := M + 1) (by omega)
    have h3 : 2 ^ Nat.clog 2 (M + 1) = 2 * 2 ^ (Nat.clog 2 (M + 1)).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega

/-- **AGGW17 Theorem 40**, first paragraph, in the form of CGJ Theorem 53. -/
theorem theorem40 : Theorem40 := by
  refine ⟨64, by norm_num, ?_⟩
  intro a s f coef x₀ r δ B ε hr hδ hδr hB hε hε2 hser hsum htsum
  obtain ⟨M, c, hM, hc0, hcB, happ⟩ := fourier_exists hr hδ hδr hB hε hε2 hser hsum htsum
  set J := Nat.clog 2 (M + 1) with hJdef
  have hMJ : M + 1 ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) _
  have hJM : 2 ^ J ≤ 2 * (M + 1) := two_pow_clog_le M
  -- sums over the labels are sums over `[−M, M]`
  have hMJz : (M : ℤ) + 1 ≤ 2 ^ J := by exact_mod_cast hMJ
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Ico (-(2 ^ J : ℤ)) (2 ^ J) := by
    intro m hm
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
    constructor <;> linarith [hm.1, hm.2]
  have hlab : ∀ {X : Type} [AddCommMonoid X] (G : ℤ → X), (∀ m ∉ Finset.Icc (-(M : ℤ)) M, G m = 0) →
      ∑ x : Qubits (J + 1), G (signedVal x) = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, G m := by
    intro X _ G hG
    rw [sum_signedVal]
    exact (Finset.sum_subset hsub fun m _ hm => hG m hm).symm
  have hcl1 : ∑ x : Qubits (J + 1), ‖c (signedVal x)‖ ≤ B := by
    rw [hlab (fun m => ‖c m‖) fun m hm => by rw [hc0 m hm, norm_zero]]
    exact hcB
  obtain ⟨Y₁, Y₂, hY₁, hY₂, hE⟩ := lemma39 a s J (gam r δ) c hB hcl1
  -- the numbers
  have hrd : 1 ≤ r / δ := by rw [le_div_iff₀ hδ]; linarith
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2' : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlε : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hX : (1 : ℝ) / 2 ≤ r / δ * Real.log (1 / ε) := by nlinarith
  have hXpos : 0 < r / δ * Real.log (1 / ε) := by linarith
  have h2J : (2 : ℝ) ^ J ≤ 64 * (r / δ * Real.log (1 / ε)) := by
    have : ((2 ^ J : ℕ) : ℝ) ≤ 2 * ((M : ℝ) + 1) := by exact_mod_cast hJM
    push_cast at this
    linarith
  refine ⟨J, gam r δ, 1 + (a + (J + 1)), wV a (J + 1) s, Y₁, Y₂, hY₁, hY₂, ?_, ?_, ?_, ?_⟩
  · -- `M = 2^J = O((r/δ) log(1/ε))`
    calc (2 : ℝ) ^ J ≤ 64 * (r / δ * Real.log (1 / ε)) := h2J
      _ = 64 * (r / δ) * Real.log (1 / ε) := by ring
  · -- `|γ| = π/(2(r + δ)) ≤ 64/r`
    have hg0 : 0 ≤ gam r δ := by unfold gam; positivity
    rw [abs_of_nonneg hg0, gam, div_le_div_iff₀ (by positivity) hr]
    nlinarith [Real.pi_le_four]
  · -- the ancilla count `1 + (a + (J + 1))`
    have hJlog : (J : ℝ) * Real.log 2 ≤ 6 * Real.log 2 + Real.log (r / δ * Real.log (1 / ε)) := by
      have h1 := Real.log_le_log (by positivity) h2J
      rw [Real.log_pow, Real.log_mul (by norm_num) hXpos.ne',
        show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlX : -(7 / 10 : ℝ) ≤ Real.log (r / δ * Real.log (1 / ε)) := by
      have h1 := Real.log_le_log (by norm_num) hX
      rw [one_div, Real.log_inv] at h1
      linarith
    push_cast
    rcases le_or_gt 0 (Real.log (r / δ * Real.log (1 / ε))) with h | h
    · have : (J : ℝ) ≤ 6 + 2 * Real.log (r / δ * Real.log (1 / ε)) := by
        nlinarith [mul_le_mul_of_nonneg_right hl2 h]
      nlinarith
    · have : (J : ℝ) ≤ 6 := by nlinarith
      nlinarith
  · -- the block-encoding
    intro H V hH hn hV
    refine ⟨mul_mem (mul_mem hY₂ (embed_mem_unitaryGroup _ hV.1)) hY₁, hB, by positivity, ?_⟩
    have h1 := hE H V (ε / 2) hH hV
    have h3 : ∑ x : Qubits (J + 1), c (signedVal x) • expI ((signedVal x : ℝ) * gam r δ) H =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m • expI ((m : ℝ) * gam r δ) H :=
      hlab (fun m => c m • expI ((m : ℝ) * gam r δ) H) fun m hm => by rw [hc0 m hm, zero_smul]
    rw [h3] at h1
    have h2 := norm_sum_expI_sub_cfc_le hH (by positivity : 0 ≤ B * ε / 2) hn
      (Finset.Icc (-(M : ℤ)) M) c (fun m => (m : ℝ) * gam r δ) f happ
    calc ‖cfc f H - (B : ℂ) • block (Y₂ * embed (wV a (J + 1) s) V * Y₁)‖
        = ‖(cfc f H - ∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m • expI ((m : ℝ) * gam r δ) H) +
            (∑ m ∈ Finset.Icc (-(M : ℤ)) M, c m • expI ((m : ℝ) * gam r δ) H -
              (B : ℂ) • block (Y₂ * embed (wV a (J + 1) s) V * Y₁))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ B * ε / 2 + B * (ε / 2) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ h1)
          rw [norm_sub_rev]
          exact h2
      _ = B * ε := by ring

/-- **The theorem of item `SMOOTHHAM`.** -/
theorem statement : Statement :=
  theorem40

end

end QCertBench.SMOOTHHAM
