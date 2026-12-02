import QCertBench.BBSTATEPREP.Amplify

/-!
# BBSTATEPREP: the distance to the target (claim `Distance`)

A local derivation of SLSB18's "This error scales as `2^{−n}`" (p. 4):
`0 ≤ α_ℓ − α̃_ℓ < 2^{−n}` (AMPTRANS's `Approximation`), so `‖α − α̃‖₂ < √d 2^{−n}`, and
`‖x/‖x‖ − y/‖y‖‖ ≤ 2‖x − y‖/‖y‖`.
-/

namespace QCertBench.BBSTATEPREP

open QCertBench.CIRCUIT QCertBench.AMPTRANS

noncomputable section

variable {k n : ℕ}

/-- `‖x/‖x‖ − y/‖y‖‖ ≤ 2‖x − y‖/‖y‖`. -/
lemma norm_normalize_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : E}
    (hX : X ≠ 0) (hY : Y ≠ 0) :
    ‖((‖X‖ : ℝ) : ℂ)⁻¹ • X - ((‖Y‖ : ℝ) : ℂ)⁻¹ • Y‖ ≤ 2 * ‖X - Y‖ / ‖Y‖ := by
  have hx : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hy : 0 < ‖Y‖ := norm_pos_iff.2 hY
  have hsplit : ((‖X‖ : ℝ) : ℂ)⁻¹ • X - ((‖Y‖ : ℝ) : ℂ)⁻¹ • Y =
      ((‖Y‖ : ℝ) : ℂ)⁻¹ • (X - Y) + ((((‖X‖⁻¹ - ‖Y‖⁻¹ : ℝ)) : ℂ)) • X := by
    push_cast
    rw [smul_sub, sub_smul]
    abel
  have h2 : ‖((((‖X‖⁻¹ - ‖Y‖⁻¹ : ℝ)) : ℂ)) • X‖ = |‖Y‖ - ‖X‖| / ‖Y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖X‖⁻¹ - ‖Y‖⁻¹ = (‖Y‖ - ‖X‖) / (‖X‖ * ‖Y‖) := by
      field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hx hy)]
    field_simp
  have h1 : ‖((‖Y‖ : ℝ) : ℂ)⁻¹ • (X - Y)‖ = ‖X - Y‖ / ‖Y‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, inv_mul_eq_div]
  have h3 : |‖Y‖ - ‖X‖| ≤ ‖X - Y‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le X Y
  rw [hsplit]
  calc _ ≤ ‖((‖Y‖ : ℝ) : ℂ)⁻¹ • (X - Y)‖ + ‖((((‖X‖⁻¹ - ‖Y‖⁻¹ : ℝ)) : ℂ)) • X‖ := norm_add_le _ _
    _ = ‖X - Y‖ / ‖Y‖ + |‖Y‖ - ‖X‖| / ‖Y‖ := by rw [h1, h2]
    _ ≤ ‖X - Y‖ / ‖Y‖ + ‖X - Y‖ / ‖Y‖ := by gcongr
    _ = 2 * ‖X - Y‖ / ‖Y‖ := by ring

/-- The vector `∑_ℓ v_ℓ |ℓ⟩` and its norm `‖v‖₂`. -/
abbrev vec (v : Qubits k → ℝ) : State k :=
  ∑ e, ((v e : ℝ) : ℂ) • ket e

lemma norm_vec (v : Qubits k → ℝ) : ‖vec v‖ = norm2 v := by
  have h := norm_sq_sum_ket (fun e : Qubits k => e) (fun _ _ h => h) (fun e => ((v e : ℝ) : ℂ))
  have h3 : ∀ e, ‖((v e : ℝ) : ℂ)‖ ^ 2 = v e ^ 2 := fun e => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [h3] at h
  rw [← norm2_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm2_nonneg _)).1 h

lemma normalized_eq (v : Qubits k → ℝ) :
    normalized v = ((‖vec v‖ : ℝ) : ℂ)⁻¹ • vec v := by
  rw [norm_vec]
  rfl

lemma vec_sub (v w : Qubits k → ℝ) : vec v - vec w = vec (fun e => v e - w e) := by
  simp only [vec, ← Finset.sum_sub_distrib, ← sub_smul]
  push_cast
  rfl

/-- **Claim `Distance`.** -/
theorem distance : Distance := by
  intro k n α val hv hne
  have hgap : ∀ e, 0 ≤ α e - tilde val e ∧ α e - tilde val e < 1 / 2 ^ n := fun e => by
    obtain ⟨-, h2, h3, -⟩ := approximation n (α e) (hv.1 e).1 (hv.1 e).2
    rw [tilde, hv.2 e]
    exact ⟨h2, h3⟩
  have hS := norm2_tilde_pos hne
  have hαpos : 0 < norm2 α := by
    obtain ⟨e, he⟩ := hne
    apply Real.sqrt_pos.2
    have hpos := tilde_pos he
    have hle : tilde val e ≤ α e := by linarith [(hgap e).1]
    calc 0 < α e ^ 2 := by nlinarith
      _ ≤ ∑ e, α e ^ 2 :=
        Finset.single_le_sum (f := fun e => α e ^ 2) (fun e _ => sq_nonneg _) (Finset.mem_univ e)
  refine ⟨hαpos, ?_⟩
  have hX : vec (tilde val) ≠ 0 := by
    intro h0
    have := norm_vec (tilde val)
    rw [h0, norm_zero] at this
    linarith
  have hY : vec α ≠ 0 := by
    intro h0
    have := norm_vec α
    rw [h0, norm_zero] at this
    linarith
  have hdiff : ‖vec (tilde val) - vec α‖ < Real.sqrt (2 ^ k) * (1 / 2 ^ n) := by
    rw [vec_sub, norm_vec, norm2]
    have hsum : ∑ e, (tilde val e - α e) ^ 2 < ∑ _e : Qubits k, (1 / 2 ^ n : ℝ) ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro e _
      obtain ⟨h1, h2⟩ := hgap e
      nlinarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    calc Real.sqrt (∑ e, (tilde val e - α e) ^ 2)
        < Real.sqrt (((2 ^ k : ℕ) : ℝ) * (1 / 2 ^ n) ^ 2) :=
          Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum
      _ = Real.sqrt (2 ^ k) * (1 / 2 ^ n) := by
          push_cast
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [normalized_eq, normalized_eq]
  calc _ ≤ 2 * ‖vec (tilde val) - vec α‖ / ‖vec α‖ := norm_normalize_sub hX hY
    _ < 2 * (Real.sqrt (2 ^ k) * (1 / 2 ^ n)) / ‖vec α‖ := by
        rw [norm_vec]
        gcongr
    _ = 2 * Real.sqrt (2 ^ k) * (1 / 2 ^ n) / norm2 α := by
        rw [norm_vec]
        ring

end

end QCertBench.BBSTATEPREP
