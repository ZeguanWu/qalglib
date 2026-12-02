import QCertBench.ROAA.Basic
import QCertBench.HELSTROM.Discrimination
import QCertBench.TRACEDIST.Pure
import QCertBench.LCUEXACT.Basic

/-!
# ROAA: the proof of BCCKS15 (16)

The source says only "In turn, this means that" (16), and "discard it afterward". The local steps
(`ITEM.md`, "Proof route", steps 4 and 5; issue ROAA-1):
* `trA_ketbra_tensor`, `trA_ketbra_split`: `Tr_anc` of `|0⟩|a⟩ + χ` with `Pχ = 0` is `aa* + Tr_anc χχ*`, the
  cross terms vanishing;
* `traceNorm_add_le`: the triangle inequality on Hermitian matrices, from HELSTROM's Hölder and
  `exists_projective_inner_eq`;
* `traceNorm_ketbra_sub`: `‖aa* − uu*‖₁ ≤ ‖a − u‖(‖a‖ + 1)`, from TQI (1.184);
* `eq16`, `bigO`.
-/

namespace QCertBench.ROAA

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DENSITY QCertBench.TRACEDIST
  QCertBench.HELSTROM
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {a n : ℕ}

/-! ## 1. The partial trace of `|0⟩|v⟩ + χ` -/

/-- `Tr_anc |0⟩|v⟩⟨v|⟨0| = |v⟩⟨v|`. -/
lemma trA_ketbra_tensor (v : State n) :
    trA (ketbra (tensor (ket (0 : Qubits a)) v)) = ketbra v := by
  ext y y'
  rw [trA_apply, ketbra_apply, Finset.sum_eq_single (0 : Qubits a)]
  · rw [ketbra_apply, LCUEXACT.tensor_append, LCUEXACT.tensor_append, ket_apply, ite_eq_left rfl]
    simp
  · intro x _ hx
    rw [ketbra_apply, LCUEXACT.tensor_append, ket_apply, ite_eq_right hx]
    simp
  · simp

/-- `Pχ = 0` says that `χ` vanishes on the labels with ancilla `0`. -/
lemma apply_of_down_eq_zero {χ : State (a + n)} (h : OAA2D.down χ = 0) (y : Qubits n) :
    χ (Fin.append 0 y) = 0 := by
  have h1 := congrArg (fun φ : State n => φ y) h
  simp only [QUBITIZATION.mv_apply, zeroIn_conjTranspose_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  simpa using h1

/-- **The cross terms vanish.** If `Pχ = 0` then
`Tr_anc (|0⟩|v⟩ + χ)(|0⟩|v⟩ + χ)* = |v⟩⟨v| + Tr_anc χχ*`. -/
lemma trA_ketbra_split (v : State n) {χ : State (a + n)} (h : OAA2D.down χ = 0) :
    trA (ketbra (tensor (ket (0 : Qubits a)) v + χ)) = ketbra v + trA (ketbra χ) := by
  rw [← trA_ketbra_tensor (a := a) v]
  ext y y'
  rw [Matrix.add_apply, trA_apply, trA_apply, trA_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ketbra_apply, PiLp.add_apply, LCUEXACT.tensor_append, ket_apply]
  by_cases hx : x = 0
  · subst hx
    rw [apply_of_down_eq_zero h y, apply_of_down_eq_zero h y']
    simp
  · simp [hx]

/-! ## 2. The trace norm -/

section TraceNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The triangle inequality for the trace norm on Hermitian matrices. -/
theorem traceNorm_add_le {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨μ, hμ, h⟩ := exists_projective_inner_eq (hX.add hY)
  have hS := norm_diff_le_one hμ.1
  have hsplit : hsInner (μ 0 - μ 1) (X + Y) = hsInner (μ 0 - μ 1) X + hsInner (μ 0 - μ 1) Y := by
    simp only [hsInner, Matrix.mul_add, trace_add]
  have bound : ∀ Z : Matrix ι ι ℂ, ‖hsInner (μ 0 - μ 1) Z‖ ≤ traceNorm Z := fun Z =>
    (norm_hsInner_le _ _).trans
      (by nlinarith [traceNorm_nonneg Z, norm_nonneg (μ 0 - μ 1)])
  rw [← h, hsplit, Complex.add_re]
  have h1 := (Complex.re_le_norm (hsInner (μ 0 - μ 1) X)).trans (bound X)
  have h2 := (Complex.re_le_norm (hsInner (μ 0 - μ 1) Y)).trans (bound Y)
  linarith

/-- `‖σ‖₁ = Tr σ` for a positive semidefinite `σ`. -/
lemma traceNorm_of_posSemidef {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    traceNorm σ = (trace σ).re := by
  rw [traceNorm_of_isHermitian hσ.isHermitian, hσ.isHermitian.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum]
  have h : ∀ j, |hσ.isHermitian.eigenvalues j| = hσ.isHermitian.eigenvalues j := fun j =>
    abs_of_nonneg (hσ.eigenvalues_nonneg j)
  simp only [h]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `|c v⟩⟨c v| = |c|² |v⟩⟨v|` for real `c`. -/
lemma ketbra_real_smul (c : ℝ) (v : EuclideanSpace ℂ ι) :
    ketbra (((c : ℝ) : ℂ) • v) = ((c ^ 2 : ℝ) : ℂ) • ketbra v := by
  ext x y
  simp only [ketbra_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

/-- **`‖aa* − uu*‖₁ ≤ ‖a − u‖(‖a‖ + 1)`** for a unit vector `u`, from TQI (1.184). -/
theorem traceNorm_ketbra_sub {v u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    traceNorm (ketbra v - ketbra u) ≤ ‖v - u‖ * (‖v‖ + 1) := by
  set t := ‖v‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  obtain ⟨w, hw, hvw⟩ : ∃ w : EuclideanSpace ℂ ι, ‖w‖ = 1 ∧ v = ((t : ℝ) : ℂ) • w := by
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · refine ⟨u, hu, ?_⟩
      have hv0 : v = 0 := norm_eq_zero.1 h0.symm
      rw [← h0]
      simp [hv0]
    · have hc : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      refine ⟨((t : ℝ) : ℂ)⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0, ← ht]
        exact inv_mul_cancel₀ h0.ne'
      · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hpd := traceNorm_pureDiff hw hu (sq_nonneg t) zero_le_one
  have hform : ((t ^ 2 : ℝ) : ℂ) • ketbra w - ((1 : ℝ) : ℂ) • ketbra u = ketbra v - ketbra u := by
    rw [hvw, ketbra_real_smul]
    simp
  rw [hform] at hpd
  rw [hpd]
  set c := ‖⟪w, u⟫_ℂ‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hc1 : c ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) w u
    rwa [hw, hu, one_mul] at this
  set e := ‖v - u‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hinner : ‖⟪v, u⟫_ℂ‖ = t * c := by
    rw [hvw, inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg ht0]
  have hesq : t ^ 2 + 1 - 2 * (t * c) ≤ e ^ 2 := by
    have h := @norm_sub_sq ℂ _ _ _ _ v u
    have hre : RCLike.re ⟪v, u⟫_ℂ ≤ ‖⟪v, u⟫_ℂ‖ := RCLike.re_le_norm _
    rw [hu, ← ht, ← he] at h
    rw [hinner] at hre
    nlinarith
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg he0 (by linarith), ?_⟩
  have hf0 : 0 ≤ t ^ 2 + 1 - 2 * (t * c) := by nlinarith [sq_nonneg (t - 1), mul_nonneg ht0 hc0]
  have hg : t ^ 2 + 1 + 2 * (t * c) ≤ (t + 1) ^ 2 := by nlinarith [mul_nonneg ht0 hc0]
  have hg0 : 0 ≤ t ^ 2 + 1 + 2 * (t * c) := by nlinarith [mul_nonneg ht0 hc0]
  calc (t ^ 2 + 1) ^ 2 - 4 * t ^ 2 * 1 * c ^ 2
      = (t ^ 2 + 1 - 2 * (t * c)) * (t ^ 2 + 1 + 2 * (t * c)) := by ring
    _ ≤ e ^ 2 * (t + 1) ^ 2 := mul_le_mul hesq hg hg0 (sq_nonneg e)
    _ = (e * (t + 1)) ^ 2 := by ring

end TraceNorm

/-! ## 3. Eq. (16) -/

/-- (16) with the constant bound `e`, for `e` a bound on `‖Mψ − Uψ‖`. -/
theorem eq16_aux {W : Op (a + n)} {U : Op n} (hW : W ∈ unitaryGroup (Qubits (a + n)) ℂ)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) {ψ : State n} (hψ : ‖ψ‖ = 1) {e : ℝ}
    (he : ‖act (block (ampA W)) ψ - act U ψ‖ ≤ e) :
    traceDist (trA (ketbra (act (zeroProj a n) (act (ampA W) (tensor (ket 0) ψ)))))
        (ketbra (act U ψ)) ≤ e ∧
      IsDensity (trA (ketbra (act (ampA W) (tensor (ket 0) ψ)))) ∧
      traceDist (trA (ketbra (act (ampA W) (tensor (ket 0) ψ)))) (ketbra (act U ψ)) ≤ 2 * e := by
  set v := act (block (ampA W)) ψ with hv
  set u := act U ψ with hu
  have hunit : ‖u‖ = 1 := by rw [hu, AA.norm_act_unitary hU, hψ]
  have hAmem := ampA_mem hW
  have hv1 : ‖v‖ ≤ 1 := by
    refine (norm_act_le _ _).trans ?_
    rw [hψ, mul_one]
    exact norm_block_le_one hAmem
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hsub := traceNorm_ketbra_sub (v := v) hunit
  have hsub' : traceNorm (ketbra v - ketbra u) ≤ e * (‖v‖ + 1) :=
    hsub.trans (mul_le_mul_of_nonneg_right he (by linarith))
  -- the whole vector on `a + n` qubits
  set Φ := act (ampA W) (tensor (ket 0) ψ) with hΦ
  have hΦ1 : ‖Φ‖ = 1 := by
    rw [hΦ, AA.norm_act_unitary hAmem, OAA2D.norm_tensor_zero hψ]
  set χ := Φ - tensor (ket (0 : Qubits a)) v with hχ
  have hdown : OAA2D.down Φ = v := by rw [hv, OAA2D.act_block]
  have hχ0 : OAA2D.down χ = 0 := by
    rw [hχ, OAA2D.down_sub, hdown, OAA2D.down_tensor, sub_self]
  have hsum : Φ = tensor (ket (0 : Qubits a)) v + χ := by rw [hχ]; abel
  have hPχ : act (zeroProj a n) χ = 0 := (OAA2D.zeroProj_eq_zero_iff χ).2 hχ0
  have horth : ⟪tensor (ket (0 : Qubits a)) v, χ⟫_ℂ = 0 := OAA2D.inner_tensor_of_zeroProj v hPχ
  have hnorm : ‖χ‖ ^ 2 = 1 - ‖v‖ ^ 2 := by
    have h := @norm_add_sq ℂ _ _ _ _ (tensor (ket (0 : Qubits a)) v) χ
    rw [← hsum, hΦ1, horth, norm_tensor, OAA2D.norm_ket_zero, one_mul] at h
    simp at h
    linarith
  refine ⟨?_, IsDensity.trA (isDensity_ketbra hΦ1), ?_⟩
  · rw [act_zeroProj_act, trA_ketbra_tensor, traceDist]
    nlinarith
  · rw [hsum, trA_ketbra_split v hχ0, traceDist]
    have hpsd : (trA (ketbra χ)).PosSemidef := PosSemidef.trA (posSemidef_ketbra χ)
    have hrew : ketbra v + trA (ketbra χ) - ketbra u =
        trA (ketbra χ) + (ketbra v - ketbra u) := by abel
    rw [hrew]
    have htri := traceNorm_add_le hpsd.isHermitian
      ((isHermitian_ketbra v).sub (isHermitian_ketbra u))
    have htr : traceNorm (trA (ketbra χ)) = 1 - ‖v‖ ^ 2 := by
      rw [traceNorm_of_posSemidef hpsd, trace_trA, trace_ketbra, Complex.ofReal_re, hnorm]
    have hgap : 1 - ‖v‖ ≤ e := by
      have h := norm_sub_norm_le u v
      rw [hunit, norm_sub_rev] at h
      linarith
    rw [htr] at htri
    have h1 : 1 - ‖v‖ ^ 2 ≤ 2 * e := by nlinarith
    have h2 : e * (‖v‖ + 1) ≤ 2 * e := by nlinarith
    linarith

theorem eq16 : Eq16 := by
  intro a n W Ut U s δ h hU hE hs ψ hψ
  have hM := polyM_sub_le_fourteen h hU hE hs
  have he : ‖act (block (ampA W)) ψ - act U ψ‖ ≤ 14 * δ := by
    rw [h.block_ampA_eq, ← _root_.sub_apply, ← AA.act_sub]
    refine (norm_act_le _ _).trans ?_
    rw [hψ, mul_one]
    exact hM
  obtain ⟨h1, h2, h3⟩ := eq16_aux h.1 hU hψ he
  exact ⟨h1, h2, by linarith⟩

theorem bigO : BigO := by
  intro c₁ c₂ hc₁ hc₂
  refine ⟨28 * max c₁ c₂, by positivity, ?_⟩
  intro a n W Ut U s δ hδ h hU hE hs ψ hψ
  have hE' : ‖Ut - U‖ ≤ max c₁ c₂ * δ :=
    hE.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
  have hs' : |s - 2| ≤ max c₁ c₂ * δ :=
    hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
  have hm : 0 ≤ max c₁ c₂ * δ := mul_nonneg (le_max_of_le_left hc₁) hδ
  obtain ⟨-, -, h15⟩ := eq15 a n W Ut U s _ h hU hE' hs'
  obtain ⟨h1, -, h3⟩ := eq16 a n W Ut U s _ h hU hE' hs' ψ hψ
  have h15' := h15 ψ hψ
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end

end QCertBench.ROAA
