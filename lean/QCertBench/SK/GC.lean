import QCertBench.SK.Log
import QCertBench.SK.Lemma3
import QCertBench.SK.Recursion

/-!
# SK: balanced commutators in `SU(d)` (DN05 §5.2, Eq. (33))

DN05's combination of Lemmas 2 and 3, with the sign corrected (issue SK-3). For `Δ ∈ SU(d)` with
`t = d(I, Δ)` small: `Δ = exp(iH)` with `H` traceless Hermitian, `‖H‖ ≤ (π/2) t` (`exists_log`);
Lemma 2 applied to `−H` gives Hermitian `F, G` with `[F, G] = −iH` and
`‖F‖, ‖G‖ ≤ c √‖H‖`; shifting `F, G` by multiples of `I` makes them traceless without changing the
commutator (so `V = exp(iF)`, `W = exp(iG)` lie in `SU(d)`); and Lemma 3 gives
`d(VWV†W†, exp(i × i[F, G])) = d(VWV†W†, exp(iH)) = O(t^{3/2})`, while
`d(I, V), d(I, W) ≤ 2‖F‖, 2‖G‖ = O(√t)`. For `t` not small, `V = W = I` works with a larger
constant, since `d(I, Δ) ≤ 2`.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

/-- Subtracting the trace part keeps a matrix Hermitian, makes it traceless, and at most
multiplies its norm by `1 + √d`. -/
theorem traceless_shift (hd : 1 ≤ d) {F : Mat d} (hF : F.IsHermitian) :
    (F - (F.trace / d) • (1 : Mat d)).IsHermitian ∧
      (F - (F.trace / d) • (1 : Mat d)).trace = 0 ∧
      ‖F - (F.trace / d) • (1 : Mat d)‖ ≤ (1 + Real.sqrt d) * ‖F‖ := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hreal : star F.trace = F.trace := by rw [← trace_conjTranspose, hF.eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hF.eq, star_div₀,
      hreal, star_natCast]
  · rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ hd0, sub_self]
  · calc ‖F - (F.trace / d) • (1 : Mat d)‖ ≤ ‖F‖ + ‖(F.trace / d) • (1 : Mat d)‖ :=
          norm_sub_le _ _
      _ ≤ ‖F‖ + Real.sqrt d * ‖F‖ := by
          gcongr
          rw [norm_smul, norm_div, Complex.norm_natCast]
          have h1 : ‖(1 : Mat d)‖ ≤ 1 := HYBRID.norm_one_le
          have h2 := norm_trace_le F
          have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
          calc ‖F.trace‖ / d * ‖(1 : Mat d)‖ ≤ ‖F.trace‖ / d * 1 := by gcongr
            _ ≤ d * Real.sqrt d * ‖F‖ / d := by rw [mul_one]; gcongr
            _ = Real.sqrt d * ‖F‖ := by field_simp
      _ = (1 + Real.sqrt d) * ‖F‖ := by ring

theorem comm_shift (F G : Mat d) (a b : ℂ) :
    (F - a • (1 : Mat d)) * (G - b • (1 : Mat d)) - (G - b • (1 : Mat d)) * (F - a • (1 : Mat d)) =
      F * G - G * F := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
    smul_smul]
  rw [mul_comm b a]; abel

/-- `exp(iF) ∈ SU(d)` for traceless Hermitian `F`. -/
theorem exp_I_mem_SU {F : Mat d} (hF : F.IsHermitian) (htr : F.trace = 0) :
    NormedSpace.exp (Complex.I • F) ∈ SU d := by
  refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · have := exp_I_smul_mem_unitary hF 1; simpa using this
  · rw [det_exp_I_smul hF, htr, mul_zero, Complex.exp_zero]

/-- `d(I, exp(X)) ≤ 2‖X‖` for `‖X‖ ≤ 1`. -/
theorem norm_one_sub_exp_le {X : Mat d} (h : ‖X‖ ≤ 1) : ‖1 - NormedSpace.exp X‖ ≤ 2 * ‖X‖ := by
  have h1 := norm_exp_sub_lin_le X h
  have h2 : 1 - NormedSpace.exp X = -(NormedSpace.exp X - (1 + X)) - X := by abel
  rw [h2]
  calc ‖-(NormedSpace.exp X - (1 + X)) - X‖ ≤ ‖NormedSpace.exp X - (1 + X)‖ + ‖X‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
    _ ≤ ‖X‖ ^ 2 + ‖X‖ := by linarith
    _ ≤ 2 * ‖X‖ := by nlinarith [norm_nonneg X]

/-- `(√x)³ = x^{3/2}`. -/
theorem sqrt_cube {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 3 = x ^ (3 / 2 : ℝ) := by
  rw [rpow_three_halves hx, pow_succ, pow_two, Real.mul_self_sqrt hx]

/-- The balanced commutator for one `Δ`, with bounds in `t = d(I, Δ)`. -/
theorem gc_pointwise (d : ℕ) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ Δ ∈ SU d,
    ∃ V W : Mat d, V ∈ SU d ∧ W ∈ SU d ∧
      opDist (groupComm V W) Δ ≤ C₁ * opDist 1 Δ ^ (3 / 2 : ℝ) ∧
      opDist 1 V ≤ C₂ * Real.sqrt (opDist 1 Δ) ∧ opDist 1 W ≤ C₂ * Real.sqrt (opDist 1 Δ) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine ⟨0, 0, le_rfl, le_rfl, fun Δ _ => ⟨1, 1, one_mem _, one_mem _, ?_, ?_, ?_⟩⟩ <;>
      simp [opDist, groupComm, Subsingleton.elim Δ 1]
  obtain ⟨c₁, h3⟩ := lemma3
  set κ : ℝ := Real.pi / 2 with hκ
  set A : ℝ := (1 + Real.sqrt d) * ((d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2)) with hA
  have hκ0 : 0 < κ := by positivity
  have hA0 : 0 ≤ A := by positivity
  set r₀ : ℝ := min (1 / 2) (min (1 / (d * Real.sqrt d * κ + 1)) (1 / (A ^ 2 * κ + 1))) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀1 : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀2 : r₀ ≤ 1 / (d * Real.sqrt d * κ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀3 : r₀ ≤ 1 / (A ^ 2 * κ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨8 * |c₁| * A ^ 3 * κ ^ (3 / 2 : ℝ) + 2 / r₀ ^ (3 / 2 : ℝ), 2 * A * Real.sqrt κ,
    by positivity, by positivity, fun Δ hΔ => ?_⟩
  set t := opDist 1 Δ with ht
  have ht0 : 0 ≤ t := opDist_nonneg _ _
  have hC₁ : 0 ≤ 8 * |c₁| * A ^ 3 * κ ^ (3 / 2 : ℝ) := by positivity
  by_cases hbig : r₀ ≤ t
  · -- `V = W = I`
    refine ⟨1, 1, one_mem _, one_mem _, ?_, ?_, ?_⟩
    · have hgc : groupComm (1 : Mat d) 1 = 1 := by simp [groupComm]
      rw [hgc, ← ht]
      have ht2 : t ≤ 2 := by
        rw [ht, opDist]
        calc ‖1 - Δ‖ ≤ ‖(1 : Mat d)‖ + ‖Δ‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add HYBRID.norm_one_le (norm_le_one_of_unitary (unitary_of_SU hΔ))
          _ = 2 := by norm_num
      have hmono : r₀ ^ (3 / 2 : ℝ) ≤ t ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hr₀0.le hbig (by norm_num)
      have hpos : 0 < r₀ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr₀0 _
      have : 2 ≤ 2 / r₀ ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
      have h0 : 0 ≤ 8 * |c₁| * A ^ 3 * κ ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by positivity
      rw [add_mul]; linarith
    · simp only [opDist, sub_self, norm_zero]; positivity
    · simp only [opDist, sub_self, norm_zero]; positivity
  push Not at hbig
  -- the logarithm
  have htΔ : ‖Δ - 1‖ = t := by rw [ht, opDist, norm_sub_rev]
  have ht1 : ‖Δ - 1‖ < 1 := by rw [htΔ]; linarith
  have hsmall : d * Real.sqrt d * (Real.pi / 2 * ‖Δ - 1‖) < 2 * Real.pi := by
    rw [htΔ]
    have hq : 0 < d * Real.sqrt d * κ + 1 := by positivity
    have : t < 1 / (d * Real.sqrt d * κ + 1) := hbig.trans_le hr₀2
    rw [lt_div_iff₀ hq] at this
    have hpi := Real.pi_gt_three
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg d)) hκ0.le]
  obtain ⟨H, hH, htrH, hexpH, hnH⟩ := exists_log hd hΔ ht1 hsmall
  rw [htΔ] at hnH
  -- Lemma 2 for `−H` (the sign fix of (33)), then traceless shifts
  obtain ⟨F₀, G₀, hF₀, hG₀, hFG₀, nF₀, nG₀⟩ :=
    lemma2 d (-H) hH.neg (by rw [trace_neg, htrH, neg_zero])
  rw [norm_neg] at nF₀ nG₀
  obtain ⟨hF, htrF, nF⟩ := traceless_shift hd hF₀
  obtain ⟨hG, htrG, nG⟩ := traceless_shift hd hG₀
  set F := F₀ - (F₀.trace / d) • (1 : Mat d) with hFdef
  set G := G₀ - (G₀.trace / d) • (1 : Mat d) with hGdef
  have hFG : F * G - G * F = Complex.I • (-H) := by rw [hFdef, hGdef, comm_shift, hFG₀]
  set s := A * Real.sqrt κ * Real.sqrt t with hs
  have hs0 : 0 ≤ s := by positivity
  have hsqH : Real.sqrt ‖H‖ ≤ Real.sqrt κ * Real.sqrt t := by
    rw [← Real.sqrt_mul hκ0.le]; exact Real.sqrt_le_sqrt hnH
  have nFs : ‖F‖ ≤ s := by
    calc ‖F‖ ≤ (1 + Real.sqrt d) * ‖F₀‖ := nF
      _ ≤ (1 + Real.sqrt d) * ((d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2) *
          Real.sqrt ‖H‖) := by gcongr
      _ ≤ (1 + Real.sqrt d) * ((d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2) *
          (Real.sqrt κ * Real.sqrt t)) := by gcongr
      _ = s := by rw [hs, hA]; ring
  have nGs : ‖G‖ ≤ s := by
    calc ‖G‖ ≤ (1 + Real.sqrt d) * ‖G₀‖ := nG
      _ ≤ (1 + Real.sqrt d) * ((d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2) *
          Real.sqrt ‖H‖) := by gcongr
      _ ≤ (1 + Real.sqrt d) * ((d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (((d : ℝ) - 1) / 2) *
          (Real.sqrt κ * Real.sqrt t)) := by gcongr
      _ = s := by rw [hs, hA]; ring
  have hs1 : s ≤ 1 := by
    have hq : 0 < A ^ 2 * κ + 1 := by positivity
    have : t < 1 / (A ^ 2 * κ + 1) := hbig.trans_le hr₀3
    rw [lt_div_iff₀ hq] at this
    have hs2 : s ^ 2 = A ^ 2 * κ * t := by
      rw [hs, mul_pow, mul_pow, Real.sq_sqrt hκ0.le, Real.sq_sqrt ht0]
    have : s ^ 2 ≤ 1 := by rw [hs2]; nlinarith
    exact (pow_le_one_iff_of_nonneg hs0 (by norm_num)).1 this
  refine ⟨NormedSpace.exp (Complex.I • F), NormedSpace.exp (Complex.I • G), exp_I_mem_SU hF htrF,
    exp_I_mem_SU hG htrG, ?_, ?_, ?_⟩
  · -- Lemma 3
    have hV : (NormedSpace.exp (Complex.I • F))ᴴ = NormedSpace.exp ((-Complex.I) • F) := by
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hF.eq]; congr 2; simp
    have hW : (NormedSpace.exp (Complex.I • G))ᴴ = NormedSpace.exp ((-Complex.I) • G) := by
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hG.eq]; congr 2; simp
    have htarget : NormedSpace.exp (Complex.I • (Complex.I • (F * G - G * F))) = Δ := by
      rw [hFG, ← hexpH]; congr 1
      rw [smul_neg, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul]; congr 1
      rw [Complex.I_mul_I]; ring
    have hgc : groupComm (NormedSpace.exp (Complex.I • F)) (NormedSpace.exp (Complex.I • G)) =
        NormedSpace.exp (Complex.I • F) * NormedSpace.exp (Complex.I • G) *
          NormedSpace.exp ((-Complex.I) • F) * NormedSpace.exp ((-Complex.I) • G) := by
      rw [groupComm, hV, hW]
    rw [hgc, ← htarget]
    have hcube : s ^ 3 = A ^ 3 * κ ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by
      rw [hs, mul_pow, mul_pow, sqrt_cube hκ0.le, sqrt_cube ht0]
    rcases eq_or_lt_of_le hs0 with hs00 | hspos
    · -- `s = 0`: `F = G = 0`
      have hF0 : F = 0 := norm_eq_zero.1 (le_antisymm (hs00 ▸ nFs) (norm_nonneg _))
      have hG0 : G = 0 := norm_eq_zero.1 (le_antisymm (hs00 ▸ nGs) (norm_nonneg _))
      rw [hF0, hG0]
      simp [opDist]
      positivity
    · have h := h3 d F G (2 * s) hF hG (by linarith) (by linarith)
      calc _ ≤ c₁ * (2 * s) ^ 3 := h
        _ ≤ |c₁| * (2 * s) ^ 3 := by gcongr; exact le_abs_self _
        _ = 8 * |c₁| * s ^ 3 := by ring
        _ = 8 * |c₁| * A ^ 3 * κ ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by rw [hcube]; ring
        _ ≤ _ := by
            have : 0 ≤ 2 / r₀ ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) := by positivity
            rw [add_mul]; exact le_add_of_nonneg_right this
  · have h := norm_one_sub_exp_le (X := Complex.I • F)
      (by rw [norm_smul, Complex.norm_I, one_mul]; linarith)
    rw [norm_smul, Complex.norm_I, one_mul] at h
    calc opDist 1 (NormedSpace.exp (Complex.I • F)) ≤ 2 * ‖F‖ := h
      _ ≤ 2 * s := by linarith
      _ = 2 * A * Real.sqrt κ * Real.sqrt t := by rw [hs]; ring
  · have h := norm_one_sub_exp_le (X := Complex.I • G)
      (by rw [norm_smul, Complex.norm_I, one_mul]; linarith)
    rw [norm_smul, Complex.norm_I, one_mul] at h
    calc opDist 1 (NormedSpace.exp (Complex.I • G)) ≤ 2 * ‖G‖ := h
      _ ≤ 2 * s := by linarith
      _ = 2 * A * Real.sqrt κ * Real.sqrt t := by rw [hs]; ring

/-- **DN05 §5.2**, as the routine `GC-Approx-Decompose`. -/
theorem gcApproxDecompose : GCApproxDecompose := by
  intro d
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := gc_pointwise d
  classical
  let gc : Mat d → Mat d × Mat d := fun Δ =>
    if hΔ : Δ ∈ SU d then ((h Δ hΔ).choose, (h Δ hΔ).choose_spec.choose) else (1, 1)
  refine ⟨C₁ + 1, C₂ + 1, gc, fun Δ hΔ => ?_⟩
  obtain ⟨hV, hW, h1, h2, h3⟩ := (h Δ hΔ).choose_spec.choose_spec
  have hgc : gc Δ = ((h Δ hΔ).choose, (h Δ hΔ).choose_spec.choose) := dite_eq_left hΔ
  rw [hgc]
  refine ⟨hV, hW, fun ε hε htε => ⟨?_, ?_, ?_⟩⟩
  · have hmono : opDist 1 Δ ^ (3 / 2 : ℝ) ≤ ε ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (opDist_nonneg _ _) htε.le (by norm_num)
    have hpos : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
    calc _ ≤ C₁ * opDist 1 Δ ^ (3 / 2 : ℝ) := h1
      _ ≤ C₁ * ε ^ (3 / 2 : ℝ) := by gcongr
      _ < (C₁ + 1) * ε ^ (3 / 2 : ℝ) := by linarith
  · have hmono : Real.sqrt (opDist 1 Δ) ≤ Real.sqrt ε := Real.sqrt_le_sqrt htε.le
    have hpos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    calc _ ≤ C₂ * Real.sqrt (opDist 1 Δ) := h2
      _ ≤ C₂ * Real.sqrt ε := by gcongr
      _ < (C₂ + 1) * Real.sqrt ε := by linarith
  · have hmono : Real.sqrt (opDist 1 Δ) ≤ Real.sqrt ε := Real.sqrt_le_sqrt htε.le
    have hpos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    calc _ ≤ C₂ * Real.sqrt (opDist 1 Δ) := h3
      _ ≤ C₂ * Real.sqrt ε := by gcongr
      _ < (C₂ + 1) * Real.sqrt ε := by linarith

end

end QCertBench.SK
