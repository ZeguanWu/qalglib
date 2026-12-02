import QCertBench.SK.Lemma1

/-!
# SK: the recursion (DN05 §3 and §5.1, Eqs. (1), (2), (4), (5), (21)–(22))

By induction on the depth: `U_{n-1}` approximates `U` within `ϵ = ϵ_{n-1}`, so
`Δ = U U_{n-1}†` is within `ϵ` of `I`; the routine gives `V, W` with `VWV†W†` within
`c_gc′ ϵ^{3/2}` of `Δ` and `d(I, V), d(I, W) < c_gc″ √ϵ`; the recursive sequences approximate `V`
and `W` within `ϵ`, so by Lemma 1 their commutator is within `(8c_gc″ + 4c_gc″² + 13) ϵ^{3/2}` of
`VWV†W†` (for `ϵ ≤ 1`), and `U_n = V_{n-1} W_{n-1} V†_{n-1} W†_{n-1} U_{n-1}` is within
`c_approx ϵ^{3/2} = ϵ_n` of `U = Δ U_{n-1}` (DN05 (21)–(22)).
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- A `GC-Approx-Decompose` routine has positive constants (apply it to `Δ = I`, `ϵ = 1`). -/
theorem IsGCApproxDecompose.pos {c' c'' : ℝ} {gc : Mat d → Mat d × Mat d}
    (h : IsGCApproxDecompose c' c'' gc) : 0 < c' ∧ 0 < c'' := by
  obtain ⟨-, -, h3⟩ := h 1 (one_mem _)
  obtain ⟨h4, h5, -⟩ := h3 1 one_pos (by simp [opDist])
  refine ⟨?_, ?_⟩
  · have := (opDist_nonneg _ _).trans_lt h4; simpa using this
  · have := (opDist_nonneg _ _).trans_lt h5; simpa using this

theorem cApprox_ge {c' c'' : ℝ} (h1 : 0 < c') (h2 : 0 < c'') : 13 ≤ cApprox c' c'' := by
  unfold cApprox; nlinarith [sq_nonneg c'']

/-- `0 < ϵ_n ≤ ϵ₀` when `ϵ₀ c² < 1`. -/
theorem epsSeq_pos_le {c ε₀ : ℝ} (hc : 0 < c) (h0 : 0 < ε₀) (h1 : ε₀ * c ^ 2 < 1) :
    ∀ n, 0 < epsSeq c ε₀ n ∧ epsSeq c ε₀ n ≤ ε₀
  | 0 => ⟨h0, le_rfl⟩
  | n + 1 => by
    obtain ⟨hp, hle⟩ := epsSeq_pos_le hc h0 h1 n
    show 0 < c * epsSeq c ε₀ n ^ (3 / 2 : ℝ) ∧ c * epsSeq c ε₀ n ^ (3 / 2 : ℝ) ≤ ε₀
    rw [rpow_three_halves hp.le]
    have hs := Real.sqrt_nonneg (epsSeq c ε₀ n)
    have hcs : c * Real.sqrt (epsSeq c ε₀ n) ≤ 1 := by
      have h2 : (c * Real.sqrt (epsSeq c ε₀ n)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt hp.le]
        nlinarith [sq_nonneg c]
      nlinarith [mul_nonneg hc.le hs]
    refine ⟨by positivity, ?_⟩
    calc c * (epsSeq c ε₀ n * Real.sqrt (epsSeq c ε₀ n))
        = epsSeq c ε₀ n * (c * Real.sqrt (epsSeq c ε₀ n)) := by ring
      _ ≤ epsSeq c ε₀ n * 1 := mul_le_mul_of_nonneg_left hcs hp.le
      _ ≤ ε₀ := by linarith

/-- Lemma 1's bound (14) with `Δ = ϵ`, `δ = c″ √ϵ` and `ϵ ≤ 1` is at most
`(8c″ + 4c″² + 13) ϵ^{3/2}`. -/
theorem lemma1_bound {e c'' : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    8 * e * (c'' * Real.sqrt e) + 4 * e * (c'' * Real.sqrt e) ^ 2 + 8 * e ^ 2 + 4 * e ^ 3 + e ^ 4 ≤
      (8 * c'' + 4 * c'' ^ 2 + 13) * (e * Real.sqrt e) := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ e = s ^ 2 :=
    ⟨Real.sqrt e, Real.sqrt_nonneg _, (Real.sq_sqrt he0).symm⟩
  rw [Real.sqrt_sq hs0]
  have hs1 : s ≤ 1 := by nlinarith
  have h4 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have h6 : s ^ 6 ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have h8 : s ^ 8 ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have hc4 : c'' ^ 2 * s ^ 4 ≤ c'' ^ 2 * s ^ 3 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  have hL : 8 * s ^ 2 * (c'' * s) + 4 * s ^ 2 * (c'' * s) ^ 2 + 8 * (s ^ 2) ^ 2 + 4 * (s ^ 2) ^ 3 +
      (s ^ 2) ^ 4 = 8 * c'' * s ^ 3 + 4 * (c'' ^ 2 * s ^ 4) + 8 * s ^ 4 + 4 * s ^ 6 + s ^ 8 := by
    ring
  have hR : (8 * c'' + 4 * c'' ^ 2 + 13) * (s ^ 2 * s) =
      8 * c'' * s ^ 3 + 4 * (c'' ^ 2 * s ^ 3) + 13 * s ^ 3 := by ring
  rw [hL, hR]
  linarith

/-- The algorithm's step, unfolded. -/
theorem solovayKitaev_succ (basic : Mat d → List (Mat d)) (gc : Mat d → Mat d × Mat d) (n : ℕ)
    (U : Mat d) :
    solovayKitaev basic gc (n + 1) U =
      solovayKitaev basic gc n (gc (U * (seqOp (solovayKitaev basic gc n U))ᴴ)).1 ++
      solovayKitaev basic gc n (gc (U * (seqOp (solovayKitaev basic gc n U))ᴴ)).2 ++
      seqInv (solovayKitaev basic gc n (gc (U * (seqOp (solovayKitaev basic gc n U))ᴴ)).1) ++
      seqInv (solovayKitaev basic gc n (gc (U * (seqOp (solovayKitaev basic gc n U))ᴴ)).2) ++
      solovayKitaev basic gc n U := rfl

/-- One step of the recursion: the accuracy. -/
theorem step_accuracy {U Ut V W Vt Wt : Mat d} {c' c'' e : ℝ} (he0 : 0 < e)
    (he1 : e ≤ 1) (hUt : Ut ∈ SU d) (hV : V ∈ SU d) (hW : W ∈ SU d)
    (hVt : Vt ∈ SU d) (hWt : Wt ∈ SU d)
    (hdV : opDist V Vt < e) (hdW : opDist W Wt < e)
    (hgc : opDist (groupComm V W) (U * Utᴴ) < c' * e ^ (3 / 2 : ℝ))
    (hgV : opDist 1 V < c'' * Real.sqrt e) (hgW : opDist 1 W < c'' * Real.sqrt e) :
    opDist U (Vt * Wt * Vtᴴ * Wtᴴ * Ut) < cApprox c' c'' * e ^ (3 / 2 : ℝ) := by
  have uUt := unitary_of_SU hUt
  have L1 := lemma1 d V W Vt Wt e (c'' * Real.sqrt e) (unitary_of_SU hV) (unitary_of_SU hW)
    (unitary_of_SU hVt) (unitary_of_SU hWt) hdV hdW hgV hgW
  have hb := lemma1_bound (c'' := c'') he0.le he1
  have hUeq : U = U * Utᴴ * Ut := by rw [mul_assoc, conjTranspose_mul_self uUt, mul_one]
  have hsplit : U - Vt * Wt * Vtᴴ * Wtᴴ * Ut =
      ((U * Utᴴ - groupComm V W) + (groupComm V W - groupComm Vt Wt)) * Ut := by
    conv_lhs => rw [hUeq]
    simp only [groupComm]; noncomm_ring
  unfold opDist at hgc L1 ⊢
  rw [hsplit]
  calc ‖((U * Utᴴ - groupComm V W) + (groupComm V W - groupComm Vt Wt)) * Ut‖
      ≤ ‖(U * Utᴴ - groupComm V W) + (groupComm V W - groupComm Vt Wt)‖ :=
        norm_mul_unitary_le _ uUt
    _ ≤ ‖U * Utᴴ - groupComm V W‖ + ‖groupComm V W - groupComm Vt Wt‖ := norm_add_le _ _
    _ < c' * e ^ (3 / 2 : ℝ) + (8 * c'' + 4 * c'' ^ 2 + 13) * e ^ (3 / 2 : ℝ) := by
        rw [norm_sub_rev (U * Utᴴ), rpow_three_halves he0.le]
        rw [rpow_three_halves he0.le] at hgc
        have := L1.trans_le hb
        linarith
    _ = cApprox c' c'' * e ^ (3 / 2 : ℝ) := by unfold cApprox; ring

/-- **DN05 §3 and §5.1, the recursion.** -/
theorem recursion : Recursion := by
  intro d 𝒢 h𝒢 c' c'' gc hgc ε₀ l₀ h0 h1 hnet
  obtain ⟨hSU, hinv, -⟩ := h𝒢
  obtain ⟨hc', hc''⟩ := hgc.pos
  have hc13 := cApprox_ge hc' hc''
  have hε := epsSeq_pos_le (by linarith) h0 h1
  have hε01 : ε₀ ≤ 1 := by nlinarith
  intro n
  induction n with
  | zero =>
    intro U hU
    obtain ⟨hs, hl, -⟩ := lookup_spec 𝒢 l₀ U
    refine ⟨hs, ?_, hnet U hU⟩
    rw [pow_zero, one_mul]
    exact hl
  | succ n ih =>
    intro U hU
    rw [solovayKitaev_succ]
    obtain ⟨hsU, hlU, hdU⟩ := ih U hU
    have hUn := seqOp_mem_SU hSU hsU
    have hΔ : U * (seqOp (solovayKitaev (lookup 𝒢 l₀) gc n U))ᴴ ∈ SU d :=
      mul_mem hU (conjTranspose_mem_SU hUn)
    obtain ⟨hV, hW, hspec⟩ := hgc _ hΔ
    obtain ⟨hsV, hlV, hdV⟩ := ih _ hV
    obtain ⟨hsW, hlW, hdW⟩ := ih _ hW
    obtain ⟨he0, he1⟩ := hε n
    have hdΔ : opDist 1 (U * (seqOp (solovayKitaev (lookup 𝒢 l₀) gc n U))ᴴ) <
        epsSeq (cApprox c' c'') ε₀ n :=
      (norm_one_sub_mul_conjTranspose_le U (unitary_of_SU hUn)).trans_lt hdU
    obtain ⟨hgcΔ, hgV, hgW⟩ := hspec _ he0 hdΔ
    refine ⟨?_, ?_, ?_⟩
    · exact isSeq_append (isSeq_append (isSeq_append (isSeq_append hsV hsW)
        (isSeq_seqInv hinv hsV)) (isSeq_seqInv hinv hsW)) hsU
    · simp only [List.length_append, length_seqInv, pow_succ]
      nlinarith
    · simp only [seqOp_append', seqOp_seqInv']
      exact step_accuracy he0 (he1.trans hε01) hUn hV hW (seqOp_mem_SU hSU hsV)
        (seqOp_mem_SU hSU hsW) hdV hdW hgcΔ hgV hgW

/-- **DN05 (4).** -/
theorem eq4 : Eq4 := by
  intro c ε₀ hc h0 n
  have ha : 0 < ε₀ * c ^ 2 := by positivity
  induction n with
  | zero => simp [epsSeq]; field_simp
  | succ n ih =>
    rw [epsSeq, ih, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le,
      pow_succ (3 / 2 : ℝ) n]
    have hc3 : (1 / c ^ 2) ^ (3 / 2 : ℝ) = 1 / c ^ 3 := by
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, ← Real.rpow_natCast c 2,
        ← Real.rpow_mul hc.le]
      norm_num
    rw [hc3]
    field_simp

end

end QCertBench.SK
