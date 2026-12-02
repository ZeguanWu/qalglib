import QCertBench.BHMTPHASE.States
import QCertBench.BHMTPHASE.Trig
import QCertBench.QFT.Basic
import QCertBench.CIRCUIT.Measure

/-!
# BHMTPHASE: the claims of the statement

* `Definition9`: `circDist` is the minimum of BHMT Definition 9 (Mathlib's `round_le`);
* `Lemma10`: from the overlap `(1/M) ∑_y e^{2πi(ω₁ - ω₀)y}` (`QCertBench.BHMTPHASE.States`) and its
  closed form (`QCertBench.BHMTPHASE.Geom`);
* `Theorem11`: the first display of its proof; the integer case (`F_M^{-1} F_M |x⟩ = |x⟩`); each
  outcome's probability and the bound `1/(2MΔ)²`; the tail for `k > 1`, by BHMT's route (each
  outcome at distance `Δ` has probability `≤ 1/(2MΔ)²`, and the distances `MΔ` of the outcomes are
  `|t + c|` for distinct integers `t` and one `0 < |c| ≤ 1/2`), with QPE's tail sum
  `∑_{|t + c| > k} 1/(4(t + c)²) < 1/(2k - 1)`, which is at most BHMT's `1/(2(k - 1))`; and `8/π²`
  for the two nearest outcomes (`QCertBench.BHMTPHASE.Trig`; issue BHMTPHASE-1);
* `RegisterForm`: for `M = 2^m`, QFT's `qftOp` is DFT's `dft (2^m)` read through `labelEquiv`, so
  everything transfers to CIRCUIT's registers, and the amplitudes are QPE's `amp` (CEMM (5.2)).
-/

namespace QCertBench.BHMTPHASE

open QCertBench.CIRCUIT QCertBench.QPE Matrix
open scoped InnerProductSpace

noncomputable section

variable {M : ℕ} {ω : ℝ}

/-! ## The distance on the circle (Definition 9) -/

lemma circDist_le (r : ℝ) (z : ℤ) : circDist r ≤ |r - z| :=
  round_le r z

lemma circDist_neg (r : ℝ) : circDist (-r) = circDist r := by
  apply le_antisymm
  · calc circDist (-r) ≤ |-r - ((-round r : ℤ) : ℝ)| := circDist_le (-r) (-round r)
      _ = circDist r := by
          rw [circDist, ← abs_neg]
          congr 1
          push_cast
          ring
  · calc circDist r ≤ |r - ((-round (-r) : ℤ) : ℝ)| := circDist_le r (-round (-r))
      _ = circDist (-r) := by
          rw [circDist, ← abs_neg]
          congr 1
          push_cast
          ring

lemma eq_round_of_circDist_eq_zero {r : ℝ} (h : circDist r = 0) : r = round r := by
  have h0 : |r - round r| = 0 := h
  linarith [sub_eq_zero.1 (abs_eq_zero.1 h0)]

theorem definition9 : Definition9 := by
  intro ω₀ ω₁
  refine ⟨⟨-round (ω₁ - ω₀), ?_⟩, ?_⟩
  · show |((-round (ω₁ - ω₀) : ℤ) : ℝ) + ω₁ - ω₀| = circleDist ω₀ ω₁
    rw [circleDist, circDist]
    congr 1
    push_cast
    ring
  · rintro _ ⟨z, rfl⟩
    calc circleDist ω₀ ω₁ ≤ |(ω₁ - ω₀) - ((-z : ℤ) : ℝ)| := circDist_le _ _
      _ = |(z : ℝ) + ω₁ - ω₀| := by
          congr 1
          push_cast
          ring

/-! ## Lemma 10 -/

theorem lemma10 : Lemma10 := by
  intro M ω₀ ω₁ hM _ _ _ _
  rw [inner_fourierState]
  refine ⟨fun h => ?_, fun h => norm_geoM_sq h⟩
  rw [eq_round_of_circDist_eq_zero h, geoM_int hM, norm_one, one_pow]

/-! ## Theorem 11 -/

/-- When `Mω` is no integer, no outcome is at distance `0`. -/
lemma circDist_ne_zero (hM : 0 < M) (hn : ∀ n : ℤ, (M : ℝ) * ω ≠ n) (x : Fin M) :
    circDist (((x : ℕ) : ℝ) / M - ω) ≠ 0 := by
  intro h
  set R := round (((x : ℕ) : ℝ) / M - ω) with hR
  have h' : ((x : ℕ) : ℝ) / M - ω = R := eq_round_of_circDist_eq_zero h
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hxM : (M : ℝ) * (((x : ℕ) : ℝ) / M) = (x : ℕ) := by field_simp
  apply hn ((x : ℕ) - M * R)
  push_cast
  have e := congrArg (fun t => (M : ℝ) * t) h'
  simp only [mul_sub, hxM] at e
  linarith

/-- The integer case: `Mω = x` is a label, `F_M^{-1}|S_M(ω)⟩ = |x⟩` and `Prob(X = x) = 1`. -/
lemma integer_case (hM : 0 < M) (h0 : 0 ≤ ω) (h1 : ω < 1) (n : ℤ) (hn : (M : ℝ) * ω = n) :
    ∃ x : Fin M, ((x : ℕ) : ℝ) = M * ω ∧
      toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (fourierState M ω) = EuclideanSpace.single x 1 ∧
      outcomeProb M ω x = 1 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ n := by
      rw [← hn]
      exact mul_nonneg hMr.le h0
    exact_mod_cast this
  have hnM : n < M := by
    have : (n : ℝ) < M := by
      rw [← hn]
      nlinarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x : Fin M, ((x : ℕ) : ℝ) = M * ω := by
    refine ⟨⟨n.toNat, by omega⟩, ?_⟩
    show ((n.toNat : ℕ) : ℝ) = M * ω
    rw [hn]
    exact_mod_cast Int.toNat_of_nonneg hn0
  have hω : ω = ((x : ℕ) : ℝ) / M := by
    rw [hx]
    field_simp
  have hstate : toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (fourierState M ω) =
      EuclideanSpace.single x 1 := by
    rw [hω, ← dft_single]
    show (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ * toEuclideanCLM (𝕜 := ℂ) (DFT.dft M))
      (EuclideanSpace.single x 1) = EuclideanSpace.single x 1
    rw [← clm_mul, DFT.inv_dft, DFT.conjTranspose_dft_mul_dft, clm_one]
    rfl
  refine ⟨x, hx, hstate, ?_⟩
  rw [outcomeProb, hstate, prob_basisMeas, single_one_apply, ite_eq_left rfl, norm_one, one_pow]

/-- In the integer case, any event that contains the outcomes at distance `0` has probability
`1`. -/
lemma one_le_sum_of_int (hM : 0 < M) (h0 : 0 ≤ ω) (h1 : ω < 1) (n : ℤ) (hn : (M : ℝ) * ω = n)
    {c : ℝ} (hc : 0 ≤ c) :
    1 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ c),
      outcomeProb M ω x := by
  obtain ⟨x, hx, -, hP⟩ := integer_case hM h0 h1 n hn
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hxω : ((x : ℕ) : ℝ) / M = ω := by
    rw [hx]
    field_simp
  have hmem : x ∈ Finset.univ.filter (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ c) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hxω, circleDist, sub_self, circDist, round_zero, Int.cast_zero, sub_zero, abs_zero]
    exact hc
  calc (1 : ℝ) = outcomeProb M ω x := hP.symm
    _ ≤ _ := Finset.single_le_sum (fun y _ => outcomeProb_nonneg ω y) hmem

/-- Each outcome's probability, when `Mω` is no integer. -/
lemma outcomeProb_formula (hM : 0 < M) (hn : ∀ n : ℤ, (M : ℝ) * ω ≠ n) (x : Fin M) :
    outcomeProb M ω x =
        Real.sin (M * circleDist ω ((x : ℕ) / M) * Real.pi) ^ 2 /
          (M ^ 2 * Real.sin (circleDist ω ((x : ℕ) / M) * Real.pi) ^ 2) ∧
      outcomeProb M ω x ≤ 1 / (2 * M * circleDist ω ((x : ℕ) / M)) ^ 2 := by
  have hne := circDist_ne_zero hM hn x
  have hP : outcomeProb M ω x = ‖geoM M (((x : ℕ) : ℝ) / M - ω)‖ ^ 2 := by
    rw [outcomeProb_eq_geoM, ← norm_geoM_neg, neg_sub]
  rw [hP]
  exact ⟨norm_geoM_sq hne, norm_geoM_sq_le hM hne⟩

/-- BHMT's tail: the outcomes farther than `k/M` from `ω` have total probability `< 1/(2k - 1)`. -/
lemma bad_sum_lt (hM : 0 < M) (hn : ∀ n : ℤ, (M : ℝ) * ω ≠ n) {k : ℕ} (hk : 1 ≤ k) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin M => (k : ℝ) / M < circDist (((x : ℕ) : ℝ) / M - ω)),
      outcomeProb M ω x < 1 / (2 * k - 1) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  -- the labelling: `M Δ_x = |T_x + c|` with `c = round(Mω) - Mω`
  set A := round ((M : ℝ) * ω) with hA
  set c : ℝ := A - M * ω with hc
  set R : Fin M → ℤ := fun x => round (((x : ℕ) : ℝ) / M - ω) with hR
  set T : Fin M → ℤ := fun x => ((x : ℕ) : ℤ) - A - M * R x with hT
  have hc0 : c ≠ 0 := by
    intro h
    apply hn A
    rw [hc] at h
    linarith
  have hc1 : |c| ≤ 1 / 2 := by
    rw [hc, abs_sub_comm]
    exact abs_sub_round _
  have herr : ∀ x : Fin M, (M : ℝ) * circDist (((x : ℕ) : ℝ) / M - ω) = |(T x : ℝ) + c| := by
    intro x
    have e : (T x : ℝ) + c = M * ((((x : ℕ) : ℝ) / M - ω) - round (((x : ℕ) : ℝ) / M - ω)) := by
      simp only [hT, hc, hR]
      push_cast
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hMr, circDist]
  have hTinj : Function.Injective T := by
    intro x x' h
    simp only [hT] at h
    have hlt : ((x : ℕ) : ℤ) < M := by exact_mod_cast x.isLt
    have hlt' : ((x' : ℕ) : ℤ) < M := by exact_mod_cast x'.isLt
    have hge : (0 : ℤ) ≤ ((x : ℕ) : ℤ) := Nat.cast_nonneg _
    have hge' : (0 : ℤ) ≤ ((x' : ℕ) : ℤ) := Nat.cast_nonneg _
    have hd : ((x : ℕ) : ℤ) - (x' : ℕ) = M * (R x - R x') := by linarith
    have hN : (0 : ℤ) < M := by exact_mod_cast hM
    have hR0 : R x - R x' = 0 := by
      rcases lt_trichotomy (R x - R x') 0 with h1 | h1 | h1
      · nlinarith
      · exact h1
      · nlinarith
    rw [hR0, mul_zero] at hd
    exact Fin.ext (by omega)
  have hbound : ∀ x, outcomeProb M ω x ≤ 1 / (4 * ((T x : ℝ) + c) ^ 2) := by
    intro x
    have h1 : outcomeProb M ω x ≤ 1 / (2 * M * circDist (((x : ℕ) : ℝ) / M - ω)) ^ 2 :=
      (outcomeProb_formula hM hn x).2
    rw [mul_assoc, herr] at h1
    rw [show (4 : ℝ) * ((T x : ℝ) + c) ^ 2 = (2 * |(T x : ℝ) + c|) ^ 2 by
      rw [mul_pow, sq_abs]
      norm_num]
    exact h1
  have hbad : ∀ x : Fin M, ((k : ℝ) / M < circDist (((x : ℕ) : ℝ) / M - ω) ↔
      (k : ℝ) < |(T x : ℝ) + c|) := by
    intro x
    rw [← herr, div_lt_iff₀ hMr, mul_comm]
  calc ∑ x ∈ Finset.univ.filter
          (fun x : Fin M => (k : ℝ) / M < circDist (((x : ℕ) : ℝ) / M - ω)),
        outcomeProb M ω x
      ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin M => (k : ℝ) < |(T x : ℝ) + c|),
          1 / (4 * ((T x : ℝ) + c) ^ 2) := by
        rw [Finset.filter_congr fun x _ => hbad x]
        exact Finset.sum_le_sum fun x _ => hbound x
    _ = ∑ t ∈ (Finset.univ.image T).filter (fun t : ℤ => (k : ℝ) < |(t : ℝ) + c|),
          1 / (4 * ((t : ℝ) + c) ^ 2) := by
        rw [Finset.filter_image, Finset.sum_image fun y _ y' _ h => hTinj h]
    _ < 1 / (2 * k - 1) := tail_sum hc0 hc1 hk _

/-- BHMT Theorem 11 for `k > 1`. -/
lemma tail_claim (hM : 0 < M) (h0 : 0 ≤ ω) (h1 : ω < 1) {k : ℕ} (hk : 1 < k) :
    1 - 1 / (2 * ((k : ℝ) - 1)) ≤
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ (k : ℝ) / M),
        outcomeProb M ω x := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hpos : 0 < 1 / (2 * ((k : ℝ) - 1)) := by
    apply div_pos one_pos
    linarith
  by_cases hint : ∃ n : ℤ, (M : ℝ) * ω = n
  · obtain ⟨n, hn⟩ := hint
    have h := one_le_sum_of_int hM h0 h1 n hn (c := (k : ℝ) / M) (by positivity)
    linarith
  · simp only [not_exists] at hint
    have hsum := sum_outcomeProb hM ω
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ (k : ℝ) / M)] at hsum
    have hbad := bad_sum_lt hM hint (k := k) (by omega)
    have hcongr : ∑ x ∈ Finset.univ.filter
          (fun x : Fin M => ¬ circleDist ((x : ℕ) / M) ω ≤ (k : ℝ) / M), outcomeProb M ω x =
        ∑ x ∈ Finset.univ.filter
          (fun x : Fin M => (k : ℝ) / M < circDist (((x : ℕ) : ℝ) / M - ω)),
          outcomeProb M ω x := by
      refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
      rw [not_le, circleDist, ← circDist_neg, neg_sub]
    have hle : 1 / (2 * (k : ℝ) - 1) ≤ 1 / (2 * ((k : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

/-- BHMT Theorem 11 for `k = 1` and `M > 2`, when `Mω` is no integer: the outcomes `⌊Mω⌋` and
`⌈Mω⌉ mod M` (issue BHMTPHASE-2) are within `1/M` of `ω` and together have probability at least
`8/π²`. -/
lemma two_nearest (hM : 2 < M) (h0 : 0 ≤ ω) (h1 : ω < 1) (hn : ∀ n : ℤ, (M : ℝ) * ω ≠ n) :
    8 / Real.pi ^ 2 ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ 1 / M),
        outcomeProb M ω x := by
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have hM2 : (2 : ℝ) < M := by exact_mod_cast hM
  have hr0 : 0 ≤ (M : ℝ) * ω := mul_nonneg hMr.le h0
  have hrM : (M : ℝ) * ω < M := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌊(M : ℝ) * ω⌋₊ := ⟨_, rfl⟩
  have ha_le : (a : ℝ) ≤ M * ω := by rw [ha]; exact Nat.floor_le hr0
  have ha_lt : (M : ℝ) * ω < a + 1 := by rw [ha]; exact Nat.lt_floor_add_one _
  have haM : a < M := by
    have : (a : ℝ) < M := lt_of_le_of_lt ha_le hrM
    exact_mod_cast this
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = M * ω - a := ⟨_, rfl⟩
  have hf0 : 0 < f := by
    rcases eq_or_lt_of_le ha_le with h | h
    · exact absurd (show (M : ℝ) * ω = ((a : ℤ) : ℝ) by rw [Int.cast_natCast]; exact h.symm)
        (hn a)
    · linarith
  have hf1 : f < 1 := by linarith
  -- the two nearest outcomes
  let x1 : Fin M := ⟨a, haM⟩
  let x2 : Fin M := ⟨(a + 1) % M, Nat.mod_lt _ hM0⟩
  have hx1 : ω - ((x1 : ℕ) : ℝ) / M = f / M := by
    show ω - (a : ℝ) / M = f / M
    rw [hf]
    field_simp
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ω - ((x2 : ℕ) : ℝ) / M = (f - 1) / M + z := by
    rcases Nat.lt_or_ge (a + 1) M with h | h
    · refine ⟨0, ?_⟩
      have e : (x2 : ℕ) = a + 1 := Nat.mod_eq_of_lt h
      rw [e, hf]
      push_cast
      field_simp
      ring
    · refine ⟨1, ?_⟩
      have haM' : a + 1 = M := by omega
      have e : (x2 : ℕ) = 0 := by
        show (a + 1) % M = 0
        rw [haM', Nat.mod_self]
      have haR : (a : ℝ) = M - 1 := by
        have : ((a + 1 : ℕ) : ℝ) = M := by exact_mod_cast haM'
        push_cast at this
        linarith
      rw [e, hf, haR]
      push_cast
      field_simp
      ring
  have hne : x1 ≠ x2 := by
    intro h
    have hv := congrArg Fin.val h
    change a = (a + 1) % M at hv
    rcases Nat.lt_or_ge (a + 1) M with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at hv
      omega
    · have haM' : a + 1 = M := by omega
      rw [haM', Nat.mod_self] at hv
      omega
  -- their probabilities
  have hP1 : Real.sin (Real.pi * f) ^ 2 / (Real.pi * f) ^ 2 ≤ outcomeProb M ω x1 := by
    rw [outcomeProb_eq_geoM, hx1]
    have hpos : 0 < f / M := div_pos hf0 hMr
    have hv : |f / M| ≤ 1 / 2 := by
      rw [abs_of_pos hpos, div_le_iff₀ hMr]
      linarith
    have h := norm_geoM_ge hM0 hpos.ne' hv
    rw [show (M : ℝ) * (f / M) = f by field_simp, abs_of_pos hpos,
      show (M : ℝ) * (Real.pi * (f / M)) = Real.pi * f by field_simp] at h
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rwa [div_pow, sq_abs] at h2
  have hP2 : Real.sin (Real.pi * f) ^ 2 / (Real.pi * (1 - f)) ^ 2 ≤ outcomeProb M ω x2 := by
    rw [outcomeProb_eq_geoM, hz, geoM_add_int]
    have hneg : (f - 1) / M < 0 := div_neg_of_neg_of_pos (by linarith) hMr
    have habs : |(f - 1) / (M : ℝ)| = (1 - f) / M := by
      rw [abs_of_neg hneg]
      ring
    have hv : |(f - 1) / (M : ℝ)| ≤ 1 / 2 := by
      rw [habs, div_le_iff₀ hMr]
      linarith
    have h := norm_geoM_ge hM0 hneg.ne hv
    rw [show (M : ℝ) * ((f - 1) / M) = f - 1 by field_simp,
      show Real.pi * (f - 1) = Real.pi * f - Real.pi by ring, Real.sin_sub_pi, abs_neg, habs,
      show (M : ℝ) * (Real.pi * ((1 - f) / M)) = Real.pi * (1 - f) by field_simp] at h
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rwa [div_pow, sq_abs] at h2
  -- both are within `1/M`
  have hm1 : x1 ∈ Finset.univ.filter
      (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ 1 / M) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show circDist (ω - ((x1 : ℕ) : ℝ) / M) ≤ 1 / M
    rw [hx1]
    calc circDist (f / M) ≤ |f / M - ((0 : ℤ) : ℝ)| := circDist_le _ _
      _ = f / M := by rw [Int.cast_zero, sub_zero, abs_of_pos (div_pos hf0 hMr)]
      _ ≤ 1 / M := div_le_div_of_nonneg_right hf1.le hMr.le
  have hm2 : x2 ∈ Finset.univ.filter
      (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ 1 / M) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show circDist (ω - ((x2 : ℕ) : ℝ) / M) ≤ 1 / M
    rw [hz]
    calc circDist ((f - 1) / M + z) ≤ |(f - 1) / M + z - z| := circDist_le _ _
      _ = (1 - f) / M := by
          rw [add_sub_cancel_right, abs_of_neg (div_neg_of_neg_of_pos (by linarith) hMr)]
          ring
      _ ≤ 1 / M := div_le_div_of_nonneg_right (by linarith) hMr.le
  calc 8 / Real.pi ^ 2
      ≤ Real.sin (Real.pi * f) ^ 2 / (Real.pi * f) ^ 2 +
          Real.sin (Real.pi * f) ^ 2 / (Real.pi * (1 - f)) ^ 2 := two_nearest_bound hf0 hf1
    _ ≤ outcomeProb M ω x1 + outcomeProb M ω x2 := add_le_add hP1 hP2
    _ = ∑ x ∈ {x1, x2}, outcomeProb M ω x := (Finset.sum_pair hne).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => outcomeProb_nonneg ω y
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hm1
        · exact hm2

theorem theorem11 : Theorem11 := by
  intro M ω hM h0 h1
  refine ⟨outcomeProb_eq_inner ω, fun n hn => integer_case hM h0 h1 n hn,
    fun hn x => outcomeProb_formula hM hn x, fun k hk => tail_claim hM h0 h1 hk, fun hM2 => ?_⟩
  by_cases hint : ∃ n : ℤ, (M : ℝ) * ω = n
  · obtain ⟨n, hn⟩ := hint
    have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have h := one_le_sum_of_int hM h0 h1 n hn (c := 1 / M) (by positivity)
    have hπ : 8 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  · simp only [not_exists] at hint
    exact two_nearest hM2 h0 h1 hint

/-! ## The case `M = 2^m` on qubit registers (library issue AE-2) -/

/-- `|S_{2^m}(ω)⟩` on the register is `|S_{2^m}(ω)⟩` on `Fin (2^m)` read through `labelEquiv`. -/
lemma fourierReg_apply (m : ℕ) (ω : ℝ) (y : Qubits m) :
    fourierReg m ω y = fourierState (2 ^ m) ω (QFT.labelEquiv m y) := by
  rw [fourierState_apply, QFT.labelEquiv_apply, QFT.scale_two_pow]
  rfl

/-- QPE's `geo m` is `geoM (2^m)`. -/
lemma geo_eq_geoM (m : ℕ) (v : ℝ) : geo m v = geoM (2 ^ m) v := by
  unfold geo geoM
  push_cast
  rfl

lemma sum_smul_ket_apply {m : ℕ} (c : Qubits m → ℂ) (y : Qubits m) :
    (∑ x, c x • ket x) y = c y := by
  simp [ket_apply]

/-- Measuring all wires of a register: outcome `x` has probability `|φ_x|²`. -/
lemma prob_measProj_refl {m : ℕ} (φ : State m) (x : Qubits m) :
    prob (measProj (Function.Embedding.refl (Fin m))) φ x = ‖φ x‖ ^ 2 := by
  rw [(register_measurement m m (Function.Embedding.refl (Fin m))).2 φ x]
  have e : Finset.univ.filter
      (fun x' : Qubits m => x' ∘ (Function.Embedding.refl (Fin m)) = x) = {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact Iff.rfl
  rw [e, Finset.sum_singleton]

theorem registerForm : RegisterForm := by
  intro m ω _ _
  -- the entries of `F_{2^m}^{-1}|S_{2^m}(ω)⟩` on the register
  have hentry : ∀ x : Qubits m,
      act (QFT.qftOp m)⁻¹ (fourierReg m ω) x = geoM (2 ^ m) (ω - toNat x / 2 ^ m) := by
    intro x
    rw [act_apply, QFT.qftOp, Matrix.inv_submatrix_equiv]
    simp only [Matrix.submatrix_apply, fourierReg_apply]
    rw [Equiv.sum_comp (QFT.labelEquiv m)
      (fun j => (DFT.dft (2 ^ m))⁻¹ (QFT.labelEquiv m x) j * fourierState (2 ^ m) ω j),
      ← clm_apply, inv_dft_fourierState_apply_geoM, QFT.labelEquiv_apply]
    push_cast
    rfl
  have hstate : act (QFT.qftOp m)⁻¹ (fourierReg m ω) =
      ∑ x : Qubits m, amp m ω (toNat x) • ket x := by
    ext x
    rw [sum_smul_ket_apply, hentry, amp_eq_geo, geo_eq_geoM]
  refine ⟨fun x => ?_, hstate, fun x => ?_⟩
  · ext j
    rw [act_ket]
    show QFT.qftOp m j x = fourierReg m (toNat x / 2 ^ m) j
    rw [fourierReg_apply, QFT.qftOp, Matrix.submatrix_apply, dft_apply_eq, QFT.labelEquiv_apply]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  · rw [prob_measProj_refl, hentry, outcomeProb_eq_geoM, QFT.labelEquiv_apply]
    push_cast
    rfl

end

end QCertBench.BHMTPHASE
