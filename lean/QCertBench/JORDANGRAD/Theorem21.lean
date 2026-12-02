import QCertBench.JORDANGRAD.Claims
import QCertBench.MEDIAN.Main

/-!
# JORDANGRAD: GAW17 Theorem 21

* `params`: claim `Params`, the bit counts.
* `run_fail`: one run fails coordinate `i` with probability at most `1/3` (Theorem 21's proof, first
  two sentences: Lemma 20 for `h(x) = f(y + rx)/N_M`).
* `theorem21`: claim `Theorem21`: coordinate-wise median of `O(log(d/ρ))` runs (MEDIAN with `γ = 1/3`
  and `δ = ρ/d`), and a union bound over the coordinates.
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix MeasureTheory

noncomputable section

variable {d n : ℕ}

/-! ## The bit counts -/

/-- `x ≤ 2^{⌈log₂ x⌉} < 2x`. -/
lemma two_zpow_ceil {x : ℝ} (hx : 0 < x) :
    x ≤ (2 : ℝ) ^ ⌈Real.logb 2 x⌉ ∧ (2 : ℝ) ^ ⌈Real.logb 2 x⌉ < 2 * x := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h21 : (1 : ℝ) < 2 := by norm_num
  have he : (2 : ℝ) ^ Real.logb 2 x = x := Real.rpow_logb h2 (by norm_num) hx
  have hz : (2 : ℝ) ^ ⌈Real.logb 2 x⌉ = (2 : ℝ) ^ ((⌈Real.logb 2 x⌉ : ℤ) : ℝ) :=
    (Real.rpow_intCast 2 _).symm
  constructor
  · rw [hz]
    calc x = (2 : ℝ) ^ Real.logb 2 x := he.symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h21.le (Int.le_ceil _)
  · rw [hz]
    calc (2 : ℝ) ^ ((⌈Real.logb 2 x⌉ : ℤ) : ℝ) < (2 : ℝ) ^ (Real.logb 2 x + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt h21 (Int.ceil_lt_add_one _)
      _ = 2 * x := by
          rw [Real.rpow_add h2, he, Real.rpow_one]
          ring

theorem params : Params := by
  intro r ε M hr hε hM
  have hM0 : 0 < M := hε.trans hM
  obtain ⟨h1, h2⟩ := two_zpow_ceil (x := 4 / (r * ε)) (by positivity)
  obtain ⟨h3, -⟩ := two_zpow_ceil (x := 3 * r * M) (by positivity)
  have h1' : 4 / (r * ε) ≤ (2 : ℝ) ^ nEps r ε := h1
  have h2' : (2 : ℝ) ^ nEps r ε < 8 / (r * ε) := by
    calc (2 : ℝ) ^ nEps r ε < 2 * (4 / (r * ε)) := h2
      _ = 8 / (r * ε) := by ring
  have h3' : 3 * r * M ≤ (2 : ℝ) ^ nMag r M := h3
  have hprod : (2 : ℝ) ^ (3 : ℤ) < (2 : ℝ) ^ (nEps r ε + nMag r M) := by
    rw [zpow_add₀ two_ne_zero]
    have h12 : (12 : ℝ) < (4 / (r * ε)) * (3 * r * M) := by
      have e : (4 / (r * ε)) * (3 * r * M) = 12 * (M / ε) := by
        field_simp
        ring
      rw [e]
      have : 1 < M / ε := (one_lt_div hε).2 hM
      linarith
    have hmul := mul_le_mul h1' h3' (by positivity) (by positivity)
    norm_num
    linarith
  have hlt : 3 < nEps r ε + nMag r M :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hprod
  have hcast : ((gridBits r ε M : ℕ) : ℤ) = nEps r ε + nMag r M :=
    Int.toNat_of_nonneg (by omega)
  exact ⟨hcast, by omega, h1', h2', h3'⟩

/-! ## One run -/

lemma AllButFraction.mono {p q : Qubits (d * n) → Prop} (h : ∀ a, p a → q a)
    (hp : AllButFraction p) : AllButFraction q := by
  classical
  unfold AllButFraction at hp ⊢
  refine le_trans ?_ hp
  have : (Finset.univ.filter fun a => ¬ q a) ⊆ (Finset.univ.filter fun a => ¬ p a) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, fun hpa => ha.2 (h a hpa)⟩
  exact_mod_cast Finset.card_le_card this

lemma eventProb_mono (χ : State (d * n)) {E F : Qubits (d * n) → Prop} [DecidablePred E]
    [DecidablePred F] (h : ∀ a, E a → F a) : eventProb χ E ≤ eventProb χ F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _, h a (Finset.mem_filter.1 ha).2⟩)
    (fun a _ _ => measureProb_nonneg χ a)

/-- **Theorem 21's proof**: with `h(x) = f(y + rx)/N_M`, `O` is the modified phase oracle of `h`, and
Lemma 20 gives `|k_i - (r/N_M) g_i| ≤ 4/N` with probability at least `2/3`, so `|(N_M/r) k_i - g_i| ≤ ε`. -/
theorem run_fail_core {d n : ℕ} {r ε M : ℝ} (hr : 0 < r) (hε : 0 < ε) (hM : ε < M)
    (hn : (n : ℤ) = nEps r ε + nMag r M) (h1 : 4 / (r * ε) ≤ (2 : ℝ) ^ nEps r ε)
    (h2 : (2 : ℝ) ^ nEps r ε < 8 / (r * ε)) (h3 : 3 * r * M ≤ (2 : ℝ) ^ nMag r M) (c : ℝ)
    (y g : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (O : Op (d * n)) (hg : ‖g‖ ≤ M)
    (hclose : AllButFraction (fun a : Qubits (d * n) =>
      |f (y + r • gridVec a) - g ⬝ᵥ (r • gridVec a) - c| ≤ ε * r / (8 * 42 * Real.pi)))
    (hO : IsPhaseBox O (fun a => (2 : ℝ) ^ nEps r ε * f (y + r • gridVec a))) (i : Fin d) :
    eventProb (finalState d n O)
      (fun a => ε < |outputScale r M * gridVec a i - g i|) ≤ 1 / 3 := by
  set Nε : ℝ := (2 : ℝ) ^ nEps r ε with hNε
  set NM : ℝ := (2 : ℝ) ^ nMag r M with hNM
  have hNε0 : 0 < Nε := zpow_pos two_pos _
  have hNM0 : 0 < NM := zpow_pos two_pos _
  have hπ := Real.pi_pos
  have hM0 : 0 < M := hε.trans hM
  have hN : (2 : ℝ) ^ n = Nε * NM := by
    rw [hNε, hNM, ← zpow_add₀ two_ne_zero, ← hn, zpow_natCast]
  -- the function `h`, the vector `g' = (r/N_M) g` and the constant `c/N_M`
  set g' : Fin d → ℝ := (r / NM) • g with hg'
  set h : (Fin d → ℝ) → ℝ := fun x => f (y + r • x) / NM with hh
  have hg'norm : ‖g'‖ ≤ 1 / 3 := by
    rw [hg', norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hNM0)]
    calc r / NM * ‖g‖ ≤ r / NM * M := mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ 1 / 3 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hNM0]
        linarith
  have hclose' : AllButFraction (fun a : Qubits (d * n) =>
      |h (gridVec a) - g' ⬝ᵥ gridVec a - c / NM| ≤ 1 / (42 * Real.pi * 2 ^ n)) := by
    refine AllButFraction.mono (fun a ha => ?_) hclose
    have e : h (gridVec a) - g' ⬝ᵥ gridVec a - c / NM =
        (f (y + r • gridVec a) - g ⬝ᵥ (r • gridVec a) - c) / NM := by
      simp only [hh, hg', smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp
    rw [e, abs_div, abs_of_pos hNM0, hN, div_le_iff₀ hNM0]
    refine ha.trans ?_
    have hb : Nε * (ε * r) ≤ 8 := by
      have := mul_lt_mul_of_pos_right h2 (by positivity : 0 < r * ε)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have e2 : 1 / (42 * Real.pi * (Nε * NM)) * NM = 1 / (42 * Real.pi * Nε) := by
      field_simp
    rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hO' : IsPhaseBox O (fun a => (2 : ℝ) ^ n * h (gridVec a)) := by
    intro a
    have e : (2 : ℝ) ^ n * h (gridVec a) = Nε * f (y + r • gridVec a) := by
      simp only [hh]
      rw [hN]
      field_simp
    show act O (ket a) =
      Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * h (gridVec a) : ℝ) : ℂ)) • ket a
    rw [e]
    exact hO a
  have hL := lemma20 d n (c / NM) g' h O hg'norm hclose' hO' i
  refine (eventProb_mono _ fun a ha => ?_).trans hL
  -- `|(N_M/r) k - g_i| > ε` implies `|k - (r/N_M) g_i| > 4/N`
  have hsc : outputScale r M = NM / r := rfl
  have hg'i : g' i = r / NM * g i := by
    simp only [hg', Pi.smul_apply, smul_eq_mul]
  have e : outputScale r M * gridVec a i - g i = NM / r * (gridVec a i - g' i) := by
    rw [hsc, hg'i]
    field_simp
  have ha' : ε < NM / r * |gridVec a i - g' i| := by
    have := ha
    rw [e, abs_mul, abs_of_pos (div_pos hNM0 hr)] at this
    exact this
  have hstep : 4 / (2 : ℝ) ^ n ≤ ε * (r / NM) := by
    rw [hN, div_le_iff₀ (by positivity)]
    have hb : 4 ≤ Nε * (r * ε) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r * ε)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have e3 : ε * (r / NM) * (Nε * NM) = Nε * (r * ε) := by
      field_simp
    rw [e3]
    exact hb
  have hk : ε * (r / NM) < |gridVec a i - g' i| := by
    have hpos : 0 < r / NM := div_pos hr hNM0
    have := mul_lt_mul_of_pos_right ha' hpos
    have e4 : NM / r * |gridVec a i - g' i| * (r / NM) = |gridVec a i - g' i| := by
      field_simp
    rwa [e4] at this
  exact lt_of_le_of_lt hstep hk

theorem run_fail {d : ℕ} {r ε M : ℝ} (hr : 0 < r) (hε : 0 < ε) (hM : ε < M) (c : ℝ)
    (y g : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (O : Op (d * gridBits r ε M)) (hg : ‖g‖ ≤ M)
    (hclose : AllButFraction (fun a : Qubits (d * gridBits r ε M) =>
      |f (y + r • gridVec a) - g ⬝ᵥ (r • gridVec a) - c| ≤ ε * r / (8 * 42 * Real.pi)))
    (hO : IsPhaseBox O (fun a => (2 : ℝ) ^ nEps r ε * f (y + r • gridVec a))) (i : Fin d) :
    eventProb (finalState d (gridBits r ε M) O)
      (fun a => ε < |outputScale r M * gridVec a i - g i|) ≤ 1 / 3 := by
  obtain ⟨hn, -, h1, h2, h3⟩ := params r ε M hr hε hM
  exact run_fail_core hr hε hM hn h1 h2 h3 c y g f O hg hclose hO i

/-! ## The theorem -/

theorem theorem21 : Theorem21 := by
  obtain ⟨C0, hC0⟩ := MEDIAN.statement.{0} (1 / 3) (by norm_num)
  refine ⟨max C0 1, by positivity, fun d r ε M ρ hd hr hε hM hρ => ?_⟩
  set C := max C0 1 with hC
  have hCpos : 0 < C := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdρ : 0 < (d : ℝ) / ρ := by positivity
  refine ⟨Nat.le_ceil _, fun h => ?_, fun h => ?_, fun h => ?_, fun t ht => ?_⟩
  · exact Nat.ceil_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos hCpos.le (Real.log_nonpos hdρ.le h))
  · exact (Nat.ceil_lt_add_one (mul_nonneg hCpos.le (Real.log_nonneg h))).le
  · have hlog : Real.log 2 ≤ Real.log ((d : ℝ) / ρ) := Real.log_le_log two_pos h
    have hlog2 := Real.log_two_gt_d9
    have := (Nat.ceil_lt_add_one (a := C * Real.log ((d : ℝ) / ρ))
      (mul_nonneg hCpos.le (by linarith))).le
    refine this.trans ?_
    nlinarith
  · refine ⟨by rw [(cost d _).1, mul_one], fun c y g f O hg hclose hO Ω _ P _ Y hY hind hlaw => ?_⟩
    rcases le_or_gt 1 ρ with hρ1 | hρ1
    · exact measureReal_le_one.trans hρ1
    have hdρ1 : 1 < (d : ℝ) / ρ := by
      rw [one_lt_div hρ]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hlogpos : 0 < Real.log ((d : ℝ) / ρ) := Real.log_pos hdρ1
    have htpos : 0 < t := by
      have : (0 : ℝ) < t := lt_of_lt_of_le (mul_pos hCpos hlogpos) ht
      exact_mod_cast this
    set δ : ℝ := ρ / d with hδ
    have hδ0 : 0 < δ := by positivity
    have hlogδ : Real.log (1 / δ) = Real.log ((d : ℝ) / ρ) := by
      congr 1
      rw [hδ]
      field_simp
    have htC0 : C0 * Real.log (1 / δ) ≤ t := by
      rw [hlogδ]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogpos.le).trans ht
    -- the median of coordinate `i`
    have hcoord : ∀ i : Fin d,
        P.real {ω | ∃ m, MEDIAN.IsMedian
          (fun j => outputScale r M * gridVec (Y j ω) i) m ∧ ε < |m - g i|} ≤ δ := by
      intro i
      refine hC0 δ hδ0 t htC0 Ω P (fun j ω => outputScale r M * gridVec (Y j ω) i) (g i) ε
        (fun j => (Measurable.of_discrete (f := fun a : Qubits (d * gridBits r ε M) =>
          outputScale r M * gridVec a i)).comp (hY j)) ?_ ?_
      · exact hind.comp (fun _ a => outputScale r M * gridVec a i)
          (fun _ => Measurable.of_discrete)
      · intro j
        -- the event of run `j` is the union of its outcomes
        have hset : {ω | ε < |outputScale r M * gridVec (Y j ω) i - g i|} =
            ⋃ a ∈ Finset.univ.filter
              (fun a : Qubits (d * gridBits r ε M) =>
                ε < |outputScale r M * gridVec a i - g i|), {ω | Y j ω = a} := by
          ext ω
          simp
        rw [hset, measureReal_biUnion_finset]
        · simp_rw [hlaw j]
          exact run_fail hr hε hM c y g f O hg hclose hO i
        · intro a _ b _ hab
          exact Set.disjoint_left.2 fun ω (h1 : Y j ω = a) (h2 : Y j ω = b) => hab (h1.symm.trans h2)
        · intro a _
          exact hY j (measurableSet_singleton a)
    -- the union bound over the coordinates
    have hsub : {ω | ε < ‖jordanEstimate r M (fun j => Y j ω) - g‖} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin d)), {ω | ∃ m, MEDIAN.IsMedian
          (fun j => outputScale r M * gridVec (Y j ω) i) m ∧ ε < |m - g i|} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_true_left, not_exists,
        not_and, not_lt] at hcon
      have hle : ‖jordanEstimate r M (fun j => Y j ω) - g‖ ≤ ε := by
        rw [pi_norm_le_iff_of_nonneg hε.le]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact hcon i _ (medianValue_isMedian t _ htpos)
      exact absurd hω (not_lt.2 hle)
    calc P.real {ω | ε < ‖jordanEstimate r M (fun j => Y j ω) - g‖}
        ≤ P.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), {ω | ∃ m, MEDIAN.IsMedian
          (fun j => outputScale r M * gridVec (Y j ω) i) m ∧ ε < |m - g i|}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ i : Fin d, P.real {ω | ∃ m, MEDIAN.IsMedian
          (fun j => outputScale r M * gridVec (Y j ω) i) m ∧ ε < |m - g i|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum fun i _ => hcoord i
      _ = ρ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ]
          field_simp

end

end QCertBench.JORDANGRAD
