import QCertBench.AGGWTOMO.Prop22c

/-!
# AGGWTOMO: Theorem 23 (its first term)

Each run executes Proposition 22's program for `ζ = 1` (`ℜ(α)`) and for `ζ = i` (`ℜ(iα) = −ℑ(α)`,
the source's "applying the algorithm to `i|ψ⟩`", `PhaseRemark`) side by side on separate wires;
`2m + 1` runs, the `2d` coordinate-wise medians, `α̃_j = √d(median_ℜ − i·median_ℑ)`. Each part is
estimated within `ε/2`. The `ℓ_q` bound follows from the `ℓ_∞` one at `ε/d^{1/q}`
(Corollary 12's second term: `‖v‖_q ≤ d^{1/q}‖v‖_∞` on `[d]`).
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD QCertBench.KPTOMO Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ## Two programs side by side -/

section Par

variable {k n₁ n₂ : ℕ}

/-- `P₁` on the first `n₁` wires, then `P₂` on the last `n₂`. -/
def par (P₁ : Prog k n₁) (P₂ : Prog k n₂) : Prog k (n₁ + n₂) :=
  P₁.mapWires (Fin.castAddEmb n₂) ++ P₂.mapWires (Fin.natAddEmb n₁)

lemma act_embed_castAdd' (X : Op n₁) (u : State n₁) (v : State n₂) :
    act (embed (Fin.castAddEmb n₂) X) (tensor u v) = tensor (act X u) v := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, ContinuousLinearMap.one_apply]

lemma act_par (P₁ : Prog k n₁) (P₂ : Prog k n₂) (B : Op k) :
    act (QAlg.eval (fun _ => B) (par P₁ P₂)) (ket 0) =
      tensor (act (QAlg.eval (fun _ => B) P₁) (ket 0)) (act (QAlg.eval (fun _ => B) P₂) (ket 0)) := by
  rw [par, QAlg.eval, Circuit.eval_append, JORDANGRAD.eval_mapWires, JORDANGRAD.eval_mapWires,
    act_mul, ContinuousLinearMap.mul_apply, ket_zero_eq_tensor, act_embed_castAdd',
    act_embed_natAdd]
  rfl

lemma calls_par (c : Call) (P₁ : Prog k n₁) (P₂ : Prog k n₂) :
    Prog.calls c (par P₁ P₂) = Prog.calls c P₁ + Prog.calls c P₂ := by
  simp [par, Prog.calls, Circuit.count, List.countP_append, Circuit.mapWires, List.countP_map,
    Function.comp_def]

lemma queries_par (P₁ : Prog k n₁) (P₂ : Prog k n₂) :
    QAlg.queries (par P₁ P₂) = QAlg.queries P₁ + QAlg.queries P₂ := by
  simp [par, QAlg.queries, Circuit.count, List.countP_append, Circuit.mapWires, List.countP_map,
    Function.comp_def]

/-- The first part of a label of `n₁ + n₂` wires. -/
def leftPart (z : Qubits (n₁ + n₂)) : Qubits n₁ :=
  fun i => z (Fin.castAdd n₂ i)

lemma tensor_append (a : State n₁) (b : State n₂) (x : Qubits n₁) (y : Qubits n₂) :
    tensor a b (Fin.append x y) = a x * b y := by
  rw [tensor_apply]
  have hl : (fun i => Fin.append x y (Fin.castAdd n₂ i)) = x := funext fun i => Fin.append_left x y i
  have hr : (fun j => Fin.append x y (Fin.natAdd n₁ j)) = y := funext fun j => Fin.append_right x y j
  rw [hl, hr]

lemma setProb_tensor_left (a : State n₁) (b : State n₂) (hb : ‖b‖ = 1) (S : Finset (Qubits n₁)) :
    ∑ z ∈ univ.filter (fun z => leftPart z ∈ S), ‖tensor a b z‖ ^ 2 = ∑ z ∈ S, ‖a z‖ ^ 2 := by
  have hb2 : ∑ y, ‖b y‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hb, one_pow]
  rw [Finset.sum_filter, sum_append',
    show ∑ z ∈ S, ‖a z‖ ^ 2 = ∑ x, if x ∈ S then ‖a x‖ ^ 2 else 0 by
      rw [Finset.sum_ite_mem, Finset.univ_inter]]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hl : ∀ y : Qubits n₂, leftPart (Fin.append x y) = x := fun y => funext fun i => Fin.append_left x y i
  simp only [hl, tensor_append, norm_mul, mul_pow]
  by_cases hx : x ∈ S
  · simp only [if_pos hx]
    rw [← Finset.mul_sum, hb2, mul_one]
  · simp [hx]

lemma setProb_tensor_right (a : State n₁) (b : State n₂) (ha : ‖a‖ = 1) (S : Finset (Qubits n₂)) :
    ∑ z ∈ univ.filter (fun z => sysPart z ∈ S), ‖tensor a b z‖ ^ 2 = ∑ z ∈ S, ‖b z‖ ^ 2 := by
  have ha2 : ∑ y, ‖a y‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, ha, one_pow]
  rw [Finset.sum_filter, sum_append', Finset.sum_comm,
    show ∑ z ∈ S, ‖b z‖ ^ 2 = ∑ y, if y ∈ S then ‖b y‖ ^ 2 else 0 by
      rw [Finset.sum_ite_mem, Finset.univ_inter]]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [sysPart_append, tensor_append, norm_mul, mul_pow]
  by_cases hy : y ∈ S
  · simp only [if_pos hy]
    rw [← Finset.sum_mul, ha2, one_mul]
  · simp [hy]

end Par

/-! ## The `ℓ_∞` algorithm -/

lemma norm_sub_le_re_im (z w : ℂ) : ‖z - w‖ ≤ |z.re - w.re| + |z.im - w.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im (z - w)
  simpa using h

theorem thm23_core : ∃ C : ℝ, 0 < C ∧ ∀ (m d : ℕ) (ε δ : ℝ), 1 ≤ d → d ≤ 2 ^ m → 0 < ε →
    0 < δ → δ < 1 →
    ∃ (A : RunAlg m) (est : (Fin A.t → Qubits A.N) → Qubits m → ℂ),
      (A.queries : ℝ) ≤ C * (Real.sqrt d / ε) * Real.log (2 * d / δ) ∧
      (2 ≤ d / δ → (A.queries : ℝ) ≤ C * (Real.sqrt d / ε) * Real.log (d / δ)) ∧
      A.calls .fwd = 0 ∧ A.calls .inv = 0 ∧
      (∀ ω i, d ≤ CIRCUIT.toNat i → est ω i = 0) ∧
      ∀ U : Op m, U ∈ unitaryGroup (Qubits m) ℂ → InDim d U →
        A.outProb U {ω | ∃ i, ε < ‖est ω i - amp U i‖} ≤ δ := by
  obtain ⟨C5, hC5, h5⟩ := lemma5
  refine ⟨98400 * C5 + 1, by positivity, fun m d ε δ hd hdm hε hδ hδ1 => ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  obtain ⟨hrun, hM10, hL⟩ := runs_le hd hδ hδ1
  by_cases hε1 : 1 ≤ ε
  · refine ⟨noRun m, fun _ _ => 0, ?_, ?_, ?_, ?_, fun _ _ _ => rfl, fun U hU _ => ?_⟩
    · rw [noRun_queries, Nat.cast_zero]
      positivity
    · intro h2
      rw [noRun_queries, Nat.cast_zero]
      have := Real.log_nonneg (show (1 : ℝ) ≤ d / δ by linarith)
      positivity
    · exact noRun_calls m _
    · exact noRun_calls m _
    · have hE : {ω : Fin (noRun m).t → Qubits (noRun m).N |
          ∃ i, ε < ‖(fun _ _ => (0 : ℂ)) ω i - amp U i‖} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
        intro i
        rw [zero_sub, norm_neg]
        exact (norm_amp_le_one' hU i).trans hε1
      rw [RunAlg.outProb, hE, sampleProb_empty]
      exact hδ.le
  push Not at hε1
  set ε9 := min (ε / 2) (1 / 6) / Real.sqrt d with hε9def
  have hε9 : 0 < ε9 := by positivity
  have hε91 : ε9 ≤ 1 / 6 := by
    rw [hε9def, div_le_iff₀ hsd]
    have : Real.sqrt 1 ≤ Real.sqrt d := Real.sqrt_le_sqrt hd'
    rw [Real.sqrt_one] at this
    nlinarith [min_le_right (ε / 2) (1 / 6)]
  obtain ⟨P, hPq, hPf, hPi, hP⟩ := h5 (1 + (1 + (1 + m))) (d * gradBits ε9) (time9 (gradBits ε9))
    eps5 (by norm_num [eps5]) (by norm_num [eps5])
  obtain ⟨hB1, -⟩ := gradBits_bounds hε9 hε91
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  set M := ⌈10 * Real.log (2 * d / δ)⌉₊ with hM
  obtain ⟨hqR, hfR, hiR⟩ := queries_runProg (m := m) hd ε9 h1 P hPf hPi
  obtain ⟨hqI, hfI, hiI⟩ := queries_runProg (m := m) hd ε9 hI P hPf hPi
  set PR := runProg m d hd ε9 h1 P with hPR
  set PI := runProg m d hd ε9 hI P with hPI
  have hq5 : (QAlg.queries P : ℝ) ≤ C5 * (41 * (12 * (Real.sqrt d / ε))) := by
    refine hPq.trans (mul_le_mul_of_nonneg_left ((q5_le hε9 hε91).trans ?_) hC5.le)
    have h12 : 1 / ε9 ≤ 12 * (Real.sqrt d / ε) := by
      rw [hε9def]
      exact inv_eps9_le hd hε (c := ε / 2) (by positivity) (by linarith)
        (by rw [le_min_iff]; constructor <;> linarith)
    linarith
  have hqpar : (QAlg.queries (par PR PI) : ℝ) = 4 * QAlg.queries P := by
    rw [queries_par, hqR, hqI]
    push_cast
    ring
  refine ⟨⟨_, 2 * M + 1, par PR PI⟩,
    fun ω i => if h : CIRCUIT.toNat i < d then
      ((Real.sqrt d * medianValue (fun t => readout ⟨CIRCUIT.toNat i, h⟩ (leftPart (ω t))) : ℝ) : ℂ) -
        Complex.I * ((Real.sqrt d * medianValue (fun t => readout ⟨CIRCUIT.toNat i, h⟩ (sysPart (ω t))) :
          ℝ) : ℂ) else 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (((2 * M + 1) * QAlg.queries (par PR PI) : ℕ) : ℝ) ≤ _
    push_cast
    rw [hqpar]
    have hq0 : (0 : ℝ) ≤ QAlg.queries P := Nat.cast_nonneg _
    calc (2 * (M : ℝ) + 1) * (4 * (QAlg.queries P : ℝ))
        ≤ (25 * Real.log (2 * d / δ)) * (4 * (C5 * (41 * (12 * (Real.sqrt d / ε))))) :=
          mul_le_mul hrun (by linarith) (by positivity) (by positivity)
      _ = 49200 * C5 * (Real.sqrt d / ε) * Real.log (2 * d / δ) := by ring
      _ ≤ (98400 * C5 + 1) * (Real.sqrt d / ε) * Real.log (2 * d / δ) := by
          have : 0 ≤ (Real.sqrt d / ε) * Real.log (2 * d / δ) := by positivity
          nlinarith
  · intro h2
    show (((2 * M + 1) * QAlg.queries (par PR PI) : ℕ) : ℝ) ≤ _
    push_cast
    rw [hqpar]
    have hq0 : (0 : ℝ) ≤ QAlg.queries P := Nat.cast_nonneg _
    have hl := log_two_mul_le hδ h2
    have hld0 : 0 ≤ Real.log (d / δ) := Real.log_nonneg (by linarith)
    calc (2 * (M : ℝ) + 1) * (4 * (QAlg.queries P : ℝ))
        ≤ (25 * (2 * Real.log (d / δ))) * (4 * (C5 * (41 * (12 * (Real.sqrt d / ε))))) :=
          mul_le_mul (by linarith) (by linarith) (by positivity)
            (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hld0))
      _ = 98400 * C5 * (Real.sqrt d / ε) * Real.log (d / δ) := by ring
      _ ≤ (98400 * C5 + 1) * (Real.sqrt d / ε) * Real.log (d / δ) := by
          have hld : 0 ≤ Real.log (d / δ) := Real.log_nonneg (by linarith)
          have : 0 ≤ (Real.sqrt d / ε) * Real.log (d / δ) := by positivity
          nlinarith
  · show (2 * M + 1) * Prog.calls .fwd (par PR PI) = 0
    rw [calls_par, hfR, hfI, add_zero, mul_zero]
  · show (2 * M + 1) * Prog.calls .inv (par PR PI) = 0
    rw [calls_par, hiR, hiI, add_zero, mul_zero]
  · intro ω i hi
    simp [not_lt.2 hi]
  · intro U hU hInD
    set A : RunAlg m := ⟨_, 2 * M + 1, par PR PI⟩ with hA
    have hq := runDist_nonneg A U
    have hsum := runDist_sum A hU
    have hr : 24 / (2 : ℝ) ^ gradBits ε9 ≤ ε9 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε9] at hB1
      linarith
    have h9 : ε9 * Real.sqrt d ≤ ε / 2 := by
      rw [hε9def, div_mul_cancel₀ _ hsd.ne']
      exact min_le_left _ _
    -- the coordinates: `inl j` the real part, `inr j` the imaginary part
    let X : Fin d ⊕ Fin d → Qubits A.N → ℝ := fun k z => match k with
      | .inl j => readout j (leftPart z)
      | .inr j => readout j (sysPart z)
    let c : Fin d ⊕ Fin d → ℝ := fun k => match k with
      | .inl j => gZ 1 U d j
      | .inr j => gZ Complex.I U d j
    have hsub : {ω : Fin A.t → Qubits A.N | ∃ i, ε < ‖(fun ω i => if h : CIRCUIT.toNat i < d then
          ((Real.sqrt d * medianValue (fun t => readout ⟨CIRCUIT.toNat i, h⟩ (leftPart (ω t))) : ℝ) : ℂ) -
          Complex.I * ((Real.sqrt d * medianValue (fun t => readout ⟨CIRCUIT.toNat i, h⟩
            (sysPart (ω t))) : ℝ) : ℂ) else 0) ω i - amp U i‖} ⊆
        {ω | ∃ k, 24 / (2 : ℝ) ^ gradBits ε9 < |medianValue (fun t => X k (ω t)) - c k|} := by
      intro ω hω
      obtain ⟨i, hi⟩ := hω
      simp only at hi
      by_cases h : CIRCUIT.toNat i < d
      · rw [dif_pos h] at hi
        set j : Fin d := ⟨CIRCUIT.toNat i, h⟩
        set mR := medianValue (fun t => readout j (leftPart (ω t)))
        set mI := medianValue (fun t => readout j (sysPart (ω t)))
        have hgR : gZ 1 U d j = (amp U i).re / Real.sqrt d := by simp [gZ, j, labelOf_toNat]
        have hgI : gZ Complex.I U d j = -(amp U i).im / Real.sqrt d := by
          simp [gZ, j, labelOf_toNat, Complex.mul_re]
        by_contra hall
        simp only [Set.mem_setOf_eq, not_exists, not_lt] at hall
        have hR := hall (.inl j)
        have hIm := hall (.inr j)
        simp only [X, c] at hR hIm
        rw [hgR] at hR
        rw [hgI] at hIm
        have hn := Complex.norm_le_abs_re_add_abs_im
          (((Real.sqrt d * mR : ℝ) : ℂ) - Complex.I * ((Real.sqrt d * mI : ℝ) : ℂ) - amp U i)
        have hre : (((Real.sqrt d * mR : ℝ) : ℂ) - Complex.I * ((Real.sqrt d * mI : ℝ) : ℂ) -
            amp U i).re = Real.sqrt d * (mR - (amp U i).re / Real.sqrt d) := by
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im]
          field_simp
          ring
        have him : (((Real.sqrt d * mR : ℝ) : ℂ) - Complex.I * ((Real.sqrt d * mI : ℝ) : ℂ) -
            amp U i).im = -(Real.sqrt d * (mI - -(amp U i).im / Real.sqrt d)) := by
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re]
          field_simp
          ring
        rw [hre, him, abs_neg, abs_mul, abs_mul, abs_of_pos hsd] at hn
        have hR' := mul_le_mul_of_nonneg_left (hR.trans hr) hsd.le
        have hI' := mul_le_mul_of_nonneg_left (hIm.trans hr) hsd.le
        nlinarith
      · rw [dif_neg h, hInD i (not_lt.1 h), sub_zero, norm_zero] at hi
        exact absurd hi (not_lt.2 hε.le)
    refine (sampleProb_mono hq hsub).trans ?_
    have hstate : act (QAlg.eval (fun _ => U) A.prog) (ket 0) =
        tensor (act (QAlg.eval (fun _ => U) PR) (ket 0)) (act (QAlg.eval (fun _ => U) PI) (ket 0)) :=
      act_par PR PI U
    have hnR : ‖act (QAlg.eval (fun _ => U) PR) (ket 0)‖ = 1 :=
      (AA.norm_act_unitary (eval_mem_of_box hU PR) _).trans (norm_ket 0)
    have hnI : ‖act (QAlg.eval (fun _ => U) PI) (ket 0)‖ = 1 :=
      (AA.norm_act_unitary (eval_mem_of_box hU PI) _).trans (norm_ket 0)
    have hbad : ∀ k, ∑ z ∈ univ.filter (fun z : Qubits A.N =>
        24 / (2 : ℝ) ^ gradBits ε9 < |X k z - c k|), A.dist U z ≤ 1 / 3 := by
      intro k
      simp_rw [runDist_eq]
      rw [hstate]
      rcases k with j | j
      · have h := runZ_bad_le hd hdm hε9 hε91 h1 P hP hPf hPi hU j
        rw [setProb] at h
        have hset : (univ.filter fun z : Qubits A.N =>
            24 / (2 : ℝ) ^ gradBits ε9 < |X (.inl j) z - c (.inl j)|) =
            univ.filter fun z => leftPart z ∈ univ.filter fun z' => sysPart z' ∈
              badSet d (1 + (1 + (1 + m))) (gradBits ε9) (gZ 1 U d) j := by
          refine Finset.filter_congr fun z _ => ?_
          simp only [X, c, badSet, Finset.mem_filter, Finset.mem_univ, true_and, readout]
        rw [hset, setProb_tensor_left _ _ hnI]
        exact h
      · have h := runZ_bad_le hd hdm hε9 hε91 hI P hP hPf hPi hU j
        rw [setProb] at h
        have hset : (univ.filter fun z : Qubits A.N =>
            24 / (2 : ℝ) ^ gradBits ε9 < |X (.inr j) z - c (.inr j)|) =
            univ.filter fun z => sysPart z ∈ univ.filter fun z' => sysPart z' ∈
              badSet d (1 + (1 + (1 + m))) (gradBits ε9) (gZ Complex.I U d) j := by
          refine Finset.filter_congr fun z _ => ?_
          simp only [X, c, badSet, Finset.mem_filter, Finset.mem_univ, true_and, readout]
        rw [hset, setProb_tensor_right _ _ hnR]
        exact h
    refine (median_fail_le hq hsum X c _ hbad M).trans ?_
    rw [Fintype.card_sum, Fintype.card_fin]
    have hexp := eight_ninths_pow_le (m := M) hL hM10
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    have hd0 : (0 : ℝ) < d := by linarith
    push_cast
    calc ((d : ℝ) + d) * (2 / 3 * (8 / 9) ^ M) ≤ (d + d) * (2 / 3 * (δ / (2 * d))) := by gcongr
      _ = 2 / 3 * δ := by field_simp; ring
      _ ≤ δ := by linarith

end

end QCertBench.AGGWTOMO
