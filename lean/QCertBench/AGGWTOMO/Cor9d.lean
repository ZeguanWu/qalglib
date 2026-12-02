import QCertBench.AGGWTOMO.Cor9c

/-!
# AGGWTOMO: Corollary 9 (assembly)

* `median_fail_le`: for `2m + 1` independent samples, if each of finitely many coordinate
  estimators misses its target by more than `r` with probability at most `1/3` in one sample, then
  some coordinate-wise median misses by more than `r` with probability at most
  `|K| (2/3)(8/9)^m` (the source's median step, with a union bound over the coordinates).
* `runDist_*`: the outcome law of a run is a probability distribution.
* `corollary9`: AGGW22 Corollary 9, query statement, with `m = ⌈10 ln(d/δ)⌉` as in the source.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD QCertBench.KPTOMO Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The median of `2m + 1` samples, for several coordinates -/

theorem median_fail_le {A K : Type*} [Fintype A] [DecidableEq A] [Fintype K] {q : A → ℝ}
    (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) (X : K → A → ℝ) (c : K → ℝ) (r : ℝ)
    (hbad : ∀ k, ∑ a ∈ univ.filter (fun a => r < |X k a - c k|), q a ≤ 1 / 3) (m : ℕ) :
    sampleProb q (2 * m + 1)
        {ω | ∃ k, r < |medianValue (fun j => X k (ω j)) - c k|} ≤
      (Fintype.card K : ℝ) * (2 / 3 * (8 / 9) ^ m) := by
  classical
  set Bad : K → Finset A := fun k => univ.filter fun a => r < |X k a - c k| with hBad
  have hsub : {ω : Fin (2 * m + 1) → A | ∃ k, r < |medianValue (fun j => X k (ω j)) - c k|} ⊆
      {ω | ∃ k ∈ (univ : Finset K), ω ∈ {ω : Fin (2 * m + 1) → A |
        ((m + 1 : ℕ) : ℝ) ≤ (countIn (Bad k) ω : ℝ)}} := by
    intro ω hω
    obtain ⟨k, hk⟩ := hω
    refine ⟨k, Finset.mem_univ _, ?_⟩
    simp only [Set.mem_setOf_eq]
    by_contra hlt
    push Not at hlt
    have hcount : countIn (Bad k) ω ≤ m := by
      have : (countIn (Bad k) ω : ℝ) < m + 1 := by exact_mod_cast hlt
      have h' : countIn (Bad k) ω < m + 1 := by exact_mod_cast this
      omega
    have hgood : m + 1 ≤ (univ.filter fun j => |X k (ω j) - c k| ≤ r).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin (2 * m + 1)))) (fun j => |X k (ω j) - c k| ≤ r)
      have hbadEq : (univ.filter fun j => ¬ |X k (ω j) - c k| ≤ r).card = countIn (Bad k) ω := by
        unfold countIn
        congr 1
        ext j
        simp [hBad, not_le]
      rw [hbadEq, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    exact absurd (median_close _ (c k) r hgood) (not_le.2 hk)
  refine (sampleProb_mono hq hsub).trans ((sampleProb_iUnion_le hq univ _).trans ?_)
  calc ∑ k : K, sampleProb q (2 * m + 1)
        {ω : Fin (2 * m + 1) → A | ((m + 1 : ℕ) : ℝ) ≤ (countIn (Bad k) ω : ℝ)}
      ≤ ∑ _k : K, 2 / 3 * ((8 : ℝ) / 9) ^ m :=
        Finset.sum_le_sum fun k _ => majority_tail hq hsum (hbad k) m
    _ = (Fintype.card K : ℝ) * (2 / 3 * (8 / 9) ^ m) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## The outcome law of a run -/

lemma runDist_eq {k : ℕ} (A : RunAlg k) (B : Op k) (z : Qubits A.N) :
    A.dist B z = ‖act (QAlg.eval (fun _ => B) A.prog) (ket 0) z‖ ^ 2 :=
  AA.prob_measProj_refl _ z

lemma runDist_nonneg {k : ℕ} (A : RunAlg k) (B : Op k) (z : Qubits A.N) : 0 ≤ A.dist B z := by
  rw [runDist_eq]
  positivity

lemma eval_mem_of_box {k N : ℕ} {B : Op k} (hB : B ∈ unitaryGroup (Qubits k) ℂ) (P : Prog k N) :
    QAlg.eval (fun _ => B) P ∈ unitaryGroup (Qubits N) ℂ := by
  refine Circuit.eval_mem_unitaryGroup _ ?_ P
  intro j g
  rcases g with V | ⟨_, s⟩
  · exact V.2
  · exact boxSym_mat_mem s hB

lemma runDist_sum {k : ℕ} (A : RunAlg k) {B : Op k} (hB : B ∈ unitaryGroup (Qubits k) ℂ) :
    ∑ z, A.dist B z = 1 := by
  simp_rw [runDist_eq]
  rw [← EuclideanSpace.norm_sq_eq, AA.norm_act_unitary (eval_mem_of_box hB A.prog), norm_ket,
    one_pow]

/-! ## Corollary 9 -/

lemma log_ge_one_of {x : ℝ} (hx : 6 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma log_inv_eps5 : Real.log (1 / eps5) ≤ 12.6 := by
  have h : 1 / eps5 = 2 ^ 18 := by norm_num [eps5]
  rw [h, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  nlinarith

theorem corollary9 : Corollary9 := by
  obtain ⟨C5, hC5, h5⟩ := lemma5
  refine ⟨943 * C5, by positivity, fun d a ε δ hd hε hε1 hδ hδ1 => ?_⟩
  obtain ⟨P, hPq, hPf, hPi, hP⟩ := h5 a (d * gradBits ε) (time9 (gradBits ε)) eps5
    (by norm_num [eps5]) (by norm_num [eps5])
  obtain ⟨hB1, hB2⟩ := gradBits_bounds hε hε1
  have hb4 : 4 ≤ gradBits ε := (gradBits_ge hε hε1).trans' (by norm_num)
  have hdδ : 6 ≤ (d : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlog1 : 1 ≤ Real.log (d / δ) := log_ge_one_of hdδ
  set m := ⌈10 * Real.log (d / δ)⌉₊ with hm
  refine ⟨⟨(1 + (1 + a)) + d * gradBits ε, 2 * m + 1, cor9Run d (gradBits ε) a P⟩,
    fun ω i => medianValue (fun j => 8 * gridVec (sysPart (ω j)) i), ?_, ?_, ?_, ?_, ?_⟩
  · -- the number of queries
    show ((2 * m + 1) * QAlg.queries (cor9Run d (gradBits ε) a P) : ℕ) ≤ (943 * C5) * (1 / ε) *
      Real.log (d / δ)
    rw [queries_cor9Run]
    push_cast
    have hm1 : (m : ℝ) ≤ 10 * Real.log (d / δ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hrun : (2 * (m : ℝ) + 1) ≤ 23 * Real.log (d / δ) := by linarith
    have ht : |time9 (gradBits ε)| ≤ 12 * Real.pi / ε := by
      rw [time9, abs_of_nonneg (by positivity)]
      have : (2 : ℝ) ^ gradBits ε ≤ 48 / ε := hB2.le
      calc 2 * Real.pi * ((2 : ℝ) ^ gradBits ε / 8) ≤ 2 * Real.pi * (48 / ε / 8) := by gcongr
        _ = 12 * Real.pi / ε := by ring
    have hπ : Real.pi < 3.15 := Real.pi_lt_d2
    have hinv : 6 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have hq5 : (QAlg.queries P : ℝ) ≤ C5 * (41 * (1 / ε)) := by
      refine hPq.trans (mul_le_mul_of_nonneg_left ?_ hC5.le)
      have := log_inv_eps5
      have h12 : 12 * Real.pi / ε = 12 * Real.pi * (1 / ε) := by ring
      rw [h12] at ht
      nlinarith
    have hq0 : (0 : ℝ) ≤ QAlg.queries P := Nat.cast_nonneg _
    calc (2 * (m : ℝ) + 1) * (QAlg.queries P : ℝ) ≤ (23 * Real.log (d / δ)) * (C5 * (41 * (1 / ε))) :=
          mul_le_mul hrun hq5 hq0 (by positivity)
      _ = 943 * C5 * (1 / ε) * Real.log (d / δ) := by ring
  · show (2 * m + 1) * Prog.calls .fwd (cor9Run d (gradBits ε) a P) = 0
    rw [calls_cor9Run, hPf, mul_zero]
  · show (2 * m + 1) * Prog.calls .inv (cor9Run d (gradBits ε) a P) = 0
    rw [calls_cor9Run, hPi, mul_zero]
  · intro ω i
    refine abs_medianValue_le _ (by norm_num) fun j => ?_
    have h1 := abs_gridPt_le (regOf (sysPart (ω j)) i)
    have h2 := gridOffset_lt (gradBits ε)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    show 8 * |gridPt (regOf (sysPart (ω j)) i)| ≤ 4
    linarith
  · intro W f g hW hnl
    set A : RunAlg (a + d * gradBits ε) :=
      ⟨(1 + (1 + a)) + d * gradBits ε, 2 * m + 1, cor9Run d (gradBits ε) a P⟩ with hA
    have hq := runDist_nonneg A W
    have hsum := runDist_sum A hW.1
    have hr : 24 / (2 : ℝ) ^ gradBits ε ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hB1
      linarith
    have hsub : {ω : Fin A.t → Qubits A.N | ε < ‖(fun i => medianValue
          (fun j => 8 * gridVec (sysPart (ω j)) i)) - g‖} ⊆
        {ω | ∃ i, 24 / (2 : ℝ) ^ gradBits ε <
          |medianValue (fun j => (fun i z => 8 * gridVec (sysPart z) i) i (ω j)) - g i|} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      by_contra hall
      push Not at hall
      have : ‖(fun i => medianValue (fun j => 8 * gridVec (sysPart (ω j)) i)) - g‖ ≤ ε := by
        refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact (hall i).trans hr
      linarith
    refine (sampleProb_mono hq hsub).trans ?_
    have hbad : ∀ i, ∑ z ∈ univ.filter (fun z : Qubits A.N =>
        24 / (2 : ℝ) ^ gradBits ε < |(fun i z => 8 * gridVec (sysPart z) i) i z - g i|),
          A.dist W z ≤ 1 / 3 := by
      intro i
      have h := run_bad_le hε hε1 hb4 hB2 P hP W f g hW hnl i
      rw [setProb] at h
      convert h using 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [runDist_eq]
    refine (median_fail_le hq hsum _ g _ hbad m).trans ?_
    rw [Fintype.card_fin]
    have hexp := eight_ninths_pow_le (m := m) (Real.log_nonneg (by linarith))
      (Nat.le_ceil (10 * Real.log (d / δ)))
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    calc (d : ℝ) * (2 / 3 * (8 / 9) ^ m) ≤ d * (2 / 3 * (δ / d)) := by gcongr
      _ = 2 / 3 * δ := by field_simp
      _ ≤ δ := by linarith

end

end QCertBench.AGGWTOMO
