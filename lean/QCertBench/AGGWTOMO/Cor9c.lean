import QCertBench.AGGWTOMO.Cor9b
import QCertBench.KPTOMO.Chernoff

/-!
# AGGWTOMO: Corollary 9

* `run_bad_le`: in one run, each coordinate of `8k` misses `g_j` by more than `24/B` with
  probability at most `1/3`.
* `median_close`, `binom_tail`: the median of `2m + 1` values is within `r` of `c` when at least
  `m + 1` of them are; `Pr[at least m + 1 of 2m + 1 runs fail] ≤ (2/3)(8/9)^m` when one run fails
  with probability at most `1/3` (the exponential moment of item `KPTOMO`, with `t = ln 2`; the source
  cites Hoeffding's relative-entropy bound `exp(−D(1/2‖1/3)(2m + 1))`, which gives the same
  conclusion `≤ δ/d` for `m = ⌈10 ln(d/δ)⌉`).
* `corollary9`: AGGW22 Corollary 9, query statement.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD QCertBench.KPTOMO Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ## Constants -/

/-- Lemma 5's precision in Corollary 9: `2^{-18}`, so that `√(2ε₅) ≤ (3 − 2√2)β`. -/
def eps5 : ℝ :=
  (1 / 2) ^ 18

/-- Corollary 9's simulation time `t = 2π B/8`. -/
def time9 (b : ℕ) : ℝ :=
  2 * Real.pi * ((2 : ℝ) ^ b / 8)

lemma sqrt_two_eps5 : Real.sqrt (2 * eps5) ≤ 0.0028 := by
  rw [show (0.0028 : ℝ) = Real.sqrt (0.0028 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num [eps5])

lemma diagonal_real_isHermitian {n : ℕ} (f : Qubits n → ℝ) :
    (Matrix.diagonal fun x => (f x : ℂ)).IsHermitian := by
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  funext x
  simp [Complex.conj_ofReal]

/-! ## One run -/

section OneRun

variable {d a b : ℕ}

/-- The failure event of coordinate `i` in one run: `8k_i` misses `g_i` by more than `24/B`. -/
def badSet (d a b : ℕ) (g : Fin d → ℝ) (i : Fin d) : Finset (Qubits ((1 + (1 + a)) + d * b)) :=
  univ.filter fun z => 24 / (2 : ℝ) ^ b < |8 * gridVec (sysPart z) i - g i|

lemma unit_run {P : Prog (a + d * b) ((1 + (1 + a)) + d * b)} {W : Op (a + d * b)}
    (hW : W ∈ unitaryGroup (Qubits (a + d * b)) ℂ) :
    ‖act (QAlg.eval (fun _ => W) P) (ket 0)‖ = 1 := by
  refine (AA.norm_act_unitary (Circuit.eval_mem_unitaryGroup _ ?_ P) _).trans (norm_ket 0)
  intro k g
  rcases g with V | ⟨_, s⟩
  · exact V.2
  · exact boxSym_mat_mem s hW

lemma setProb_tensor_mem {m n : ℕ} (w : State n) (S : Finset (Qubits n)) :
    setProb (tensor (ket (0 : Qubits m)) w) (univ.filter fun z => sysPart z ∈ S) =
      ∑ y ∈ S, ‖w y‖ ^ 2 := by
  classical
  rw [setProb_tensor_zero (m := m) w (fun y => y ∈ S), Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem run_bad_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 6) (hb4 : 4 ≤ b)
    (hB2 : (2 : ℝ) ^ b < 48 / ε) (P : Prog (a + d * b) ((1 + (1 + a)) + d * b))
    (hP : ∀ (A : Op (d * b)) (W : Op (a + d * b)), IsBlockEncoding 1 a 0 A W → A.IsHermitian →
      IsBlockEncoding 1 (1 + (1 + a)) eps5
        (NormedSpace.exp ((Complex.I * (time9 b : ℂ)) • A)) (QAlg.eval (fun _ => W) P))
    (W : Op (a + d * b)) (f : Qubits (d * b) → ℝ) (g : Fin d → ℝ)
    (hW : IsBlockEncoding 1 a 0 (Matrix.diagonal fun x => (f x : ℂ)) W) (hnl : NearLinear ε f g)
    (i : Fin d) :
    setProb (act (QAlg.eval (fun _ => W) (cor9Run d b a P)) (ket 0)) (badSet d a b g i) ≤
      1 / 3 := by
  classical
  set Φ := act (QAlg.eval (fun _ => W) (cor9Run d b a P)) (ket 0) with hΦ
  set φ := uniformPhase fun x : Qubits (d * b) => (2 : ℝ) ^ b * ((8 : ℝ)⁻¹ • g) ⬝ᵥ gridVec x
    with hφ
  set Φs := tensor (ket (0 : Qubits (1 + (1 + a)))) (act (iqftOp d b) φ) with hΦs
  set Q := embed (Fin.natAddEmb (1 + (1 + a))) (iqftOp d b) with hQ
  have hQu : Q ∈ unitaryGroup (Qubits ((1 + (1 + a)) + d * b)) ℂ :=
    embed_mem_unitaryGroup _ (iqftOp_mem d b)
  have hblk := hP _ W hW (diagonal_real_isHermitian f)
  set M := QAlg.eval (fun _ => W) P with hM
  set u0 := uniformPhase (d := d) (n := b) fun _ => 0 with hu0
  set E := simOp f (time9 b) with hE
  -- the distance to the ideal final state
  have hdist : ‖Φ - Φs‖ ≤ 1 / 16 := by
    have h1 : Φ - Φs = act Q (act M (tensor (ket 0) u0) - tensor (ket 0) φ) := by
      rw [hΦ, run_state, map_sub, hΦs, hQ, act_embed_natAdd]
    rw [h1, AA.norm_act_unitary hQu]
    have hfn := footnote3 (1 + (1 + a)) (d * b) M E eps5 u0 hblk.1 (simOp_mem f _)
      (by rw [norm_sub_rev]
          have := hblk.2.2.2
          rwa [Complex.ofReal_one, one_smul] at this)
      (by norm_num [eps5]) (norm_uniformPhase _)
    have hEu : act E u0 = uniformPhase fun x : Qubits (d * b) => (2 : ℝ) ^ b / 8 * f x := by
      rw [hE, time9, hu0, simOp_uniform]
    have hcl := cor9Closeness_aux hε hB2 f g hnl
    have hcl' : ‖act E u0 - φ‖ ≤ 0.059 := by
      rw [hEu]
      have h8 : 8 * cor9Beta ^ 2 ≤ (0.059 : ℝ) ^ 2 := by norm_num [cor9Beta]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 (hcl.trans h8)
    have htri : ‖act M (tensor (ket 0) u0) - tensor (ket 0) φ‖ ≤
        ‖act M (tensor (ket 0) u0) - tensor (ket 0) (act E u0)‖ +
          ‖tensor (ket (0 : Qubits (1 + (1 + a)))) (act E u0 - φ)‖ := by
      rw [KICKBACK.tensor_sub_right]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_tensor, norm_ket, one_mul] at htri
    have := sqrt_two_eps5
    linarith
  -- the ideal probability
  have hg : ‖(8 : ℝ)⁻¹ • g‖ ≤ 1 / 3 := by
    have := cor9GradBound_aux hε hε1 hb4 W f g hW hnl
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hideal : setProb Φs (badSet d a b g i) ≤ 1 / 4 := by
    set S := univ.filter fun y : Qubits (d * b) =>
        3 / (2 : ℝ) ^ b < |gridVec y i - ((8 : ℝ)⁻¹ • g) i| with hS
    have hset : badSet d a b g i = univ.filter fun z => sysPart z ∈ S := by
      ext z
      simp only [badSet, hS, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
        smul_eq_mul]
      have e : 8 * gridVec (sysPart z) i - g i = 8 * (gridVec (sysPart z) i - 8⁻¹ * g i) := by ring
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      constructor <;> intro h
      · have : 24 / (2 : ℝ) ^ b = 8 * (3 / 2 ^ b) := by ring
        rw [this] at h
        linarith
      · have : 24 / (2 : ℝ) ^ b = 8 * (3 / 2 ^ b) := by ring
        rw [this]
        linarith
    rw [hset, hΦs, setProb_tensor_mem]
    have hr := (idealReadout d b 0 ((8 : ℝ)⁻¹ • g) hg i).2
    simp only [add_zero] at hr
    convert hr using 1
    simp only [eventProb, hS]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [measureProb_eq]
    rfl
  have hper := setProb_perturb Φ Φs (badSet d a b g i) (unit_run hW.1)
    (by rw [hΦs, norm_tensor, norm_ket, one_mul, AA.norm_act_unitary (iqftOp_mem d b),
      norm_uniformPhase])
  have := (abs_le.1 hper).2
  linarith

end OneRun

/-! ## The median of `2m + 1` runs -/

lemma median_close {m : ℕ} (x : Fin (2 * m + 1) → ℝ) (c r : ℝ)
    (h : m + 1 ≤ (univ.filter fun j => |x j - c| ≤ r).card) : |medianValue x - c| ≤ r := by
  classical
  obtain ⟨h1, h2⟩ := medianValue_isMedian (2 * m + 1) x (by omega)
  set med := medianValue x
  set C := univ.filter fun j => |x j - c| ≤ r with hC
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    set A := univ.filter fun j => x j ≤ med with hA
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro j hjA hjC
      have h3 := (Finset.mem_filter.1 hjA).2
      have h4 := (abs_le.1 (Finset.mem_filter.1 hjC).2).1
      linarith
    have := Finset.card_union_of_disjoint hdisj
    have h5 := Finset.card_le_univ (A ∪ C)
    rw [Fintype.card_fin] at h5
    omega
  · by_contra hlt
    push Not at hlt
    set A := univ.filter fun j => med ≤ x j with hA
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro j hjA hjC
      have h3 := (Finset.mem_filter.1 hjA).2
      have h4 := (abs_le.1 (Finset.mem_filter.1 hjC).2).2
      linarith
    have := Finset.card_union_of_disjoint hdisj
    have h5 := Finset.card_le_univ (A ∪ C)
    rw [Fintype.card_fin] at h5
    omega

lemma abs_medianValue_le {t : ℕ} (x : Fin t → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, |x j| ≤ c) :
    |medianValue x| ≤ c := by
  unfold medianValue
  split_ifs
  · exact h _
  · simpa using hc

section Binom

variable {A : Type*} [Fintype A] [DecidableEq A] {q : A → ℝ} (hq : ∀ a, 0 ≤ q a)
  (hsum : ∑ a, q a = 1)
include hq hsum

/-- `Pr[X ≥ k] ≤ e^{−tk}(1 + (e^t − 1)q̄)^N` (Markov on the exponential moment). -/
lemma binom_tail {N : ℕ} {T : Finset A} {qb : ℝ} (hqb : ∑ a ∈ T, q a ≤ qb) (k t : ℝ)
    (ht : 0 ≤ t) :
    sampleProb q N {ω | k ≤ (countIn T ω : ℝ)} ≤
      Real.exp (-(t * k)) * (1 + (Real.exp t - 1) * qb) ^ N := by
  have hmarkov : sampleProb q N {ω | k ≤ (countIn T ω : ℝ)} ≤
      Real.exp (-(t * k)) * ∑ ω : Fin N → A, (∏ j, q (ω j)) * Real.exp (t * countIn T ω) := by
    rw [sampleProb, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have hw := weight_nonneg hq ω
    by_cases h : k ≤ (countIn T ω : ℝ)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | k ≤ (countIn T ω : ℝ)} from h)]
      have : 1 ≤ Real.exp (-(t * k)) * Real.exp (t * countIn T ω) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      nlinarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | k ≤ (countIn T ω : ℝ)} from h)]
      positivity
  refine hmarkov.trans ?_
  rw [mgf_countIn, mgf_base, hsum]
  have het : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
  have hb0 : 0 ≤ 1 + (Real.exp t - 1) * ∑ a ∈ T, q a :=
    add_nonneg zero_le_one (mul_nonneg het (qT_nonneg hq T))
  have hb1 : 1 + (Real.exp t - 1) * ∑ a ∈ T, q a ≤ 1 + (Real.exp t - 1) * qb := by
    have := mul_le_mul_of_nonneg_left hqb het
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb1 N) (Real.exp_pos _).le

/-- With `q(T) ≤ 1/3`: `Pr[at least m + 1 of 2m + 1 samples in T] ≤ (2/3)(8/9)^m`. -/
lemma majority_tail {T : Finset A} (hqb : ∑ a ∈ T, q a ≤ 1 / 3) (m : ℕ) :
    sampleProb q (2 * m + 1) {ω | ((m + 1 : ℕ) : ℝ) ≤ (countIn T ω : ℝ)} ≤
      2 / 3 * (8 / 9) ^ m := by
  refine (binom_tail hq hsum hqb _ (Real.log 2) (Real.log_nonneg (by norm_num))).trans (le_of_eq ?_)
  rw [Real.exp_log (by norm_num)]
  have h1 : Real.exp (-(Real.log 2 * ((m + 1 : ℕ) : ℝ))) = ((1 : ℝ) / 2) ^ (m + 1) := by
    rw [show -(Real.log 2 * ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h1, show (1 + (2 - 1) * (1 / 3) : ℝ) = 4 / 3 by norm_num, pow_succ, pow_succ, pow_mul]
  calc (1 / 2 : ℝ) ^ m * (1 / 2) * ((((4 : ℝ) / 3) ^ 2) ^ m * (4 / 3))
      = ((1 : ℝ) / 2 * (4 / 3) ^ 2) ^ m * (2 / 3) := by rw [mul_pow]; ring
    _ = 2 / 3 * (8 / 9) ^ m := by norm_num; ring

end Binom

lemma log_nine_eighths : (1 : ℝ) / 10 ≤ Real.log (9 / 8) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.add_one_le_exp (-(1 / 10 : ℝ))
  have hpos := Real.exp_pos (1 / 10 : ℝ)
  have hmul : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith

lemma eight_ninths_pow_le {m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hm : 10 * x ≤ m) :
    ((8 : ℝ) / 9) ^ m ≤ Real.exp (-x) := by
  have h1 : ((8 : ℝ) / 9) ^ m = Real.exp (m * Real.log (8 / 9)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h2 : Real.log (8 / 9) = -Real.log (9 / 8) := by
    rw [show (8 : ℝ) / 9 = (9 / 8)⁻¹ by norm_num, Real.log_inv]
  rw [h1, h2, Real.exp_le_exp]
  have := log_nine_eighths
  nlinarith

end

end QCertBench.AGGWTOMO
