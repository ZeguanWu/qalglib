import QCertBench.DYSONTRUNC.Main

/-!
# DYSONTRUNC: sanity checks

Not part of the proof. These check the definitions of `Statement.lean`:
* `discreteB_three_two`: `B_2` for `M = 3`, by hand: the factors are in the printed order.
* `discreteB_const`, `discreteB_big`: `B_k` for constant `H` is `(M choose k) A^k`, and is `0` for
  `k > M`.
* `maxNorm_const`, `avgDeriv_const`, `regular_const`: the parameters of a constant `H`.
* `hypotheses_satisfiable`: for every `ε` in the source's range and every `x ∈ [0, ln 2]`, all
  hypotheses of `Lemma5Corrected` hold together, with `H ≡ x·I` and `t = 1`; `..ShortTime` likewise.
* `avgDeriv_linear`, `regular_linear`: a time-dependent `H(s) = s•A`, with `⟨‖Ḣ‖⟩ = ‖A‖`.
* `printedLemma5_false`: **the printed Lemma 5 is false** (issue DYST-1).
* `isEvolutionOn_constH`, `smallCase_theorem`, `smallCase_direct`: constant `H`, where the evolution
  is exact; the theorem at `H ≡ 1/4`, `t = 1`, `ε = 1/4`, `K = 3`, `M = 9`, and the same case by hand.
-/

namespace QCertBench.DYSONTRUNC

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `B_2` for `M = 3`: `H(t/3)H(0) + H(2t/3)H(0) + H(2t/3)H(t/3)`, the later time on the left. -/
theorem discreteB_three_two (H : ℝ → Matrix ι ι ℂ) (t : ℝ) :
    discreteB H t 3 2 =
      H (1 * t / 3) * H (0 * t / 3) + H (2 * t / 3) * H (0 * t / 3) +
        H (2 * t / 3) * H (1 * t / 3) := by
  have hs : (Finset.range 3).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have h01 : ({0, 1} : Finset ℕ).sort (· ≥ ·) = [1, 0] := by
    rw [show ({0, 1} : Finset ℕ) = insert 1 {0} by decide]
    exact (Finset.sort_insert (r := fun x1 x2 : ℕ => x1 ≥ x2) (a := 1) (s := {0}) (by simp)
      (by simp)).trans (by rw [Finset.sort_singleton])
  have h02 : ({0, 2} : Finset ℕ).sort (· ≥ ·) = [2, 0] := by
    rw [show ({0, 2} : Finset ℕ) = insert 2 {0} by decide]
    exact (Finset.sort_insert (r := fun x1 x2 : ℕ => x1 ≥ x2) (a := 2) (s := {0}) (by simp)
      (by simp)).trans (by rw [Finset.sort_singleton])
  have h12 : ({1, 2} : Finset ℕ).sort (· ≥ ·) = [2, 1] := by
    rw [show ({1, 2} : Finset ℕ) = insert 2 {1} by decide]
    exact (Finset.sort_insert (r := fun x1 x2 : ℕ => x1 ≥ x2) (a := 2) (s := {1}) (by simp)
      (by simp)).trans (by rw [Finset.sort_singleton])
  unfold discreteB
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h01, h02, h12]
  simp [add_assoc]

/-- For constant `H(s) = A`, `B_k = (M choose k) A^k`. -/
theorem discreteB_const (A : Matrix ι ι ℂ) (t : ℝ) (M k : ℕ) :
    discreteB (fun _ => A) t M k = (M.choose k : ℂ) • A ^ k := by
  unfold discreteB
  have h : ∀ s ∈ (Finset.range M).powersetCard k,
      ((s.sort (· ≥ ·)).map fun _ : ℕ => A).prod = A ^ k := by
    intro s hs
    rw [List.map_const', List.prod_replicate, Finset.length_sort, (Finset.mem_powersetCard.1 hs).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_powersetCard, Finset.card_range,
    Nat.cast_smul_eq_nsmul]

/-- For `k > M` there is no tuple and `B_k = 0`. -/
theorem discreteB_big (H : ℝ → Matrix ι ι ℂ) (t : ℝ) {M k : ℕ} (h : M < k) :
    discreteB H t M k = 0 := by
  unfold discreteB
  rw [Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]

theorem maxNorm_const (A : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    maxNorm (fun _ => A) t = ‖A‖ := by
  unfold maxNorm
  have : (fun _ : ℝ => ‖A‖) '' Icc 0 t = {‖A‖} := by
    ext y
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, ⟨le_rfl, ht⟩, rfl⟩
  rw [this, csSup_singleton]

theorem derivWithin_const_eq (A : Matrix ι ι ℂ) (t s : ℝ) :
    derivWithin (fun _ : ℝ => A) (Icc 0 t) s = 0 :=
  congr_fun (derivWithin_const (Icc 0 t) A) s

theorem avgDeriv_const (A : Matrix ι ι ℂ) (t : ℝ) : avgDeriv (fun _ => A) t = 0 := by
  unfold avgDeriv
  simp [derivWithin_const_eq]

theorem regular_const (A : Matrix ι ι ℂ) (t : ℝ) : Regular (fun _ => A) t := by
  refine ⟨differentiableOn_const A, ?_⟩
  simp [derivWithin_const_eq]

/-- `H ≡ x·I` on `[0, 1]`. -/
noncomputable def constH (x : ℝ) : ℝ → Matrix ι ι ℂ := fun _ => (x : ℂ) • 1

/-- All hypotheses of `Lemma5Corrected` hold together, for every `ε` in the source's range and
every `x ∈ [0, ln 2]`. -/
theorem hypotheses_satisfiable [Nonempty ι] {x ε : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ Real.log 2) :
    ∃ M : ℕ, 0 ≤ (1 : ℝ) ∧ Regular (constH (ι := ι) x) 1 ∧
      maxNorm (constH (ι := ι) x) 1 * 1 ≤ Real.log 2 ∧
      MBound (constH (ι := ι) x) 1 ε (correctedK ε) M := by
  refine ⟨⌈max (16 * (1 : ℝ) ^ 2 / ε * (avgDeriv (constH (ι := ι) x) 1 +
    maxNorm (constH (ι := ι) x) 1 ^ 2)) ((correctedK ε : ℝ) ^ 2)⌉₊, zero_le_one,
    regular_const _ _, ?_, Nat.le_ceil _⟩
  unfold constH
  rw [maxNorm_const _ zero_le_one, norm_smul, norm_one]
  simpa [abs_of_nonneg hx] using hx2

/-- All hypotheses of `Lemma5ShortTime` hold together, for every `x` with `x e ≤ 1`. -/
theorem hypotheses_satisfiable_shortTime [Nonempty ι] {x ε : ℝ} (hx : 0 ≤ x)
    (hx2 : x * Real.exp 1 ≤ 1) :
    ∃ M : ℕ, 0 ≤ (1 : ℝ) ∧ Regular (constH (ι := ι) x) 1 ∧
      maxNorm (constH (ι := ι) x) 1 * 1 * Real.exp 1 ≤ 1 ∧
      MBound (constH (ι := ι) x) 1 ε (printedK ε) M := by
  refine ⟨⌈max (16 * (1 : ℝ) ^ 2 / ε * (avgDeriv (constH (ι := ι) x) 1 +
    maxNorm (constH (ι := ι) x) 1 ^ 2)) ((printedK ε : ℝ) ^ 2)⌉₊, zero_le_one,
    regular_const _ _, ?_, Nat.le_ceil _⟩
  unfold constH
  rw [maxNorm_const _ zero_le_one, norm_smul, norm_one]
  simpa [abs_of_nonneg hx] using hx2

/-- A time-dependent example: `H(s) = s•A` has derivative `A` on `[0, t]`. -/
theorem derivWithin_linear (A : Matrix ι ι ℂ) {t s : ℝ} (ht : 0 < t) (hs : s ∈ Icc 0 t) :
    derivWithin (fun s : ℝ => s • A) (Icc 0 t) s = A := by
  have hd : HasDerivAt (fun s : ℝ => s • A) A s := by
    simpa using (hasDerivAt_id s).smul_const A
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht s hs)

theorem regular_linear (A : Matrix ι ι ℂ) {t : ℝ} (ht : 0 < t) :
    Regular (fun s : ℝ => s • A) t := by
  refine ⟨fun s _ => (differentiableAt_id.smul_const A).differentiableWithinAt, ?_⟩
  refine (intervalIntegrable_const (c := ‖A‖)).congr_uIoo fun s hs => ?_
  rw [uIoo_of_le ht.le] at hs
  simp only [derivWithin_linear A ht (Ioo_subset_Icc_self hs)]

/-- For `H(s) = s•A`, `⟨‖Ḣ‖⟩ = ‖A‖`. -/
theorem avgDeriv_linear (A : Matrix ι ι ℂ) {t : ℝ} (ht : 0 < t) :
    avgDeriv (fun s : ℝ => s • A) t = ‖A‖ := by
  unfold avgDeriv
  have h : ∫ s in (0 : ℝ)..t, ‖derivWithin (fun s : ℝ => s • A) (Icc 0 t) s‖ =
      ∫ _s in (0 : ℝ)..t, ‖A‖ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.le] at hs
    simp only [derivWithin_linear A ht hs]
  rw [h, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  simp

/-! ### The printed Lemma 5 is false (issue DYST-1) -/

/-- LW18 Lemma 5 exactly as printed: `max_s ‖H(s)‖ t ≤ ln 2` with the printed `K`. -/
def PrintedLemma5 (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : ℝ → Matrix ι ι ℂ) (t ε : ℝ) (K M : ℕ),
    0 ≤ t → Regular H t → 0 < ε → ε ≤ (2 : ℝ) ^ (1 - Real.exp 1) →
    maxNorm H t * t ≤ Real.log 2 → K = printedK ε → MBound H t ε K M →
    ∀ U : ℝ → Matrix ι ι ℂ, IsEvolutionOn H t U → ‖U t - truncatedSeries H t M K‖ ≤ ε

set_option exponentiation.threshold 2000 in
theorem printedK_counterexample : printedK (11 / 100000) = 5 := by
  have hlog2l := Real.log_two_gt_d9
  have hlog2u := Real.log_two_lt_d9
  have hval : (2 : ℝ) / (11 / 100000) = 200000 / 11 := by norm_num
  have hpos : (0 : ℝ) < 200000 / 11 := by norm_num
  set L := Real.log (200000 / 11) with hL
  have hL1 : (9.8 : ℝ) ≤ L := by
    have h : (1414 : ℝ) * Real.log 2 ≤ 100 * L := by
      have h1 : Real.log ((2 : ℝ) ^ 1414) ≤ Real.log (((200000 : ℝ) / 11) ^ 100) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      exact h1
    linarith
  have hL2 : L ≤ (9.83 : ℝ) := by
    have h : 100 * L ≤ (1418 : ℝ) * Real.log 2 := by
      have h1 : Real.log (((200000 : ℝ) / 11) ^ 100) ≤ Real.log ((2 : ℝ) ^ 1418) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      exact h1
    linarith
  have hlL1 : (2.28 : ℝ) ≤ Real.log L := by
    have h : (329 : ℝ) * Real.log 2 ≤ 100 * Real.log L := by
      have h1 : Real.log ((2 : ℝ) ^ 329) ≤ Real.log (L ^ 100) := by
        refine Real.log_le_log (by norm_num) ?_
        calc (2 : ℝ) ^ 329 ≤ (9.8 : ℝ) ^ 100 := by norm_num
          _ ≤ L ^ 100 := pow_le_pow_left₀ (by norm_num) hL1 _
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      exact h1
    linarith
  have hlL2 : Real.log L ≤ (2.78 : ℝ) := by
    have h : Real.log L ≤ Real.log ((2 : ℝ) ^ 4) :=
      Real.log_le_log (by linarith) (by norm_num; linarith)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  unfold printedK
  rw [hval, ← hL, Nat.ceil_eq_iff (by norm_num)]
  have hden : 0 < Real.log L + 1 := by linarith
  constructor
  · have : (5 : ℝ) < 2 * L / (Real.log L + 1) := by
      rw [lt_div_iff₀ hden]; linarith
    norm_num
    linarith
  · have : 2 * L / (Real.log L + 1) ≤ 6 := by
      rw [div_le_iff₀ hden]; linarith
    norm_num
    linarith

theorem negI_sq (a : ℝ) : (-Complex.I * (a : ℂ)) ^ 2 = ((-a ^ 2 : ℝ) : ℂ) := by
  rw [mul_pow, neg_sq, Complex.I_sq]
  push_cast
  ring

theorem negI_even (a : ℝ) (n : ℕ) :
    (-Complex.I * (a : ℂ)) ^ (2 * n) = (((-a ^ 2) ^ n : ℝ) : ℂ) := by
  rw [pow_mul, negI_sq]
  push_cast
  rfl

theorem negI_odd (a : ℝ) (n : ℕ) :
    (-Complex.I * (a : ℂ)) ^ (2 * n + 1) = -Complex.I * (((-a ^ 2) ^ n * a : ℝ) : ℂ) := by
  rw [pow_succ, negI_even]
  push_cast
  ring

theorem re_even (a r : ℝ) (n k : ℕ) (hk : k = 2 * n) :
    ((-Complex.I * (a : ℂ)) ^ k * (r : ℂ)).re = (-a ^ 2) ^ n * r := by
  subst hk
  rw [negI_even, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem re_odd (a r : ℝ) (n k : ℕ) (hk : k = 2 * n + 1) :
    ((-Complex.I * (a : ℂ)) ^ k * (r : ℂ)).re = 0 := by
  subst hk
  rw [negI_odd, mul_assoc, ← Complex.ofReal_mul]
  have h : ∀ R : ℝ, (-Complex.I * (R : ℂ)).re = 0 := fun R => by simp
  exact h _

/-- The real part of `e^{−ix}` minus the truncated series, for `H ≡ x`, `t = 1`, `M = 10⁵`. -/
theorem counterexample_re {x : ℝ} (h1 : (0.69 : ℝ) ≤ x) (h2 : x ≤ 0.7) (c2 c4 : ℝ)
    (hc2 : c2 = 99999 / 200000) (hc4 : (1 : ℝ) / 24 - c4 ≤ 3e-6)
    (w : ℝ) (hw : |w - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ x ^ 8 * (9 / 322560)) :
    w - (1 - c2 * x ^ 2 + c4 * x ^ 4) < -(11 / 100000) := by
  have h6 : (0.69 : ℝ) ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  have h8 : x ^ 8 ≤ (0.7 : ℝ) ^ 8 := pow_le_pow_left₀ (by linarith) h2 8
  have h4 : x ^ 4 ≤ (0.7 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) h2 4
  have h40 : 0 ≤ x ^ 4 := by positivity
  have h20 : 0 ≤ x ^ 2 := by positivity
  have hprod : (1 / 24 - c4) * x ^ 4 ≤ 3e-6 * (0.7 : ℝ) ^ 4 :=
    mul_le_mul hc4 h4 h40 (by norm_num)
  have hw' := (abs_le.1 hw).2
  subst hc2
  norm_num at h6 h8 h4 hprod ⊢
  nlinarith

/-- **The printed Lemma 5 is false.** For `H(s) ≡ ln 2` on `ℂ^{1×1}`, `t = 1`, `ε = 1.1·10⁻⁴`,
`K = 5` and `M = 10⁵`, every hypothesis holds and the error exceeds `ε`. -/
theorem printedLemma5_false : ¬ PrintedLemma5 (Fin 1) := by
  intro hp
  have hlog2l := Real.log_two_gt_d9
  have hlog2u := Real.log_two_lt_d9
  set x := Real.log 2 with hx
  have hx1 : (0.69 : ℝ) ≤ x := by linarith
  have hx2 : x ≤ 0.7 := by linarith
  have hx0 : 0 ≤ x := by linarith
  let H : ℝ → Matrix (Fin 1) (Fin 1) ℂ := constH x
  let U : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun s => Complex.exp (-Complex.I * ((x * s : ℝ) : ℂ)) • 1
  have hmax : maxNorm H 1 = x := by
    change maxNorm (fun _ => ((x : ℂ) • 1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 = x
    rw [maxNorm_const _ zero_le_one, norm_smul, norm_one]
    simp [abs_of_nonneg hx0]
  have havg : avgDeriv H 1 = 0 := avgDeriv_const _ _
  have hU : IsEvolutionOn H 1 U := by
    refine ⟨by simp [U], fun s _ => ?_⟩
    have hin : HasDerivAt (fun s : ℝ => -Complex.I * ((x * s : ℝ) : ℂ)) (-Complex.I * (x : ℂ)) s := by
      have h0 : HasDerivAt (fun s : ℝ => ((x * s : ℝ) : ℂ)) (x : ℂ) s := by
        have := ((hasDerivAt_id s).const_mul x).ofReal_comp
        simpa using this
      exact h0.const_mul _
    have hexp := hin.cexp
    have hd := hexp.smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    simp only [generator, H, constH, Pi.zero_apply, add_zero, U]
    simp only [mul_smul_comm, mul_one, smul_smul]
  have hle := hp H 1 (11 / 100000) 5 100000 zero_le_one (regular_const _ _) (by norm_num)
    (by
      have he := Real.exp_one_lt_d9
      calc (11 / 100000 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg (by norm_num)]
            norm_num
        _ ≤ (2 : ℝ) ^ (1 - Real.exp 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    (by rw [hmax]; linarith) printedK_counterexample.symm
    (by
      unfold MBound
      rw [hmax, havg]
      refine max_le ?_ (by norm_num)
      have : x ^ 2 ≤ (0.7 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx2 2
      norm_num at this ⊢
      nlinarith)
    U hU
  set a : ℝ := (1 : ℝ) / ((100000 : ℕ) : ℝ) with ha
  have ha' : a = 1 / 100000 := by rw [ha]; norm_num
  let C : ℕ → ℝ := fun k => ((Nat.choose 100000 k : ℕ) : ℝ) * x ^ k
  let z : ℂ := ∑ k ∈ Finset.range 6, (-Complex.I * (a : ℂ)) ^ k * ((C k : ℝ) : ℂ)
  have htr : truncatedSeries H 1 100000 5 = z • 1 := by
    unfold truncatedSeries
    simp only [z]
    have hac : (1 : ℝ) / ((100000 : ℕ) : ℝ) = a := rfl
    rw [hac]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hB : discreteB H 1 100000 k =
        ((Nat.choose 100000 k : ℕ) : ℂ) • (((x : ℂ) • 1) ^ k : Matrix (Fin 1) (Fin 1) ℂ) :=
      discreteB_const _ _ _ _
    rw [hB, smul_pow, one_pow, smul_smul, smul_smul]
    congr 1
    simp only [C]
    push_cast
    ring
  have hU1 : U 1 = Complex.exp (-Complex.I * (x : ℂ)) • 1 := by simp [U]
  have hdiff : U 1 - truncatedSeries H 1 100000 5 =
      (Complex.exp (-Complex.I * (x : ℂ)) - z) • 1 := by
    rw [hU1, htr, sub_smul]
  rw [hdiff, norm_smul, norm_one, mul_one] at hle
  -- the exponential, through `Complex.exp_bound`
  have hy : ‖-Complex.I * (x : ℂ)‖ = x := by simp [abs_of_nonneg hx0]
  have hb := Complex.exp_bound (x := -Complex.I * (x : ℂ)) (by rw [hy]; linarith) (n := 8)
    (by norm_num)
  rw [hy] at hb
  have hbRe : |(Complex.exp (-Complex.I * (x : ℂ))).re -
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ x ^ 8 * (9 / 322560) := by
    have hre : ((Complex.exp (-Complex.I * (x : ℂ))) -
        ∑ m ∈ Finset.range 8, (-Complex.I * (x : ℂ)) ^ m / (m.factorial : ℂ)).re =
        (Complex.exp (-Complex.I * (x : ℂ))).re -
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
      rw [Complex.sub_re]
      congr 1
      have hterm : ∀ m : ℕ, (-Complex.I * (x : ℂ)) ^ m / (m.factorial : ℂ) =
          (-Complex.I * (x : ℂ)) ^ m * (((1 / (m.factorial : ℝ) : ℝ)) : ℂ) := by
        intro m
        push_cast
        rw [div_eq_mul_inv, one_div]
      simp only [hterm, Finset.sum_range_succ, Finset.sum_range_zero, Complex.add_re, zero_add]
      rw [re_even x _ 0 0 rfl, re_odd x _ 0 1 rfl, re_even x _ 1 2 rfl, re_odd x _ 1 3 rfl,
        re_even x _ 2 4 rfl, re_odd x _ 2 5 rfl, re_even x _ 3 6 rfl, re_odd x _ 3 7 rfl]
      norm_num [Nat.factorial]
      ring
    rw [← hre]
    refine (Complex.abs_re_le_norm _).trans (hb.trans (le_of_eq ?_))
    norm_num [Nat.factorial]
  -- the truncated series
  have hc2 : ((Nat.choose 100000 2 : ℕ) : ℝ) = 4999950000 := by
    norm_num [Nat.choose_two_right]
  have hc4 : ((Nat.choose 100000 4 : ℕ) : ℝ) = 4166416671249975000 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have hzRe : z.re = 1 - (99999 / 200000) * x ^ 2 + (a ^ 4 * 4166416671249975000) * x ^ 4 := by
    simp only [z, Finset.sum_range_succ, Finset.sum_range_zero, Complex.add_re, zero_add]
    rw [re_even a _ 0 0 rfl, re_odd a _ 0 1 rfl, re_even a _ 1 2 rfl, re_odd a _ 1 3 rfl,
      re_even a _ 2 4 rfl, re_odd a _ 2 5 rfl]
    simp only [C]
    rw [hc2, hc4, Nat.choose_zero_right, ha']
    norm_num
    ring
  have hlt := counterexample_re hx1 hx2 (99999 / 200000) (a ^ 4 * 4166416671249975000) rfl
    (by rw [ha']; norm_num) _ hbRe
  have hre := Complex.abs_re_le_norm (Complex.exp (-Complex.I * (x : ℂ)) - z)
  rw [Complex.sub_re, hzRe] at hre
  have := (abs_le.1 (hre.trans hle)).1
  linarith

/-! ### Cross-check at a small case: constant `H` -/

/-- For constant `H ≡ x·I` the evolution is exact: `U(s) = e^{−ixs} I`. -/
theorem isEvolutionOn_constH (x t : ℝ) :
    IsEvolutionOn (constH (ι := ι) x) t
      (fun s => Complex.exp (-Complex.I * ((x * s : ℝ) : ℂ)) • 1) := by
  refine ⟨by simp, fun s _ => ?_⟩
  have hin : HasDerivAt (fun s : ℝ => -Complex.I * ((x * s : ℝ) : ℂ)) (-Complex.I * (x : ℂ)) s := by
    have h0 : HasDerivAt (fun s : ℝ => ((x * s : ℝ) : ℂ)) (x : ℂ) s := by
      have := ((hasDerivAt_id s).const_mul x).ofReal_comp
      simpa using this
    exact h0.const_mul _
  have hd := hin.cexp.smul_const (1 : Matrix ι ι ℂ)
  refine (hd.congr_deriv ?_).hasDerivWithinAt
  simp only [generator, constH, Pi.zero_apply, add_zero]
  simp only [mul_smul_comm, mul_one, smul_smul]

theorem correctedK_quarter : correctedK (1 / 4) = 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log (2 / (1 / 4)) = 3 * Real.log 2 := by
    rw [show (2 : ℝ) / (1 / 4) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have ha : 3 * Real.log 2 / Real.log 2 = 3 := by field_simp
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : 3 * Real.log 3 < 6 * Real.log 2 := by
    have h := Real.log_lt_log (x := (3 : ℝ) ^ 3) (y := (2 : ℝ) ^ 6) (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have h2 : 6 * Real.log 2 ≤ 4 * Real.log 3 := by
    have h := Real.log_le_log (x := (2 : ℝ) ^ 6) (y := (3 : ℝ) ^ 4) (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  unfold correctedK
  rw [hL, ha, Nat.ceil_eq_iff (by norm_num)]
  constructor
  · have : (3 : ℝ) < 2 * (3 * Real.log 2) / Real.log 3 := by
      rw [lt_div_iff₀ hlog3]; linarith
    norm_num
    linarith
  · have : 2 * (3 * Real.log 2) / Real.log 3 ≤ 4 := by
      rw [div_le_iff₀ hlog3]; linarith
    norm_num
    linarith

/-- **The theorem at a small case:** `H ≡ 1/4` on `ℂ^{1×1}`, `t = 1`, `ε = 1/4`, `K = 3`, `M = 9`. The
hypotheses hold, and the theorem bounds `‖e^{−i/4} − ∑_{k≤3} (−i/9)^k (9 choose k) 4^{−k}‖` by `1/4`. -/
theorem smallCase_theorem :
    ‖Complex.exp (-Complex.I * (((1 / 4 : ℝ) * 1 : ℝ) : ℂ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) - truncatedSeries (constH (1 / 4)) 1 9 3‖ ≤ 1 / 4 := by
  have hlog2l := Real.log_two_gt_d9
  have hmax : maxNorm (constH (ι := Fin 1) (1 / 4)) 1 = 1 / 4 := by
    unfold constH
    rw [maxNorm_const _ zero_le_one, norm_smul, norm_one]
    norm_num
  have h := lemma5Corrected (ι := Fin 1) (constH (1 / 4)) 1 (1 / 4) 3 9 zero_le_one
    (regular_const _ _) (by norm_num)
    (by
      have he := Real.exp_one_lt_d9
      calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg (by norm_num)]
            norm_num
        _ ≤ (2 : ℝ) ^ (1 - Real.exp 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    (by rw [hmax]; linarith) correctedK_quarter.symm
    (by
      unfold MBound
      rw [hmax]
      have havg : avgDeriv (constH (ι := Fin 1) (1 / 4)) 1 = 0 := avgDeriv_const _ _
      rw [havg]
      norm_num)
    _ (isEvolutionOn_constH (1 / 4) 1)
  exact h

/-- **The same case by hand**, from the truncated Taylor series of the exponential: the real part of
the error is at most `1/100` (its value is about `−0.0033`), consistent with the theorem's `1/4`. -/
theorem smallCase_direct :
    |(Complex.exp (-Complex.I * ((1 / 4 : ℝ) : ℂ)) -
      ∑ k ∈ Finset.range 4, (-Complex.I * ((((1 : ℝ) / ((9 : ℕ) : ℝ) : ℝ)) : ℂ)) ^ k *
        ((((Nat.choose 9 k : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k : ℝ) : ℂ)).re| ≤ 1 / 100 := by
  have hy : ‖-Complex.I * ((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by simp
  have hb := Complex.exp_bound (x := -Complex.I * ((1 / 4 : ℝ) : ℂ)) (by rw [hy]; norm_num) (n := 4)
    (by norm_num)
  rw [hy] at hb
  have hbRe : |(Complex.exp (-Complex.I * ((1 / 4 : ℝ) : ℂ))).re - (1 - 1 / 32)| ≤ 1 / 1000 := by
    have hre : ((Complex.exp (-Complex.I * ((1 / 4 : ℝ) : ℂ))) -
        ∑ m ∈ Finset.range 4, (-Complex.I * ((1 / 4 : ℝ) : ℂ)) ^ m / (m.factorial : ℂ)).re =
        (Complex.exp (-Complex.I * ((1 / 4 : ℝ) : ℂ))).re - (1 - 1 / 32) := by
      rw [Complex.sub_re]
      congr 1
      have hterm : ∀ m : ℕ, (-Complex.I * ((1 / 4 : ℝ) : ℂ)) ^ m / (m.factorial : ℂ) =
          (-Complex.I * ((1 / 4 : ℝ) : ℂ)) ^ m * (((1 / (m.factorial : ℝ) : ℝ)) : ℂ) := by
        intro m
        rw [div_eq_mul_inv]
        congr 1
        push_cast
        rw [one_div]
      simp only [hterm, Finset.sum_range_succ, Finset.sum_range_zero, Complex.add_re, zero_add]
      rw [re_even _ _ 0 0 rfl, re_odd _ _ 0 1 rfl, re_even _ _ 1 2 rfl, re_odd _ _ 1 3 rfl]
      norm_num [Nat.factorial]
    rw [← hre]
    refine (Complex.abs_re_le_norm _).trans (hb.trans ?_)
    norm_num [Nat.factorial]
  have hzRe : (∑ k ∈ Finset.range 4, (-Complex.I * ((((1 : ℝ) / ((9 : ℕ) : ℝ) : ℝ)) : ℂ)) ^ k *
      ((((Nat.choose 9 k : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k : ℝ) : ℂ)).re = 1 - 1 / 36 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Complex.add_re, zero_add]
    rw [re_even _ _ 0 0 rfl, re_odd _ _ 0 1 rfl, re_even _ _ 1 2 rfl, re_odd _ _ 1 3 rfl]
    have h2 : Nat.choose 9 2 = 36 := by decide
    rw [h2, Nat.choose_zero_right]
    norm_num
  rw [Complex.sub_re, hzRe]
  have := abs_le.1 hbRe
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

end QCertBench.DYSONTRUNC
