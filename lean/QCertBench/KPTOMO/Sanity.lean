import QCertBench.KPTOMO.Main
import QCertBench.QLSP.Sanity

/-!
# KPTOMO: sanity checks

* **The hypotheses hold together** (`hypotheses_hold`): for every real unit `x` there are a unitary
  `U` with `U|0⟩ = |x⟩` (QLSP's `exists_unitary_ket_zero`) and a QRAM (`someQRAM`).
* **The model is a probability** (`jointProb_univ`, `outProb_le_one`).
* **`d = 1`** (`d_one`): `n = 0`, `x = 1`; all hypotheses hold, and the bound is `0`, as printed.
* **`d = 2`** (`d_two`): `n = 1`, `|x⟩ = |−⟩ = H X|0⟩`; all hypotheses hold, the bound is above `0`,
  and the success set is not everything (`d_two_success_nontrivial`).
* **Basis vectors** (`basis_exact`): for `x = ±|k⟩` the algorithm is exact with probability `1`.
* **Exact `p_i`** (`exact_p`, `exact_p_neg`): if `p_i = x_i²` and the signs are right the output
  is `x`; and a negative `x_i` then never gives the outcome `|0, i⟩`.
* **KPTOMO-1** (`printed_combined_false`): Fact 4.1's printed combined bound fails for one fair coin.
* **R13** (`complex_excluded`): `U|0⟩ = i|0⟩` is not `|x⟩` for any real `x`.
-/

set_option linter.unusedSectionVars false

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix Finset Real

noncomputable section

variable {n : ℕ}

/-! ## A QRAM and a state-preparation unitary exist -/

lemma norm_realState {x : Qubits n → ℝ} (hx : ∑ i, x i ^ 2 = 1) : ‖realState x‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp_rw [realState_apply, norm_real_sq, hx, Real.sqrt_one]

lemma norm_grState {v : Qubits n → ℝ} (hv : GR.IsDist v) : ‖GR.grState v‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp_rw [grState_apply, norm_real_sq]
  rw [sum_congr rfl fun i _ => Real.sq_sqrt (hv.1 i), hv.2, Real.sqrt_one]

/-- A QRAM: for each unit `|v⟩`, a unitary with `|0⟩ ↦ |v⟩`; the identity otherwise. -/
def someQRAM (n : ℕ) : (Qubits n → ℝ) → Op n := fun v =>
  if h : ‖GR.grState v‖ = 1 then Classical.choose (QLSP.exists_unitary_ket_zero h) else 1

lemma someQRAM_isQRAM (n : ℕ) : IsQRAM (someQRAM n) := by
  intro v hv
  have h := norm_grState hv
  simp only [someQRAM, h, ↓reduceDIte]
  exact Classical.choose_spec (QLSP.exists_unitary_ket_zero h)

/-- **The hypotheses of Lemma 4.2 and Theorem 4.3 hold together** for every real unit `x`. -/
theorem hypotheses_hold {x : Qubits n → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    ∃ (U : Op n) (Q : (Qubits n → ℝ) → Op n),
      U ∈ unitaryGroup (Qubits n) ℂ ∧ act U (ket 0) = realState x ∧ IsQRAM Q := by
  obtain ⟨U, hU, h0⟩ := QLSP.exists_unitary_ket_zero (norm_realState hx)
  exact ⟨U, someQRAM n, hU, h0, someQRAM_isQRAM n⟩

/-! ## The model is a probability -/

lemma jointProb_mono (A : TwoStageAlg n) (U : Op n) (Q : (Qubits n → ℝ) → Op n)
    {E F : Set ((Fin A.N → Qubits n) × (Fin A.N → Qubits (1 + n)))} (h : E ⊆ F) :
    jointProb A U Q E ≤ jointProb A U Q F := by
  unfold jointProb
  refine sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg (dist₁_nonneg A U) ω₁)
  exact sampleProb_mono (dist₂_nonneg A U _) fun ω₂ hω => h hω

/-- All the probability mass of the two stages is `1`. -/
theorem jointProb_univ {d : ℕ} {δ : ℝ} {U : Op n} {Q : (Qubits n → ℝ) → Op n}
    {x : Qubits n → ℝ} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hx : act U (ket 0) = realState x)
    (hQ : IsQRAM Q) : jointProb (kpAlg n d δ) U Q Set.univ = 1 := by
  have hN1 : 1 ≤ (kpAlg n d δ).N := one_le_sampleCount d δ
  have h2 : ∀ ω₁ : Fin (kpAlg n d δ).N → Qubits n,
      sampleProb (dist₂ (kpAlg n d δ) U (Q ((kpAlg n d δ).store ω₁))) (kpAlg n d δ).N
        {ω₂ | (ω₁, ω₂) ∈ (Set.univ : Set ((Fin (kpAlg n d δ).N → Qubits n) ×
          (Fin (kpAlg n d δ).N → Qubits (1 + n))))} = 1 := by
    intro ω₁
    have hpd := empirical_isDist hN1 ω₁
    have hsum := sum_dist₂ d δ hU hx (hQ _ hpd).2 hpd.1 hpd.2
    exact sampleProb_univ (N := (kpAlg n d δ).N) hsum
  unfold jointProb
  rw [sum_congr rfl fun ω₁ _ => by rw [h2 ω₁, mul_one]]
  rw [sum_weight, sum_dist₁ d δ hU hx, one_pow]

theorem outProb_le_one {d : ℕ} {δ : ℝ} {U : Op n} {Q : (Qubits n → ℝ) → Op n}
    {x : Qubits n → ℝ} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hx : act U (ket 0) = realState x)
    (hQ : IsQRAM Q) (E : Set (Qubits n → ℝ)) : outProb (kpAlg n d δ) U Q E ≤ 1 :=
  (jointProb_mono _ U Q (Set.subset_univ _)).trans_eq (jointProb_univ hU hx hQ)

/-! ## `d = 1` -/

/-- **`d = 1`**: `n = 0`, `x = 1`, `U = I`. All hypotheses hold; `1/d^{0.83} = 1`, so the bound of
Lemma 4.2 and Theorem 4.3 is `0` (as is the printed `1 − 1/d^{0.83}`). -/
theorem d_one :
    (1 : Op 0) ∈ unitaryGroup (Qubits 0) ℂ ∧ act (1 : Op 0) (ket 0) = realState (fun _ => 1) ∧
      (∀ i : Qubits 0, 1 ≤ toNat i → (fun _ => (1 : ℝ)) i = 0) ∧ IsQRAM (someQRAM 0) ∧
      signFail 1 = 1 := by
  refine ⟨one_mem _, ?_, fun i hi => ?_, someQRAM_isQRAM 0, by simp [signFail]⟩
  · rw [act_one, one_apply_eq_self]
    ext y
    have hy : y = 0 := Subsingleton.elim _ _
    subst hy
    simp [realState_apply, ket_apply]
  · simp [CIRCUIT.toNat] at hi

/-! ## `d = 2` -/

/-- `|−⟩ = (|0⟩ − |1⟩)/√2` as a real vector on one qubit. -/
def minusVec : Qubits 1 → ℝ := fun y => if y = ![0] then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)

lemma qubits1_cases (y : Qubits 1) : y = ![0] ∨ y = ![1] := by
  rw [qubits1_eq y]
  generalize y 0 = a
  fin_cases a <;> simp

/-- **`d = 2`**: `n = 1`, `U = H X`, `U|0⟩ = |−⟩`. All hypotheses hold, and the bound of Theorem 4.3
is above `0`. -/
theorem d_two :
    op1 (hadamardMat * pauliXMat) ∈ unitaryGroup (Qubits 1) ℂ ∧
      act (op1 (hadamardMat * pauliXMat)) (ket 0) = realState minusVec ∧
      (∀ i : Qubits 1, 2 ≤ toNat i → minusVec i = 0) ∧ IsQRAM (someQRAM 1) ∧
      0 < (1 - signFail 2) * (1 - stage1Fail 2) := by
  refine ⟨?_, ?_, fun i hi => ?_, someQRAM_isQRAM 1, ?_⟩
  · apply op1_mem_unitaryGroup
    rw [conjTranspose_mul, hadamardMat_conjTranspose, pauliXMat_conjTranspose, mul_assoc,
      ← mul_assoc pauliXMat, pauliXMat_mul_self, one_mul, hadamardMat_mul_self]
  · have h0 : (ket 0 : State 1) = ket ![0] := by congr 1; funext j; fin_cases j; rfl
    rw [h0, op1_mul, AA.act_mul_apply, act_op1_ket, map_add, map_smul,
      map_smul, act_op1_ket, act_op1_ket]
    ext y
    rcases qubits1_cases y with rfl | rfl <;>
      simp [realState_apply, minusVec, ket_apply, hadamardMat, pauliXMat,
        vec1_zero_ne_one.symm]
  · exfalso
    have := toNat_lt i
    norm_num at this
    omega
  · apply mul_pos
    · have : 1 < (2 : ℝ) ^ (0.83 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      have h : signFail 2 < 1 := by
        rw [signFail]
        push_cast
        rw [div_lt_one (by positivity)]
        exact this
      linarith
    · norm_num [stage1Fail]

/-- The success set of Theorem 4.3 is not everything: for `δ = 1/10`, `−x` is not in it. -/
theorem d_two_success_nontrivial :
    (fun i => -minusVec i) ∉ {y : Qubits 1 → ℝ | (∀ i, 2 ≤ toNat i → y i = 0) ∧
      Real.sqrt (∑ i, (y i - minusVec i) ^ 2) ≤ Real.sqrt 7 * (1 / 10)} := by
  rintro ⟨-, h⟩
  have hs : ∑ i, (-minusVec i - minusVec i) ^ 2 = 4 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hm0 : minusVec ![0] = 1 / Real.sqrt 2 := by simp [minusVec]
    have hm1 : minusVec ![1] = -(1 / Real.sqrt 2) := by simp [minusVec, vec1_zero_ne_one.symm]
    have ha2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2]
    rw [GR.sum_qubits_one, hm0, hm1]
    linear_combination 8 * ha2
  rw [hs, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have h7 : Real.sqrt 7 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ## Exact `p_i` -/

/-- If `p_i = x_i²` for every `i` and the signs are right wherever `x_i ≠ 0`, the output is `x`. -/
theorem exact_p {N : ℕ} (ω₁ : Fin N → Qubits n) (ω₂ : Fin N → Qubits (1 + n))
    (x : Qubits n → ℝ) (hp : ∀ i, empirical ω₁ i = x i ^ 2)
    (hs : ∀ i, x i ≠ 0 → kpSign ω₁ ω₂ i = Real.sign (x i)) : kpEstimate ω₁ ω₂ = x := by
  funext i
  rw [kpEstimate, hp, Real.sqrt_sq_eq_abs]
  by_cases h : x i = 0
  · simp [h]
  · rw [hs i h]
    rcases lt_or_gt_of_ne h with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring

/-- With exact `p_i`, a negative `x_i` never gives the outcome `|0, i⟩`: its probability is
`(x_i + |x_i|)²/4 = 0`, so `n(0, i) = 0` and `σ_i = −1` with probability `1`. -/
theorem exact_p_neg {d : ℕ} {δ : ℝ} {U Q : Op n} {x : Qubits n → ℝ}
    (hx : act U (ket 0) = realState x) (hQ : act Q (ket 0) = GR.grState (fun i => x i ^ 2))
    {i : Qubits n} (hneg : x i < 0) : dist₂ (kpAlg n d δ) U Q (Fin.append ![0] i) = 0 := by
  rw [dist₂_zero d δ hx hQ, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  ring

/-! ## Basis vectors -/

/-- For `x = s|k⟩` with `s = ±1`, Algorithm 4.1 returns `x` with probability `1`. -/
theorem basis_exact {d : ℕ} {δ : ℝ} {U : Op n} {Q : (Qubits n → ℝ) → Op n} (k : Qubits n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hx : act U (ket 0) = realState (fun i => if i = k then s else 0)) (hQ : IsQRAM Q) :
    outProb (kpAlg n d δ) U Q {fun i => if i = k then s else 0} = 1 := by
  set x : Qubits n → ℝ := fun i => if i = k then s else 0 with hxdef
  have hN1 : 1 ≤ (kpAlg n d δ).N := one_le_sampleCount d δ
  have hNr : (0 : ℝ) < (kpAlg n d δ).N := by exact_mod_cast hN1
  obtain ⟨hq, hsum, -⟩ := stage1_facts (d := d) (δ := δ) hU hx
  refine le_antisymm (outProb_le_one hU hx hQ _) ?_
  -- stage 1: every sample is `k`
  set G : Set (Fin (kpAlg n d δ).N → Qubits n) := {ω₁ | ∀ j, ω₁ j = k} with hG
  have hG1 : 1 ≤ sampleProb (dist₁ (kpAlg n d δ) U) (kpAlg n d δ).N G := by
    have h0 := sampleProb_exists_zero (N := (kpAlg n d δ).N) hq hsum (fun a => a ≠ k)
      fun a ha => by rw [dist₁_eq d δ hx]; simp [hxdef, ha]
    have hc : Gᶜ = {ω₁ | ∃ j, ω₁ j ≠ k} := by ext ω; simp [hG]
    have := sampleProb_add_compl hsum (N := (kpAlg n d δ).N) G
    rw [hc, h0] at this
    linarith
  have key := jointProb_ge (kpAlg n d δ) U Q
    {ω | (kpAlg n d δ).output ω.1 ω.2 ∈ ({x} : Set (Qubits n → ℝ))} G zero_le_one hG1 ?_
  · simpa [outProb] using key
  intro ω₁ hω₁
  have hcntk : countIn {k} ω₁ = (kpAlg n d δ).N := by
    unfold countIn
    rw [filter_true_of_mem fun j _ => mem_singleton.mpr (hω₁ j)]
    simp
  have hemp : ∀ i, empirical ω₁ i = if i = k then 1 else 0 := by
    intro i
    unfold empirical
    by_cases h : i = k
    · subst h
      rw [hcntk]
      simp only [ite_true]
      exact div_self hNr.ne'
    · have : countIn {i} ω₁ = 0 := countIn_eq_zero_of_forall fun j hj => by
        rw [mem_singleton] at hj; exact h (hj ▸ hω₁ j)
      rw [this]
      simp [h]
  have hpd := empirical_isDist hN1 ω₁
  obtain ⟨-, hQp⟩ := hQ _ hpd
  have hq2 := dist₂_nonneg (kpAlg n d δ) U (Q (empirical ω₁))
  have hsum2 : ∑ a, dist₂ (kpAlg n d δ) U (Q (empirical ω₁)) a = 1 :=
    sum_dist₂ d δ hU hx hQp hpd.1 hpd.2
  -- stage 2: the outcome `|b, k⟩`, `b = 0` for `s = 1` and `b = 1` for `s = −1`, has probability `1`
  set b : Fin 2 := if s = 1 then 0 else 1 with hb
  have htarget : dist₂ (kpAlg n d δ) U (Q (empirical ω₁)) (Fin.append ![b] k) = 1 := by
    rcases hs with rfl | rfl
    · have hb0 : b = 0 := by simp [hb]
      rw [hb0, dist₂_zero d δ hx hQp, hemp]
      simp [hxdef]
      norm_num
    · have hb1 : b = 1 := by simp [hb]; norm_num
      rw [hb1, dist₂_one d δ hx hQp, hemp]
      simp [hxdef]
      norm_num
  have hother : ∀ a, a ≠ Fin.append ![b] k → dist₂ (kpAlg n d δ) U (Q (empirical ω₁)) a = 0 := by
    intro a ha
    have h1 := add_sum_erase univ (dist₂ (kpAlg n d δ) U (Q (empirical ω₁)))
      (mem_univ (Fin.append ![b] k))
    rw [hsum2, htarget] at h1
    have h2 : dist₂ (kpAlg n d δ) U (Q (empirical ω₁)) a ≤
        ∑ y ∈ univ.erase (Fin.append ![b] k), dist₂ (kpAlg n d δ) U (Q (empirical ω₁)) y :=
      single_le_sum (fun i _ => hq2 i) (mem_erase.mpr ⟨ha, mem_univ a⟩)
    linarith [hq2 a]
  have h0 := sampleProb_exists_zero (N := (kpAlg n d δ).N) hq2 hsum2
    (fun a => a ≠ Fin.append ![b] k) hother
  set G2 : Set (Fin (kpAlg n d δ).N → Qubits (1 + n)) :=
    {ω₂ | ∀ j, ω₂ j = Fin.append ![b] k} with hG2def
  have hG2 : 1 ≤ sampleProb (dist₂ (kpAlg n d δ) U (Q (empirical ω₁))) (kpAlg n d δ).N G2 := by
    have hc : G2ᶜ = {ω₂ | ∃ j, ω₂ j ≠ Fin.append ![b] k} := by ext ω; simp [hG2def]
    have := sampleProb_add_compl hsum2 (N := (kpAlg n d δ).N) G2
    rw [hc, h0] at this
    linarith
  refine hG2.trans (sampleProb_mono hq2 fun ω₂ hω₂ => ?_)
  show kpEstimate ω₁ ω₂ ∈ ({x} : Set (Qubits n → ℝ))
  rw [Set.mem_singleton_iff]
  funext i
  rw [kpEstimate, hemp]
  by_cases hik : i = k
  · subst hik
    have hcnt : countIn {Fin.append ![0] i} ω₂ = if b = 0 then (kpAlg n d δ).N else 0 := by
      split_ifs with hb0
      · unfold countIn
        rw [filter_true_of_mem fun j _ => mem_singleton.mpr (by rw [hω₂ j, hb0])]
        simp
      · refine countIn_eq_zero_of_forall fun j hj => ?_
        rw [mem_singleton, hω₂ j] at hj
        exact hb0 (by simpa using congrFun ((DENSITY.append_inj.mp hj).1) 0)
    simp only [ite_true, Real.sqrt_one, mul_one, kpSign, hemp, hcnt, hxdef]
    rcases hs with rfl | rfl
    · have hb0 : b = 0 := by simp [hb]
      simp only [hb0, ite_true]
      split_ifs with h
      · rfl
      · exfalso; push Not at h; linarith
    · have hb1 : b ≠ 0 := by simp [hb]; norm_num
      simp only [hb1, ite_false, Nat.cast_zero]
      split_ifs with h
      · exfalso; linarith
      · rfl
  · simp [hik, hxdef]

/-! ## KPTOMO-1: the printed combined bound is false -/

/-- One sample of a fair coin, `T = {1}`, `β = 1/2`: `|X − E[X]| = 1/2 ≥ βE[X] = 1/4` always, so
`Pr[|X − E[X]| ≥ βE[X]] = 1`, while the printed bound is `e^{−1/24} < 1`. -/
theorem printed_combined_false :
    sampleProb (fun _ : Fin 2 => (1 / 2 : ℝ)) 1
        {ω | (1 / 2) * ((1 : ℕ) * ∑ _a ∈ ({1} : Finset (Fin 2)), (1 / 2 : ℝ)) ≤
          |(countIn {1} ω : ℝ) - (1 : ℕ) * ∑ _a ∈ ({1} : Finset (Fin 2)), (1 / 2 : ℝ)|} = 1 ∧
      Real.exp (-((1 / 2 : ℝ) ^ 2 * ((1 : ℕ) * ∑ _a ∈ ({1} : Finset (Fin 2)), (1 / 2 : ℝ)) / 3)) < 1 := by
  constructor
  · have hset : {ω : Fin 1 → Fin 2 | (1 / 2) * ((1 : ℕ) * ∑ _a ∈ ({1} : Finset (Fin 2)), (1 / 2 : ℝ)) ≤
          |(countIn {1} ω : ℝ) - (1 : ℕ) * ∑ _a ∈ ({1} : Finset (Fin 2)), (1 / 2 : ℝ)|} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hle := countIn_le ({1} : Finset (Fin 2)) ω
      interval_cases h : countIn ({1} : Finset (Fin 2)) ω <;> norm_num [abs_of_neg, abs_of_pos]
    rw [hset]
    exact sampleProb_univ (by simp)
  · calc Real.exp _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero

/-! ## R13: complex amplitudes are excluded -/

/-- `U = iI` on `0` qubits is unitary and `U|0⟩ = i|0⟩`, which is `|x⟩` for no real `x`; so the
theorem says nothing about it, and every real output is at distance at least `1` from it. -/
theorem complex_excluded :
    (Complex.I • (1 : Op 0)) ∈ unitaryGroup (Qubits 0) ℂ ∧
      (∀ x : Qubits 0 → ℝ, act (Complex.I • (1 : Op 0)) (ket 0) ≠ realState x) ∧
      ∀ y : Qubits 0 → ℝ, 1 ≤ ‖((y 0 : ℝ) : ℂ) - act (Complex.I • (1 : Op 0)) (ket 0) 0‖ := by
  have h0 : act (Complex.I • (1 : Op 0)) (ket 0) 0 = Complex.I := by
    rw [act_smul, act_one]; simp [ket_apply]
  refine ⟨?_, fun x h => ?_, fun y => ?_⟩
  · rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
      Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  · have := congrArg (fun v : State 0 => (v 0).im) h
    simp only at this
    rw [h0, realState_apply] at this
    simp at this
  · rw [h0]
    have : ‖((y 0 : ℝ) : ℂ) - Complex.I‖ ^ 2 = y 0 ^ 2 + 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    nlinarith [sq_nonneg (y 0), norm_nonneg (((y 0 : ℝ) : ℂ) - Complex.I)]

end

end QCertBench.KPTOMO
