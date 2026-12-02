import QCertBench.DYSONSIM.Block

/-!
# DYSONSIM: parameters

* `betaSum`, `rCoef`, `exists_coef`: `COEF` and `COEF'` of (B14), corrected (issue DSIM-3), with `αt` for `t`
  (DSIM-8): `COEF'|0⟩ = (1/√β)∑√(x^k)|k⟩` and `COEF|0⟩ = (1/√β)∑(−i)^k√(x^k)|k⟩`;
* `evolution_mem_unitaryGroup`: for `H` Hermitian on `[0,t]`, the evolution is unitary, as Lemma 14 needs;
* `queryBound`, `qubitBound`: the two `O(·)` of Theorem 3, for `K = correctedK δ`.
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ## `β` -/

/-- `β = ∑_{k≤K} x^k` of (B14). -/
def betaSum (x : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), x ^ k

lemma one_le_betaSum {x : ℝ} (hx : 0 ≤ x) (K : ℕ) : 1 ≤ betaSum x K := by
  rw [betaSum, Finset.sum_range_succ']
  have : 0 ≤ ∑ k ∈ Finset.range K, x ^ (k + 1) := Finset.sum_nonneg fun k _ => by positivity
  simpa using this

lemma betaSum_le_two {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (K : ℕ) : betaSum x K ≤ 2 :=
  (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hx hx2 k).trans (sum_geometric_two_le _)

/-- `√(x^k/β)`. -/
def rCoef (x : ℝ) (K k : ℕ) : ℝ :=
  Real.sqrt (x ^ k / betaSum x K)

lemma rCoef_nonneg (x : ℝ) (K k : ℕ) : 0 ≤ rCoef x K k :=
  Real.sqrt_nonneg _

lemma rCoef_sq {x : ℝ} (hx : 0 ≤ x) (K k : ℕ) : rCoef x K k * rCoef x K k = x ^ k / betaSum x K :=
  Real.mul_self_sqrt (div_nonneg (by positivity) (by linarith [one_le_betaSum hx K]))

/-- The amplitudes of `COEF'|0⟩`. -/
def vP (nc K : ℕ) (x : ℝ) : State (nc + 1) :=
  ∑ k ∈ Finset.range (K + 1), ((rCoef x K k : ℝ) : ℂ) • ket (bLab nc k)

lemma vP_nonneg (nc K : ℕ) (x : ℝ) (z : Qubits (nc + 1)) : ∃ r : ℝ, 0 ≤ r ∧ vP nc K x z = r := by
  refine ⟨∑ k ∈ Finset.range (K + 1), rCoef x K k * (if z = bLab nc k then 1 else 0),
    Finset.sum_nonneg fun k _ => mul_nonneg (rCoef_nonneg _ _ _) (by split_ifs <;> norm_num), ?_⟩
  simp only [vP, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma norm_vP {nc K : ℕ} {x : ℝ} (hx : 0 ≤ x) (hK : K + 1 ≤ 2 ^ nc) : ‖vP nc K x‖ = 1 := by
  have hN : 2 ^ nc ≤ 2 ^ (nc + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hβ : betaSum x K ≠ 0 := by linarith [one_le_betaSum hx K]
  have h : ⟪vP nc K x, vP nc K x⟫_ℂ = 1 := by
    rw [vP, inner_sum]
    have : ∀ k ∈ Finset.range (K + 1),
        ⟪∑ j ∈ Finset.range (K + 1), ((rCoef x K j : ℝ) : ℂ) • ket (bLab nc j),
          ((rCoef x K k : ℝ) : ℂ) • ket (bLab nc k)⟫_ℂ = ((x ^ k / betaSum x K : ℝ) : ℂ) := by
      intro k hk
      rw [sum_inner, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, UNCOMPUTE.inner_ket_ket, if_pos rfl, Complex.conj_ofReal,
          ← rCoef_sq hx]
        push_cast
        ring
      · intro j hj hne
        have hj' := Finset.mem_range.1 hj
        have hk' := Finset.mem_range.1 hk
        rw [inner_smul_left, inner_smul_right, UNCOMPUTE.inner_ket_ket,
          if_neg (fun h => hne (bLab_inj (by omega) (by omega) h))]
        simp
      · intro h
        exact absurd hk h
    rw [Finset.sum_congr rfl this, ← Complex.ofReal_sum, ← Finset.sum_div]
    have h1 : (∑ i ∈ Finset.range (K + 1), x ^ i) / betaSum x K = 1 := div_self hβ
    rw [h1]
    simp
  have h1 : ‖vP nc K x‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
    simp
  have h0 := norm_nonneg (vP nc K x)
  nlinarith

/-- A diagonal on a basis state. -/
lemma act_diagonal_ket {n : ℕ} (f : Qubits n → ℂ) (z : Qubits n) :
    act (Matrix.diagonal f) (ket z) = f z • ket z := by
  ext x
  rw [act_ket]
  simp [Matrix.diagonal_apply, ket_apply]
  by_cases hx : x = z <;> simp [hx]

/-- An entry of an operator, between basis states. -/
lemma ket_entry {n : ℕ} (X : Op n) (z' z : Qubits n) : X z' z = ⟪(ket z' : State n), act X (ket z)⟫_ℂ :=
  entry_eq_inner X z' z

lemma realizable_diag_pos {n : ℕ}
    (hn : 0 < n) (f : Qubits n → ℂ) (hf : ∀ z, ‖f z‖ = 1) :
    Realizable (Matrix.diagonal f) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  exact realizable_diag m f hf

/-- **`COEF'` and `COEF` of (B14), corrected**, from elementary gates. -/
theorem exists_coef {nc K : ℕ} {x : ℝ} (hx : 0 ≤ x) (hK : K + 1 ≤ 2 ^ nc) :
    ∃ X' X : Op (nc + 1), Realizable X' ∧ Realizable X ∧
      act X' (ket 0) = ∑ k ∈ Finset.range (K + 1), ((rCoef x K k : ℝ) : ℂ) • ket (bLab nc k) ∧
      act X (ket 0) =
        ∑ k ∈ Finset.range (K + 1), ((-Complex.I) ^ k * ((rCoef x K k : ℝ) : ℂ)) • ket (bLab nc k) := by
  have hN : 2 ^ nc ≤ 2 ^ (nc + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨X', hX', hact⟩ := exists_prep (nc + 1) (vP nc K x) (vP_nonneg nc K x) (norm_vP hx hK)
  set ph : Qubits (nc + 1) → ℂ := fun z => (-Complex.I) ^ toNat ((decP (nc + 1)).symm z) with hph
  have hunit : ∀ z, ‖ph z‖ = 1 := fun z => by simp [hph]
  have hD : Realizable (Matrix.diagonal ph) := realizable_diag_pos (by omega) ph hunit
  refine ⟨X', Matrix.diagonal ph * X', hX', hD.mul hX', hact, ?_⟩
  rw [AA.act_mul_apply, hact, vP, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hphk : ph (bLab nc k) = (-Complex.I) ^ k := by
    show (-Complex.I) ^ toNat ((decP (nc + 1)).symm (decP (nc + 1) _)) = _
    rw [Equiv.symm_apply_apply, toNat_labelOf, Nat.mod_eq_of_lt (by omega)]
  have hdiag : act (Matrix.diagonal ph) (ket (bLab nc k)) = ph (bLab nc k) • ket (bLab nc k) := by
    ext z
    rw [act_ket]
    simp [Matrix.diagonal_apply, ket_apply]
    by_cases hz : z = bLab nc k <;> simp [hz]
  rw [map_smul, hdiag, hphk, smul_smul, mul_comm]

/-! ## The evolution is unitary -/

/-- `(U†U)' = U†(iH†)U + U†(−iH)U = 0`, for `H` Hermitian on `[0,t]`. -/
theorem evolution_mem_unitaryGroup {s : ℕ} {H : ℝ → Op s} {t : ℝ} (ht : 0 ≤ t)
    (hH : ∀ x ∈ Icc 0 t, (H x).IsHermitian) {U : ℝ → Op s} (hU : DYSONTRUNC.IsEvolutionOn H t U) :
    U t ∈ unitaryGroup (Qubits s) ℂ := by
  obtain ⟨h0, hS⟩ := hU
  have hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun u => star (U u) * U u) 0 (Icc 0 t) u := by
    intro u hu
    have h1 := hS u hu
    have h := (h1.star).fun_mul h1
    convert h using 1
    have hh : (H u)ᴴ = H u := hH u hu
    simp only [DYSONTRUNC.generator, Pi.zero_apply, add_zero]
    rw [star_mul, star_smul, Matrix.star_eq_conjTranspose (H u), hh]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← add_smul]
    simp
  have hc : ContinuousOn (fun u => star (U u) * U u) (Icc 0 t) := fun u hu => (hd u hu).continuousWithinAt
  have hz := constant_of_has_deriv_right_zero hc
    (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
  have h1 : star (U t) * U t = 1 := by
    have : star (U t) * U t = star (U 0) * U 0 := hz t ⟨ht, le_rfl⟩
    rw [this, h0, star_one, one_mul]
  exact Matrix.mem_unitaryGroup_iff'.2 h1

/-! ## The bounds -/

lemma exp_neg_one_div_three_le : Real.exp (-1) / 3 ≤ (2 : ℝ) ^ (1 - Real.exp 1) := by
  have he : Real.exp 1 < 2.72 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have hl : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.exp (-1) / 3 ≤ Real.exp (-2) := by
    have h2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have h4 := Real.exp_pos (-1)
    rw [h2]
    nlinarith
  have h5 : (2 : ℝ) ^ (1 - Real.exp 1) = Real.exp (Real.log 2 * (1 - Real.exp 1)) :=
    Real.rpow_def_of_pos (by norm_num) _
  rw [h5]
  refine h1.trans (Real.exp_le_exp.2 ?_)
  nlinarith

/-- **Theorem 3, item 1, the `O(·)`**, for `K = correctedK δ`. -/
theorem queryBound : QueryBound := by
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  refine ⟨6 * (1 + Real.log 6), by positivity, fun ε hε hε1 => ?_⟩
  set x := Real.log (1 / ε) with hx
  have hx1 : 1 < x := by
    rw [hx, one_div, Real.log_inv]
    have := (Real.log_lt_iff_lt_exp hε).2 hε1
    linarith
  have hδ : stepError ε = ε / 3 := by
    refine min_eq_left (le_trans ?_ exp_neg_one_div_three_le)
    linarith
  have hL : Real.log (2 / stepError ε) = Real.log 6 + x := by
    rw [hδ, hx, ← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
    norm_num
  set L := Real.log 6 + x with hLdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hLx : x ≤ L := by rw [hLdef]; linarith
  have hLx2 : L ≤ (1 + Real.log 6) * x := by
    rw [hLdef]
    nlinarith
  have hratio : x ≤ L / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    nlinarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hden : Real.log x ≤ Real.log (L / Real.log 2) := Real.log_le_log (by linarith) hratio
  have hL0 : 0 < L := by linarith
  set w := 2 * L / Real.log (L / Real.log 2) with hw
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact div_nonneg (by linarith) (by linarith)
  have hK : (order ε : ℝ) ≤ w := by
    have hord : order ε = ⌈-1 + w⌉₊ := by
      rw [order, DYSONTRUNC.correctedK, hL]
    rw [hord]
    by_cases hv : 0 ≤ -1 + w
    · have := Nat.ceil_lt_add_one hv
      linarith
    · have : ⌈-1 + w⌉₊ = 0 := Nat.ceil_eq_zero.2 (by linarith)
      rw [this]
      simpa using hw0
  have hw2 : w ≤ 2 * L / Real.log x :=
    div_le_div_of_nonneg_left (by linarith) hlx hden
  have hw3 : 2 * L / Real.log x ≤ 2 * ((1 + Real.log 6) * x) / Real.log x := by
    gcongr
  push_cast
  calc 3 * (order ε : ℝ) ≤ 3 * (2 * ((1 + Real.log 6) * x) / Real.log x) := by linarith
    _ = 6 * (1 + Real.log 6) * (x / Real.log x) := by ring

/-- `⌈log₂ n⌉ − 1 ≤ log₂ n`. -/
lemma clog_sub_one_le {n : ℕ} (hn : 0 < n) : (Nat.clog 2 n : ℝ) - 1 ≤ Real.logb 2 n := by
  have h0 : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  by_cases h1 : 1 < n
  · have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
    have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have h2 : ((2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ)) ≤ n := by
      have : 2 ^ (Nat.clog 2 n - 1) ≤ n := h.le
      exact_mod_cast this
    have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3
    have h4 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hc]
      simp
    linarith
  · have : n = 1 := by omega
    subst this
    simp [Nat.clog_one_right]

/-- `2⌈log₂(K+1)⌉ ≤ log₂ M + 2` for `K² ≤ M`. -/
lemma two_clog_le {K M : ℕ} (hM : 0 < M) (hK : K ^ 2 ≤ M) :
    2 * (Nat.clog 2 (K + 1) : ℝ) ≤ Real.logb 2 M + 2 := by
  have h0 : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  rcases Nat.eq_zero_or_pos K with h | hpos
  · subst h
    simp [Nat.clog_one_right]
    linarith
  · have h1 : 1 < K + 1 := by omega
    have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
    have hc : 0 < Nat.clog 2 (K + 1) := Nat.clog_pos (by norm_num) (by omega)
    have h2 : 2 ^ (Nat.clog 2 (K + 1) - 1) ≤ K := by
      have : 2 ^ (Nat.clog 2 (K + 1) - 1) < K + 1 := h
      omega
    have h3 : (2 ^ (Nat.clog 2 (K + 1) - 1)) ^ 2 ≤ M := (Nat.pow_le_pow_left h2 2).trans hK
    have h4 : (((2 : ℝ) ^ (Nat.clog 2 (K + 1) - 1 : ℕ)) ^ 2) ≤ M := by exact_mod_cast h3
    have h5 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h5
    have h6 : ((Nat.clog 2 (K + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (K + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub hc]
      simp
    rw [h6] at h5
    push_cast at h5
    linarith

/-- **Theorem 3, item 2, the `O(·)`.** -/
theorem qubitBound : QubitBound := by
  refine ⟨8, by norm_num, fun a M K X hM hK hX => ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  have hle : Real.logb 2 M ≤ Real.logb 2 X :=
    Real.logb_le_logb_of_le (by norm_num) hM' hX
  have h1 := clog_sub_one_le hM
  have h2 := two_clog_le hM hK
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [ancillas]
  push_cast
  linarith

end

end QCertBench.DYSONSIM
