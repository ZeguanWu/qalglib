import QAlgLib.TANPROD.Statement
import QAlgLib.BOOLORCL.Rev
import QAlgLib.CTMODEL.Ancilla
import QAlgLib.EXACTUNIV.Fib

/-!
# TANPROD: sanity checks

The definitions of `QAlgLib.TANPROD.Statement` mean what the source prints, the hypotheses of the
claims hold together in every parameter range, and the conclusions are not trivial.

* **Lemma 2.2's objects.** `monomial_eq`: `x₁^{a₁} ⋯ x_n^{a_n}` is the AND of the `x_i` with
  `a_i = 1`. `act_toffoli_ket`: `toffoli w` XORs `y_{w 0} y_{w 1}` into the wire `w 2`.
  `card_two_le_wt`: there are exactly `2ⁿ − n − 1` bitstrings of weight at least `2`, so the orderings
  `e` of `MonomialsAtZero` exist for every `n` (`exists_ordering`).
* **`mcOne t V` is the printed operator.** `act_mcOne_ket`: it maps `|x⟩ ⊗ |y_t⟩` to
  `|x⟩ ⊗ V_x |y_t⟩`. `mcOne_mem_unitaryGroup`: it is unitary when every `V_x` is.
* **Hypotheses.** `tanLemma41_hyps`: for all `m ≥ 1` and `1 ≤ k < n` there are targets `h_i` and
  matrices `R_{i,x} ∈ SU(2)` as Lemma 4.1 asks, with `U₁ ⋯ U_m = −I`. Then `Ũ = I` is at distance `2`
  (`norm_neg_one_sub_one`), so the global phase counts and the conclusion is not trivial.
* **The bound.** `tanBound_le_printed`: for `0 < ε ≤ m/2` the bound is at most twice the printed one,
  `2^{n/2} √(m log₂(m/ε)) + 2^k m log₂(m/ε)`.
* **The block's form.** `epsApprox_of_norm_le` and `tanLemma41_blockForm`: the conclusion gives item
  `CTMODEL`'s `EpsApprox U ε ℓ M`, the form block `tanprod` (b) states for `0 < ε < 1`.
-/

namespace QAlgLib.TANPROD

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-! ## Lemma 2.2's objects -/

open scoped Fin.CommRing in
/-- **The monomial is the AND** of the bits `x_i` with `a_i = 1`. -/
theorem monomial_eq (a x : Qubits n) :
    monomial a x = if ∀ i, a i = 1 → x i = 1 then 1 else 0 := by
  unfold monomial
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ => ?_
    rcases BOOLORCL.fin2_cases (a i) with ha | ha
    · rw [ha]
      exact pow_zero _
    · rw [h i ha]
      exact one_pow _
  · simp only [not_forall] at h
    obtain ⟨i, ha, hx⟩ := h
    have hx0 : x i = 0 := (BOOLORCL.fin2_cases (x i)).resolve_right hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ha, hx0]
    rfl

/-- **`toffoli w`** XORs the AND of the wires `w 0` and `w 1` into the wire `w 2`. -/
theorem act_toffoli_ket {N : ℕ} (w : Fin 3 ↪ Fin N) (y : Qubits N) :
    act (toffoli w) (ket y) =
      ket (Function.update y (w 2) (y (w 2) + y (w 0) * y (w 1))) := by
  have h01 : w 0 ≠ w 1 := w.injective.ne (by decide)
  have h02 : w 0 ≠ w 2 := w.injective.ne (by decide)
  have h12 : w 1 ≠ w 2 := w.injective.ne (by decide)
  have hw : w = ⟨![w 0, w 1, w 2], ARITH.injective_vec3 h01 h02 h12⟩ := by
    ext i
    fin_cases i <;> rfl
  have h := (toffoliExact_claim N (w 0) (w 1) (w 2) h01 h02 h12).1
  have e : toffoli w = progOp (ctToffoli (w 0) (w 1) (w 2)) := by
    rw [h, toffoli]
    congr 1
  rw [e]
  exact BOOLORCL.actsBy_ctToffoli h01 h02 h12 y

/-- Bitstrings and their supports. -/
def suppEquiv (n : ℕ) : Qubits n ≃ Finset (Fin n) where
  toFun a := Finset.univ.filter fun i => a i = 1
  invFun S i := if i ∈ S then 1 else 0
  left_inv a := by
    funext i
    rcases BOOLORCL.fin2_cases (a i) with h | h <;> simp [h]
  right_inv S := by
    ext i
    simp

lemma wt_eq_card (a : Qubits n) : wt a = (suppEquiv n a).card :=
  rfl

/-- **There are `2ⁿ − n − 1` bitstrings of weight at least `2`.** -/
theorem card_two_le_wt (n : ℕ) : Fintype.card {a : Qubits n // 2 ≤ wt a} = 2 ^ n - n - 1 := by
  have e : Fintype.card {a : Qubits n // 2 ≤ wt a} =
      (Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr ((suppEquiv n).subtypeEquiv fun a => Iff.rfl)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
    (fun S => 2 ≤ S.card)
  have hsmall : (Finset.univ.filter fun S : Finset (Fin n) => ¬ 2 ≤ S.card) =
      Finset.powersetCard 0 Finset.univ ∪ Finset.powersetCard 1 Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    omega
  have hcard : (Finset.univ.filter fun S : Finset (Fin n) => ¬ 2 ≤ S.card).card = 1 + n := by
    rw [hsmall, Finset.card_union_of_disjoint, Finset.card_powersetCard, Finset.card_powersetCard]
    · simp
    · rw [Finset.disjoint_left]
      intro S h0 h1
      rw [Finset.mem_powersetCard] at h0 h1
      omega
  rw [hcard, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hsplit
  omega

/-- **The orderings of `MonomialsAtZero` exist** for every `n`. -/
theorem exists_ordering (n : ℕ) : Nonempty ({a : Qubits n // 2 ≤ wt a} ≃ Fin (2 ^ n - n - 1)) :=
  ⟨Fintype.equivFinOfCardEq (card_two_le_wt n)⟩

/-! ## `mcOne` -/

/-- `mcOne` is item `EXACTUNIV`'s operator `fib` (a matrix on wire `t`, conditioned on the others),
with a condition that does not read wire `t`. -/
lemma mcOne_eq_fib (t : Fin n)
    (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    mcOne t V = EXACTUNIV.fib t fun y => V fun j => y j.1 := by
  ext x y
  rw [EXACTUNIV.fib_apply, mcOne, of_apply]
  by_cases h : EXACTUNIV.AgreeOff t x y
  · rw [ite_eq_left h]
    refine (ite_eq_left h).trans ?_
    have e : (fun j : {j : Fin n // j ≠ t} => x j.1) =
        fun j => Function.update y t 0 j.1 := by
      funext j
      rw [Function.update_of_ne j.2, h j.1 j.2]
    rw [e]
  · rw [ite_eq_right h]
    exact ite_eq_right h

/-- **`∑_x |x⟩⟨x| ⊗ [V_x]_t` maps `|x⟩ ⊗ |y_t⟩` to `|x⟩ ⊗ V_x |y_t⟩`** (Tan25 p. 7, Notation):
`V_x |y_t⟩ = ∑_b (V_x)_{b, y_t} |b⟩` on wire `t`, with `x` the bits of `y` on the other wires. -/
theorem act_mcOne_ket (t : Fin n)
    (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (y : Qubits n) :
    act (mcOne t V) (ket y) =
      ∑ b, V (fun j => y j.1) b (y t) • ket (Function.update y t b) := by
  ext x
  rw [act_ket]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply, mcOne, of_apply]
  by_cases h : ∀ j, j ≠ t → x j = y j
  · rw [ite_eq_left h, Finset.sum_eq_single (x t)]
    · have hx : x = Function.update y t (x t) := EXACTUNIV.eq_update_of_agree h
      have e : (fun j : {j : Fin n // j ≠ t} => x j.1) = fun j => y j.1 :=
        funext fun j => h j.1 j.2
      rw [ite_eq_left hx, mul_one, e]
    · intro b _ hb
      rw [ite_eq_right, mul_zero]
      intro hx
      apply hb
      rw [hx, Function.update_self]
    · simp
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact h fun j hj => Function.update_of_ne hj _ _

lemma mcOne_mul (t : Fin n) (V W : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    mcOne t V * mcOne t W = mcOne t (V * W) := by
  simp only [mcOne_eq_fib, EXACTUNIV.fib_mul]
  rfl

lemma mcOne_one (t : Fin n) : mcOne t 1 = 1 := by
  rw [mcOne_eq_fib]
  exact EXACTUNIV.fib_one t

lemma mcOne_star (t : Fin n) (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    mcOne t (star V) = (mcOne t V)ᴴ := by
  ext x y
  simp only [mcOne, of_apply, conjTranspose_apply]
  by_cases h : ∀ j, j ≠ t → x j = y j
  · have h' : ∀ j, j ≠ t → y j = x j := fun j hj => (h j hj).symm
    have e : (fun j : {j : Fin n // j ≠ t} => x j.1) = fun j => y j.1 :=
      funext fun j => h j.1 j.2
    rw [ite_eq_left h, ite_eq_left h', e]
    rfl
  · have h' : ¬ ∀ j, j ≠ t → y j = x j := fun h' => h fun j hj => (h' j hj).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- **`∑_x |x⟩⟨x| ⊗ [V_x]_t` is unitary** when every `V_x` is. -/
theorem mcOne_mem_unitaryGroup (t : Fin n)
    {V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup (Fin 2) ℂ) : mcOne t V ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← mcOne_star, mcOne_mul, ← mcOne_one t]
  congr 1
  funext x
  exact (mem_unitaryGroup_iff).1 (hV x)

/-! ## The hypotheses of Lemma 4.1 -/

lemma neg_one_mem_SU2 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, by simp [Matrix.det_neg]⟩
  rw [mem_unitaryGroup_iff]
  simp

/-- **The hypotheses of `TanLemma41` hold together in every range**, with `U₁ ⋯ U_m = −I ≠ I`: the
first factor has every `R_{1,x} = −I ∈ SU(2)`, the others are `I`. -/
theorem tanLemma41_hyps (n m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ (h : Fin m → Fin n)
      (R : ∀ i, ({j : Fin n // j ≠ h i} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i, (h i : ℕ) < k) ∧ (∀ i x, R i x ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
        (List.ofFn fun i => mcOne (h i) (R i)).prod = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨fun _ => ⟨0, by omega⟩, fun i _ => if i = 0 then -1 else 1, fun _ => hk, fun i x => ?_, ?_⟩
  · show (if i = 0 then (-1 : Matrix (Fin 2) (Fin 2) ℂ) else 1) ∈ _
    split_ifs
    · exact neg_one_mem_SU2
    · exact one_mem _
  · rw [List.ofFn_succ, List.prod_cons]
    have h1 : (List.ofFn fun i : Fin m => mcOne (⟨0, by omega⟩ : Fin n)
        (fun _ => if i.succ = 0 then (-1 : Matrix (Fin 2) (Fin 2) ℂ) else 1)).prod = 1 := by
      refine List.prod_eq_one fun A hA => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
      simp only [Fin.succ_ne_zero, ite_false]
      exact mcOne_one _
    rw [h1, mul_one]
    have h2 : mcOne (⟨0, by omega⟩ : Fin n) (fun _ => (-1 : Matrix (Fin 2) (Fin 2) ℂ)) = -1 := by
      rw [← mcOne_one (⟨0, by omega⟩ : Fin n)]
      ext x y
      simp only [mcOne, of_apply, Matrix.neg_apply]
      split_ifs <;> simp
    simpa using h2

/-- `‖−I − I‖ = 2`: for `U₁ ⋯ U_m = −I`, `Ũ = I` is not within any `ε < 2`. -/
theorem norm_neg_one_sub_one (n : ℕ) : ‖(-1 : Op n) - 1‖ = 2 := by
  have e : (-1 : Op n) - 1 = (-2 : ℂ) • (1 : Op n) := by
    rw [neg_smul, two_smul]
    abel
  rw [e, norm_smul, CStarRing.norm_one]
  simp

/-! ## The bound -/

/-- The bound of Lemma 4.1 as printed, with the logarithm to base `2`. -/
def printedBound (n m k : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (m * Real.logb 2 (m / ε)) + 2 ^ k * m * Real.logb 2 (m / ε)

/-- **For `0 < ε ≤ m/2` the bound is the printed one**, up to a factor `2`. -/
theorem tanBound_le_printed (n m k : ℕ) (ε : ℝ) (hε : 0 < ε) (hm : ε ≤ m / 2) :
    tanBound n m k ε ≤ 2 * printedBound n m k ε := by
  have hmε : 2 ≤ (m : ℝ) / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hlog : Real.logb 2 (2 * m / ε) = 1 + Real.logb 2 (m / ε) := by
    rw [mul_div_assoc, Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have h1 : 1 ≤ Real.logb 2 (m / ε) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hmε
  set l := Real.logb 2 (m / ε)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs : Real.sqrt (m * (1 + l)) ≤ 2 * Real.sqrt (m * l) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ l - 1), mul_nonneg hm0 (by linarith : 0 ≤ l)]
  have h2 : (0 : ℝ) ≤ 2 ^ ((n : ℝ) / 2) := by positivity
  have h3 : (2 : ℝ) ^ k * m * (1 + l) ≤ 2 * (2 ^ k * m * l) := by
    have : (0 : ℝ) ≤ 2 ^ k * m := by positivity
    nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ l - 1)]
  rw [tanBound, printedBound, hlog]
  nlinarith [mul_le_mul_of_nonneg_left hs h2]

/-! ## The block's form -/

/-- **The printed conclusion gives item `CTMODEL`'s `EpsApprox`**: if `‖U − Ũ‖ ≤ ε` and `Ũ` has an
exact implementation with `ℓ` T gates and `M` ancillas, then `U` is `ε`-approximated with `ℓ` T gates
and `M` ancillas. -/
theorem epsApprox_of_norm_le {U Ut : Op n} {ε : ℝ} {ℓ M : ℕ} (hUt : Ut ∈ unitaryGroup (Qubits n) ℂ)
    (h : ‖U - Ut‖ ≤ ε) (hE : HasExactImpl Ut ℓ M) : EpsApprox U ε ℓ M := by
  refine (ancillaCount_claim n U ε ℓ M).2 ⟨0, M, Nat.zero_add M, Ut, hUt, ?_, hE⟩
  rw [implementsWithin_iff_norm, J_zero]
  have e : (Ut : Op (n + 0)) * (1 : Op n) - (1 : Op n) * U = Ut - U := by
    rw [Matrix.mul_one, Matrix.one_mul]
  rw [e, norm_sub_rev]
  exact h

/-- **Block `tanprod` (b) for targets among the first `k` qubits** follows from `TanLemma41`: for
`0 < ε < 1`, the product is `ε`-approximated with at most `C · tanBound` T gates and ancillas. -/
theorem tanLemma41_blockForm (H : TanLemma41) :
    ∃ C : ℝ, ∀ (n m k : ℕ), 1 ≤ m → 1 ≤ k → k < n →
      ∀ h : Fin m → Fin n, (∀ i, (h i : ℕ) < k) →
        ∀ R : ∀ i, ({j : Fin n // j ≠ h i} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ i x, R i x ∈ specialUnitaryGroup (Fin 2) ℂ) →
            ∀ ε : ℝ, 0 < ε → ε < 1 →
              ∃ ℓ M : ℕ, EpsApprox (List.ofFn fun i => mcOne (h i) (R i)).prod ε ℓ M ∧
                (ℓ : ℝ) ≤ C * tanBound n m k ε ∧ (M : ℝ) ≤ C * tanBound n m k ε := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun n m k hm hk hkn h hh R hR ε hε hε1 => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Ut, hUt, hn, ℓ, M, hE, h1, h2⟩ :=
    hC n m k hm hk hkn h hh R hR ε hε (lt_of_lt_of_le hε1 hm1)
  exact ⟨ℓ, M, epsApprox_of_norm_le hUt hn hE, h1, h2⟩

end

end QAlgLib.TANPROD
