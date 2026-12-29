import QAlgLib.LIUSELECT.StatementPart3
import QAlgLib.LIUSELECT.SanityPart2
import QAlgLib.TANUSYN.Sanity

/-!
# LIUSELECT, part 3: sanity checks

The hypotheses of `Lemma7Cost` and of `Corollary1` can hold together, and their conclusions are not
vacuous:

* `slotList_one`: the identity has a slot listing (slot `0` of column `J` records row `J`).
* `lemma7Cost_hyps`: for all `σ, β, τ`, the identity `K = I` with `g = 1`, its slot listing and
  `η = 1/4` meet every hypothesis of `Lemma7Cost`.
* `corollary1_hyps`: `H′ = I` on `N = 8` (`D = 8`, `b = 1`), `s = 1` (one piece `H_0 = H′`, the
  only outcome of the split), `δ = 1/4`, `g = 1`, `m = 32` and `η = 1/128` meet every hypothesis of
  `Corollary1`, including all of Lemma 6's conclusions, `sℓ ≤ D` (`ℓ = log 256 < 5.6`), and
  `b²Λ ≥ log(2Dm)` (`Λ = 8 > log 512`); the piece is nonzero.
* `corollary1_hyps_two`: a second witness with two pieces, one of them zero, and `b = 2`: `H′ = I` on
  `N = 128` (`D = 64`, `b = 2`), `s = 2`, every block in piece `0` (so `H_0 = I`, `H_1 = 0`),
  `δ = 1/4`, `g = 1`, `m = 128` (`ℓ = 13 log 2 ≈ 9.01`, `m₀ ∈ (65, 67)`) and `η = 1/4`
  (`Λ = 4`, `b²Λ = 16 > log(2^14)`).
* `lam7_gt_two`: `Λ > 2` for `η < 1/2`, so the bounds are positive (`bound14L_pos`,
  `bound_cor1_pos`).
* `bound14_eq_bound14L`: part 2's `bound14` is Eq. (14) at `Λ = B`.
* `costApprox_not_trivial`: for `η < 1/2` the empty program implements no `U = −I`, whatever the
  number of idle ancillas (item TANUSYN's `not_epsApprox_empty`), so `EpsApprox` is not met by
  doing nothing.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The slot listing of the identity: slot `0` of column `J` records row `J`. -/
def rowOne (σ β : ℕ) (u : Qubits σ) (J : Qubits β) : Option (Qubits β) :=
  if u = 0 then some J else none

theorem slotList_one (σ β τ : ℕ) : SlotList (τ := τ) (1 : Op (β + τ)) (rowOne σ β) := by
  refine ⟨fun u J I h => ?_, fun I J h => ?_⟩
  · by_cases hu : u = 0
    · simp only [rowOne, hu, ite_true, Option.some.injEq] at h
      subst h
      simp [blk_one]
    · simp [rowOne, hu] at h
  · rw [blk_one] at h
    by_cases hIJ : I = J
    · subst hIJ
      refine ⟨0, by simp [rowOne], fun u hu => ?_⟩
      by_contra h0
      simp [rowOne, h0] at hu
    · exact absurd (ite_eq_right hIJ) h

lemma norm_blk_one_le (β τ : ℕ) (I J : Qubits β) : ‖blk (1 : Op (β + τ)) I J‖ ≤ 1 := by
  rw [blk_one]
  split_ifs
  · rw [norm_one_op]
  · simp

lemma colCount_one_le (β τ : ℕ) (J : Qubits β) : colCount (1 : Op (β + τ)) J ≤ 1 := by
  unfold colCount
  refine Finset.card_le_one.2 fun I hI I' hI' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk_one] at hI hI'
  by_cases h1 : I = J
  · by_cases h2 : I' = J
    · rw [h1, h2]
    · simp [h2] at hI'
  · simp [h1] at hI

open Classical in
lemma rowCount_one_le (β τ : ℕ) (I : Qubits β) :
    (Finset.univ.filter fun J => blk (1 : Op (β + τ)) I J ≠ 0).card ≤ 1 := by
  refine Finset.card_le_one.2 fun J hJ J' hJ' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk_one] at hJ hJ'
  by_cases h1 : I = J
  · by_cases h2 : I = J'
    · rw [← h1, ← h2]
    · simp [h2] at hJ'
  · simp [h1] at hJ

/-- **The hypotheses of `Lemma7Cost` hold** for every `σ, β, τ`, with `K = I`, `g = 1`, its slot
listing and `η = 1/4`. -/
theorem lemma7Cost_hyps (σ β τ : ℕ) :
    ∃ (K : Op (β + τ)) (g : ℝ) (row : Qubits σ → Qubits β → Option (Qubits β)) (η : ℝ),
      K ≠ 0 ∧ Kᴴ = K ∧ 0 < g ∧ (∀ I J, ‖blk K I J‖ ≤ g) ∧ (∀ J, colCount K J ≤ 2 ^ σ) ∧
      SlotList K row ∧ 0 < η ∧ η < 1 / 2 :=
  ⟨1, 1, rowOne σ β, 1 / 4, one_ne_zero, conjTranspose_one, one_pos, norm_blk_one_le β τ,
    fun J => (colCount_one_le β τ J).trans Nat.one_le_two_pow, slotList_one σ β τ, by norm_num,
    by norm_num⟩

/-- `Λ > 2` for `η < 1/2`. -/
theorem lam7_gt_two (τ : ℕ) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) : 2 < lam7 τ η := by
  unfold lam7
  have h1 : Real.logb 2 (2 * 2 ^ τ) = 1 + τ := by
    rw [← pow_succ', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  have h2 : 1 < Real.logb 2 (1 / η) := by
    have h3 : Real.logb 2 2 < Real.logb 2 (1 / η) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by rw [lt_div_iff₀ hη]; linarith)
    rwa [Real.logb_self_eq_one (by norm_num)] at h3
  rw [h1]
  have : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
  linarith

theorem bound14L_pos (σ β τ : ℕ) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    0 < bound14L σ β τ (lam7 τ η) := by
  have hl := lam7_gt_two τ hη hη2
  have h1 : (0 : ℝ) < ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η := by positivity
  unfold bound14L
  have h2 : 0 ≤ (2 : ℝ) ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * lam7 τ η) := by positivity
  have h3 := Real.sqrt_nonneg ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))
  linarith

theorem bound_cor1_pos (β τ s : ℕ) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    0 < (2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) + ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η := by
  have hl := lam7_gt_two τ hη hη2
  have h1 : (0 : ℝ) < ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η := by positivity
  have h2 : 0 ≤ (2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) := by positivity
  linarith

theorem bound14_eq_bound14L (σ β τ B : ℕ) : bound14 σ β τ B = bound14L σ β τ B :=
  rfl

/-- **The empty program implements no `−I`** to an error `η < 1/2`. -/
theorem costApprox_not_trivial (n m : ℕ) {η : ℝ} (hη : η < 1 / 2) :
    ¬ ImplementsWithin (progOp ([] : Program (n + m))) (-1 : Op n) η :=
  TANUSYN.not_epsApprox_empty n m (by linarith)

/-! ## Corollary 1 -/

lemma ell6_eq : ell6 3 0 1 (1 / 4) = 8 * Real.log 2 := by
  unfold ell6
  rw [show (8 : ℝ) * 2 ^ (3 + 0) * ((1 : ℕ) : ℝ) / (1 / 4) = 2 ^ 8 by norm_num, Real.log_pow]
  push_cast
  ring

lemma m06_eq : m06 3 1 (ell6 3 0 1 (1 / 4)) =
    8 + Real.sqrt (16 * (8 * Real.log 2)) + 8 * Real.log 2 := by
  unfold m06
  rw [ell6_eq]
  norm_num

lemma m06_bounds : 22 < m06 3 1 (ell6 3 0 1 (1 / 4)) ∧ m06 3 1 (ell6 3 0 1 (1 / 4)) < 24 := by
  rw [m06_eq]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hs1 : 9 < Real.sqrt (16 * (8 * Real.log 2)) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hs2 : Real.sqrt (16 * (8 * Real.log 2)) < 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  constructor <;> nlinarith

open Classical in
/-- **The hypotheses of `Corollary1` hold together**: `H′ = I` on `N = 8`, `s = 1` with the piece
`H_0 = H′`, `δ = 1/4`, `g = 1`, `m = 2^5` (`m₀ ∈ (22, 24)`), and `η = 1/128`; the piece is
nonzero. -/
theorem corollary1_hyps :
    ∃ (σ β τ s : ℕ) (H' : Op (β + τ)) (assign : Qubits β → Qubits β → Fin s)
      (H : Fin s → Op (β + τ)) (g δ η : ℝ),
      H'ᴴ = H' ∧ (∀ I J, ‖blk H' I J‖ ≤ g) ∧ 1 ≤ s ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (∀ I J, assign I J = assign J I) ∧
      (∀ k I J, blk (H k) I J = if assign I J = k then blk H' I J else 0) ∧
      (∀ k, (H k)ᴴ = H k) ∧ ∑ k, H k = H' ∧
      (∀ k, ‖H k‖ ≤ ‖H'‖ / s + ‖H'‖ * Real.sqrt (2 * ell6 β τ s δ / s) +
        2 / 3 * g * ell6 β τ s δ) ∧
      (∀ k J, (colCount (H k) J : ℝ) ≤ m06 β s (ell6 β τ s δ)) ∧
      (∀ k I, ((Finset.univ.filter fun J => blk (H k) I J ≠ 0).card : ℝ) ≤
        m06 β s (ell6 β τ s δ)) ∧
      (g ≤ ‖H'‖ / Real.sqrt (s * ell6 β τ s δ) →
        ∀ k, ‖H k‖ ≤ 4 * ‖H'‖ * Real.sqrt (ell6 β τ s δ / s)) ∧
      0 < g ∧ (s : ℝ) * ell6 β τ s δ ≤ 2 ^ β ∧
      m06 β s (ell6 β τ s δ) ≤ 2 ^ σ ∧ (∀ σ' < σ, (2 : ℝ) ^ σ' < m06 β s (ell6 β τ s δ)) ∧
      (∀ k, H k ≠ 0) ∧ 0 < η ∧ η < 1 / 2 ∧
      Real.log (2 * 2 ^ β * 2 ^ σ) ≤ ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η := by
  obtain ⟨hm1, hm2⟩ := m06_bounds
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hn1 : ‖(1 : Op (3 + 0))‖ = 1 := norm_one_op _
  have hell : ell6 3 0 1 (1 / 4) = 8 * Real.log 2 := ell6_eq
  refine ⟨5, 3, 0, 1, 1, fun _ _ => 0, fun _ => 1, 1, 1 / 4, 1 / 128, conjTranspose_one,
    norm_blk_one_le 3 0, le_rfl, by norm_num, by norm_num, fun _ _ => rfl, fun k I J => ?_,
    fun _ => conjTranspose_one, by simp, fun _ => ?_, fun _ J => ?_, fun _ I => ?_,
    fun _ _ => ?_, one_pos, ?_, ?_, ?_, fun _ => one_ne_zero, by norm_num, by norm_num, ?_⟩
  · rw [ite_eq_left (Subsingleton.elim _ _)]
  · rw [hn1, hell]
    have h1 := Real.sqrt_nonneg (2 * (8 * Real.log 2) / ((1 : ℕ) : ℝ))
    have h2 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    linarith
  · have h := colCount_one_le 3 0 J
    have h' : (colCount (1 : Op (3 + 0)) J : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  · have h := rowCount_one_le 3 0 I
    have h' : ((Finset.univ.filter fun J => blk (1 : Op (3 + 0)) I J ≠ 0).card : ℝ) ≤ 1 := by
      exact_mod_cast h
    linarith
  · rw [hn1, hell]
    have h1 : (1 : ℝ) ≤ Real.sqrt (8 * Real.log 2 / ((1 : ℕ) : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      linarith
    linarith
  · rw [hell]
    norm_num
    nlinarith
  · norm_num
    linarith
  · intro σ' hσ'
    have h16 : (2 : ℝ) ^ σ' ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h16
    linarith
  · have hlam : lam7 0 (1 / 128) = 8 := by
      unfold lam7
      rw [show (2 : ℝ) * 2 ^ 0 = 2 by norm_num, Real.logb_self_eq_one (by norm_num),
        show (1 : ℝ) / (1 / 128) = 2 ^ 7 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlam, show (2 : ℝ) * 2 ^ 3 * 2 ^ 5 = 2 ^ 9 by norm_num, Real.log_pow]
    norm_num
    linarith

lemma blk_zero (β τ : ℕ) (I J : Qubits β) : blk (0 : Op (β + τ)) I J = 0 := by
  ext x y
  simp [blk]

lemma colCount_zero (β τ : ℕ) (J : Qubits β) : colCount (0 : Op (β + τ)) J = 0 := by
  unfold colCount
  simp [blk_zero]

open Classical in
lemma rowCount_zero (β τ : ℕ) (I : Qubits β) :
    (Finset.univ.filter fun J => blk (0 : Op (β + τ)) I J ≠ 0).card = 0 := by
  simp [blk_zero]

lemma ell6_eq_two : ell6 6 1 2 (1 / 4) = 13 * Real.log 2 := by
  unfold ell6
  rw [show (8 : ℝ) * 2 ^ (6 + 1) * ((2 : ℕ) : ℝ) / (1 / 4) = 2 ^ 13 by norm_num, Real.log_pow]
  push_cast
  ring

lemma m06_bounds_two :
    65 < m06 6 2 (ell6 6 1 2 (1 / 4)) ∧ m06 6 2 (ell6 6 1 2 (1 / 4)) < 67 := by
  rw [ell6_eq_two]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e : m06 6 2 (13 * Real.log 2) =
      32 + Real.sqrt (64 * (13 * Real.log 2)) + 13 * Real.log 2 := by
    unfold m06
    have e1 : (2 : ℝ) ^ 6 / ((2 : ℕ) : ℝ) = 32 := by norm_num
    have e2 : 2 * (2 : ℝ) ^ 6 * (13 * Real.log 2) / ((2 : ℕ) : ℝ) = 64 * (13 * Real.log 2) := by
      push_cast
      ring
    rw [e1, e2]
  rw [e]
  have hs1 : 24 < Real.sqrt (64 * (13 * Real.log 2)) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hs2 : Real.sqrt (64 * (13 * Real.log 2)) < 25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  constructor <;> nlinarith

lemma lam7_one_quarter : lam7 1 (1 / 4) = 4 := by
  unfold lam7
  rw [show (2 : ℝ) * 2 ^ 1 = 2 ^ 2 by norm_num, show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

open Classical in
/-- **A second witness for `Corollary1`, with a zero piece and `b = 2`**: `H′ = I` on `N = 128`,
`s = 2` with every block in piece `0` (`H_0 = I`, `H_1 = 0`), `δ = 1/4`, `g = 1`, `m = 2^7`
(`m₀ ∈ (65, 67)`), and `η = 1/4`. -/
theorem corollary1_hyps_two :
    ∃ (σ β τ s : ℕ) (H' : Op (β + τ)) (assign : Qubits β → Qubits β → Fin s)
      (H : Fin s → Op (β + τ)) (g δ η : ℝ),
      H'ᴴ = H' ∧ (∀ I J, ‖blk H' I J‖ ≤ g) ∧ 1 ≤ s ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (∀ I J, assign I J = assign J I) ∧
      (∀ k I J, blk (H k) I J = if assign I J = k then blk H' I J else 0) ∧
      (∀ k, (H k)ᴴ = H k) ∧ ∑ k, H k = H' ∧
      (∀ k, ‖H k‖ ≤ ‖H'‖ / s + ‖H'‖ * Real.sqrt (2 * ell6 β τ s δ / s) +
        2 / 3 * g * ell6 β τ s δ) ∧
      (∀ k J, (colCount (H k) J : ℝ) ≤ m06 β s (ell6 β τ s δ)) ∧
      (∀ k I, ((Finset.univ.filter fun J => blk (H k) I J ≠ 0).card : ℝ) ≤
        m06 β s (ell6 β τ s δ)) ∧
      (g ≤ ‖H'‖ / Real.sqrt (s * ell6 β τ s δ) →
        ∀ k, ‖H k‖ ≤ 4 * ‖H'‖ * Real.sqrt (ell6 β τ s δ / s)) ∧
      0 < g ∧ (s : ℝ) * ell6 β τ s δ ≤ 2 ^ β ∧
      m06 β s (ell6 β τ s δ) ≤ 2 ^ σ ∧ (∀ σ' < σ, (2 : ℝ) ^ σ' < m06 β s (ell6 β τ s δ)) ∧
      (∃ k, H k = 0) ∧ (∃ k, H k ≠ 0) ∧ 0 < η ∧ η < 1 / 2 ∧
      Real.log (2 * 2 ^ β * 2 ^ σ) ≤ ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η := by
  obtain ⟨hm1, hm2⟩ := m06_bounds_two
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hn1 : ‖(1 : Op (6 + 1))‖ = 1 := norm_one_op _
  have hell : ell6 6 1 2 (1 / 4) = 13 * Real.log 2 := ell6_eq_two
  have hH0 : (![1, 0] : Fin 2 → Op (6 + 1)) 0 = 1 := rfl
  have hH1 : (![1, 0] : Fin 2 → Op (6 + 1)) 1 = 0 := rfl
  have hk : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
  have hnorm : ∀ k : Fin 2, ‖(![1, 0] : Fin 2 → Op (6 + 1)) k‖ ≤ 1 := by
    intro k
    rcases hk k with rfl | rfl
    · rw [hH0, hn1]
    · rw [hH1, norm_zero]
      norm_num
  refine ⟨7, 6, 1, 2, 1, fun _ _ => 0, ![1, 0], 1, 1 / 4, 1 / 4, conjTranspose_one,
    norm_blk_one_le 6 1, by norm_num, by norm_num, by norm_num, fun _ _ => rfl,
    fun k I J => ?_, fun k => ?_, ?_, fun k => ?_, fun k J => ?_, fun k I => ?_,
    fun _ k => ?_, one_pos, ?_, ?_, ?_, ⟨1, hH1⟩, ⟨0, by rw [hH0]; exact one_ne_zero⟩,
    by norm_num, by norm_num, ?_⟩
  · rcases hk k with rfl | rfl
    · simp
    · simp [blk_zero]
  · rcases hk k with rfl | rfl
    · rw [hH0, conjTranspose_one]
    · rw [hH1, conjTranspose_zero]
  · rw [Fin.sum_univ_two, hH0, hH1, add_zero]
  · rw [hn1, hell]
    have h1 := Real.sqrt_nonneg (2 * (13 * Real.log 2) / ((2 : ℕ) : ℝ))
    have h2 := hnorm k
    have h3 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    linarith
  · rcases hk k with rfl | rfl
    · have h := colCount_one_le 6 1 J
      have h' : (colCount (1 : Op (6 + 1)) J : ℝ) ≤ 1 := by exact_mod_cast h
      rw [hH0]
      linarith
    · rw [hH1, colCount_zero]
      push_cast
      linarith
  · rcases hk k with rfl | rfl
    · have h := rowCount_one_le 6 1 I
      have h' : ((Finset.univ.filter fun J => blk (1 : Op (6 + 1)) I J ≠ 0).card : ℝ) ≤ 1 := by
        exact_mod_cast h
      rw [hH0]
      linarith
    · rw [hH1, rowCount_zero]
      push_cast
      linarith
  · rw [hn1, hell]
    have h1 : (2 : ℝ) ≤ Real.sqrt (13 * Real.log 2 / ((2 : ℕ) : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      linarith
    have h2 := hnorm k
    linarith
  · rw [hell]
    push_cast
    linarith
  · linarith
  · intro σ' hσ'
    have h64 : (2 : ℝ) ^ σ' ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h64
    linarith
  · rw [lam7_one_quarter, show (2 : ℝ) * 2 ^ 6 * 2 ^ 7 = 2 ^ 14 by norm_num, Real.log_pow]
    norm_num
    linarith

end

end QAlgLib.LIUSELECT
