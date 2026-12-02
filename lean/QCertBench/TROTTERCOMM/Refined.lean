import QCertBench.HADAMARDLEMMA.Main
import QCertBench.TROTTER.ExpPath

/-!
# TROTTERCOMM: the remainder of Theorem 10 times the forward exponentials (CSTWZ App. C, pp. 52–53)

For layers `A₀, …, A_{s−1}` (item HADAMARDLEMMA's convention: `A₀` innermost) write
`U(τ) = e^{τA_{s−1}} ⋯ e^{τA₀}`, the left factor of the conjugation `conj A X τ = U X U⁻¹`.
`norm_remainder_mul_le`: if `‖e^{uA_i}‖ ≤ e^{u c_i}` for `0 ≤ u ≤ τ`, then
`‖𝒞(τ) U(τ)‖ ≤ α_comm(A, X) τ^p/p! e^{τ ∑_i c_i}`.
Multiplying by `U(τ)` cancels the backward exponentials of (47), so only forward ones remain; this is
the "more careful analysis" of App. C (pp. 52–53), which improves the factor `e^{2τ∑‖A‖}` of (48) to
`e^{τ∑‖A‖}`. The proof follows item HADAMARDLEMMA's induction over layers (`remainder_cons`,
`alphaComm_cons`).
-/

namespace QCertBench.TROTTERCOMM

open Matrix MeasureTheory Set QCertBench.HADAMARDLEMMA
open scoped Matrix.Norms.L2Operator Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

/-- The left factor `e^{τA_{s−1}} ⋯ e^{τA₀}` of `conj A X τ`. -/
noncomputable def leftU {s : ℕ} (A : Fin s → M) (τ : ℝ) : M :=
  (List.ofFn fun i : Fin s => NormedSpace.exp (τ • A i)).reverse.prod

/-- The right factor `e^{−τA₀} ⋯ e^{−τA_{s−1}}` of `conj A X τ`. -/
noncomputable def rightV {s : ℕ} (A : Fin s → M) (τ : ℝ) : M :=
  (List.ofFn fun i : Fin s => NormedSpace.exp (-(τ • A i))).prod

theorem leftU_zero (A : Fin 0 → M) (τ : ℝ) : leftU A τ = 1 := by
  simp [leftU]

theorem norm_one_le : ‖(1 : M)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : M)
  rw [conjTranspose_one, Matrix.one_mul] at h
  have h0 := norm_nonneg (1 : M)
  nlinarith

theorem leftU_cons {s : ℕ} (a : M) (A : Fin s → M) (τ : ℝ) :
    leftU (Fin.cons a A : Fin (s + 1) → M) τ = leftU A τ * NormedSpace.exp (τ • a) := by
  simp [leftU, List.ofFn_succ]

theorem rightV_cons {s : ℕ} (a : M) (A : Fin s → M) (τ : ℝ) :
    rightV (Fin.cons a A : Fin (s + 1) → M) τ = NormedSpace.exp (-(τ • a)) * rightV A τ := by
  simp [rightV, List.ofFn_succ]

theorem exp_neg_mul_exp (X : M) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem rightV_mul_leftU : ∀ {s : ℕ} (A : Fin s → M) (τ : ℝ), rightV A τ * leftU A τ = 1
  | 0, A, τ => by simp [rightV, leftU]
  | s + 1, A', τ => by
    obtain ⟨a, A, rfl⟩ : ∃ (a : M) (A : Fin s → M), A' = Fin.cons a A :=
      ⟨A' 0, Fin.tail A', (Fin.cons_self_tail A').symm⟩
    rw [rightV_cons, leftU_cons]
    calc NormedSpace.exp (-(τ • a)) * rightV A τ * (leftU A τ * NormedSpace.exp (τ • a))
        = NormedSpace.exp (-(τ • a)) * (rightV A τ * leftU A τ) * NormedSpace.exp (τ • a) := by
          simp only [mul_assoc]
      _ = 1 := by rw [rightV_mul_leftU A τ, mul_one, exp_neg_mul_exp]

/-- `conj A X τ = U X V` with `V U = 1`, so `conj A X τ · U = U X`. -/
theorem conj_mul_leftU {s : ℕ} (A : Fin s → M) (X : M) (τ : ℝ) :
    conj A X τ * leftU A τ = leftU A τ * X := by
  have h : conj A X τ = leftU A τ * X * rightV A τ := rfl
  rw [h, mul_assoc, rightV_mul_leftU, mul_one]

/-- `‖U(τ)‖ ≤ e^{τ∑ c_i}` when `‖e^{τA_i}‖ ≤ e^{τ c_i}`. -/
theorem norm_leftU_le : ∀ {s : ℕ} (A : Fin s → M) (c : Fin s → ℝ) (τ : ℝ),
    (∀ i, ‖NormedSpace.exp (τ • A i)‖ ≤ Real.exp (τ * c i)) →
    ‖leftU A τ‖ ≤ Real.exp (τ * ∑ i, c i)
  | 0, A, c, τ, _ => by simpa [leftU_zero] using norm_one_le
  | s + 1, A', c', τ, h => by
    obtain ⟨a, A, rfl⟩ : ∃ (a : M) (A : Fin s → M), A' = Fin.cons a A :=
      ⟨A' 0, Fin.tail A', (Fin.cons_self_tail A').symm⟩
    obtain ⟨ca, c, rfl⟩ : ∃ (ca : ℝ) (c : Fin s → ℝ), c' = Fin.cons ca c :=
      ⟨c' 0, Fin.tail c', (Fin.cons_self_tail c').symm⟩
    rw [leftU_cons, Fin.sum_cons, mul_add, add_comm, Real.exp_add]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le)
    · exact norm_leftU_le A c τ fun i => by simpa using h i.succ
    · simpa using h 0

/-- The one-layer Taylor remainder times `e^{τa}`:
`‖(∫₀^τ ((τ−u)^{p−1}/(p−1)!) e^{ua} Y e^{−ua} du) e^{τa}‖ ≤ τ^p/p! e^{τ c} ‖Y‖`. -/
theorem norm_taylorRem_mul_le (a Y : M) {p : ℕ} (hp : 1 ≤ p) {τ ca : ℝ} (hτ : 0 ≤ τ)
    (ha : ∀ u : ℝ, 0 ≤ u → u ≤ τ → ‖NormedSpace.exp (u • a)‖ ≤ Real.exp (u * ca)) :
    ‖(∫ u in (0 : ℝ)..τ, ((τ - u) ^ (p - 1) / (p - 1)!) • conjPath a Y u) *
        NormedSpace.exp (τ • a)‖ ≤ τ ^ p / p ! * (Real.exp (τ * ca) * ‖Y‖) := by
  set E := NormedSpace.exp (τ • a)
  set K := Real.exp (τ * ca) * ‖Y‖
  have hint : IntervalIntegrable (fun u : ℝ => ((τ - u) ^ (p - 1) / (p - 1)!) • conjPath a Y u)
      volume 0 τ :=
    (Continuous.smul (((continuous_const.sub continuous_id).pow (p - 1)).div_const
      ((p - 1)! : ℝ)) (continuous_conjPath a Y)).intervalIntegrable _ _
  let L : M →L[ℝ] M := (ContinuousLinearMap.mul ℝ M).flip E
  have hL : (∫ u in (0 : ℝ)..τ, ((τ - u) ^ (p - 1) / (p - 1)!) • conjPath a Y u) * E =
      ∫ u in (0 : ℝ)..τ, ((τ - u) ^ (p - 1) / (p - 1)!) • (conjPath a Y u * E) := by
    have := (L.intervalIntegral_comp_comm hint).symm
    simpa [L, smul_mul_assoc] using this
  rw [hL]
  refine (intervalIntegral.norm_integral_le_of_norm_le hτ
    (g := fun u => (τ - u) ^ (p - 1) / (p - 1)! * K) ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (le_of_eq ?_)
  · refine Filter.Eventually.of_forall fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have huτ : u ≤ τ := hu.2
    have hc : conjPath a Y u * E =
        NormedSpace.exp (u • a) * Y * NormedSpace.exp ((τ - u) • a) := by
      have h1 : NormedSpace.exp (-(u • a)) * E = NormedSpace.exp ((τ - u) • a) := by
        rw [← Matrix.exp_add_of_commute _ _
          (((Commute.refl a).smul_left u).neg_left.smul_right τ)]
        congr 1
        rw [sub_smul]; abel
      simp only [conjPath, mul_assoc] at h1 ⊢
      rw [h1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have := sub_nonneg.2 huτ; positivity), hc]
    apply mul_le_mul_of_nonneg_left _ (by have := sub_nonneg.2 huτ; positivity)
    calc ‖NormedSpace.exp (u • a) * Y * NormedSpace.exp ((τ - u) • a)‖
        ≤ ‖NormedSpace.exp (u • a)‖ * ‖Y‖ * ‖NormedSpace.exp ((τ - u) • a)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (u * ca) * ‖Y‖ * Real.exp ((τ - u) * ca) := by
          gcongr
          · exact ha u hu0 huτ
          · exact ha (τ - u) (sub_nonneg.2 huτ) (by linarith)
      _ = K := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  · have hc : ((p - 1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast Nat.sub_add_cancel hp
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ (p - 1)), sub_self, sub_zero,
      integral_pow, Nat.sub_add_cancel hp, zero_pow (by omega), sub_zero]
    have hf : (p ! : ℝ) = p * (p - 1)! := by
      rw [← Nat.mul_factorial_pred (by omega : p ≠ 0)]; push_cast; ring
    rw [hf]
    have h1 : ((p - 1)! : ℝ) ≠ 0 := by positivity
    have h2 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    field_simp
    rw [hc]
    ring

/-- **The remainder times the forward exponentials** (App. C, pp. 52–53): for `τ ≥ 0` and layer
weights `c_i ≥ 0` with `‖e^{uA_i}‖ ≤ e^{u c_i}` for `0 ≤ u ≤ τ`,
`‖𝒞(τ) e^{τA_{s−1}} ⋯ e^{τA₀}‖ ≤ α_comm(A, X) τ^p/p! e^{τ ∑_i c_i}`. -/
theorem norm_remainder_mul_le : ∀ {s : ℕ} (A : Fin s → M) (c : Fin s → ℝ) (X : M) (p : ℕ)
    (τ : ℝ), 0 ≤ τ → (∀ i, 0 ≤ c i) →
    (∀ i (u : ℝ), 0 ≤ u → u ≤ τ → ‖NormedSpace.exp (u • A i)‖ ≤ Real.exp (u * c i)) →
    ‖remainder A X p τ * leftU A τ‖ ≤ alphaComm A X p * τ ^ p / p ! * Real.exp (τ * ∑ i, c i)
  | 0, A, c, X, p, τ, _, _, _ => by
    simp only [remainder, Finset.univ_eq_empty, Finset.sum_empty, zero_mul, norm_zero]
    have := alphaComm_nonneg A X p
    positivity
  | s + 1, A', c', X, p, τ, hτ, hc0, hc => by
    obtain ⟨a, A, rfl⟩ : ∃ (a : M) (A : Fin s → M), A' = Fin.cons a A :=
      ⟨A' 0, Fin.tail A', (Fin.cons_self_tail A').symm⟩
    obtain ⟨ca, c, rfl⟩ : ∃ (ca : ℝ) (c : Fin s → ℝ), c' = Fin.cons ca c :=
      ⟨c' 0, Fin.tail c', (Fin.cons_self_tail c').symm⟩
    have hRHS : 0 ≤ alphaComm (Fin.cons a A : Fin (s + 1) → M) X p * τ ^ p / p ! *
        Real.exp (τ * ∑ i, (Fin.cons ca c : Fin (s + 1) → ℝ) i) := by
      have := alphaComm_nonneg (Fin.cons a A : Fin (s + 1) → M) X p
      positivity
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [remainder_zero_right, zero_mul, norm_zero]; exact hRHS
    have hca : 0 ≤ ca := by simpa using hc0 0
    have hc0' : ∀ i, 0 ≤ c i := fun i => by simpa using hc0 i.succ
    have ha : ∀ u : ℝ, 0 ≤ u → u ≤ τ → ‖NormedSpace.exp (u • a)‖ ≤ Real.exp (u * ca) :=
      fun u h1 h2 => by simpa using hc 0 u h1 h2
    have hA : ∀ i (u : ℝ), 0 ≤ u → u ≤ τ → ‖NormedSpace.exp (u • A i)‖ ≤ Real.exp (u * c i) :=
      fun i u h1 h2 => by simpa using hc i.succ u h1 h2
    have hU : ‖leftU A τ‖ ≤ Real.exp (τ * ∑ i, c i) :=
      norm_leftU_le A c τ fun i => hA i τ hτ le_rfl
    have hEa : ‖NormedSpace.exp (τ • a)‖ ≤ Real.exp (τ * ca) := ha τ hτ le_rfl
    have hT : 0 ≤ τ ^ p / (p ! : ℝ) := by positivity
    set T := ∫ τ₂ in (0 : ℝ)..τ, ((τ - τ₂) ^ (p - 1) / (p - 1)!) • conjPath a ((ad a ^ p) X) τ₂
    -- the first term (CSTWZ's k = 1)
    have h1 : ‖conj A T τ * leftU A τ * NormedSpace.exp (τ • a)‖ ≤
        ‖(ad a ^ p) X‖ * (τ ^ p / (p ! : ℝ)) * (Real.exp (τ * ca) * Real.exp (τ * ∑ i, c i)) := by
      rw [conj_mul_leftU, mul_assoc]
      calc ‖leftU A τ * (T * NormedSpace.exp (τ • a))‖
          ≤ ‖leftU A τ‖ * ‖T * NormedSpace.exp (τ • a)‖ := norm_mul_le _ _
        _ ≤ Real.exp (τ * ∑ i, c i) * (τ ^ p / p ! * (Real.exp (τ * ca) * ‖(ad a ^ p) X‖)) :=
          mul_le_mul hU (norm_taylorRem_mul_le a _ hp hτ ha) (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
    -- the other terms (CSTWZ's k ≥ 2)
    have h2 : ∀ n ∈ Finset.range p,
        ‖(τ ^ n / n !) • (remainder A ((ad a ^ n) X) (p - n) τ * leftU A τ) *
            NormedSpace.exp (τ • a)‖ ≤
          (p.choose n : ℝ) * alphaComm A ((ad a ^ n) X) (p - n) * (τ ^ p / (p ! : ℝ)) *
            (Real.exp (τ * ca) * Real.exp (τ * ∑ i, c i)) := by
      intro n hn
      have hn' : n ≤ p := (Finset.mem_range.1 hn).le
      have ih := norm_remainder_mul_le A c ((ad a ^ n) X) (p - n) τ hτ hc0' hA
      have hα := alphaComm_nonneg A ((ad a ^ n) X) (p - n)
      have hτn : |τ| = τ := abs_of_nonneg hτ
      calc ‖(τ ^ n / n !) • (remainder A ((ad a ^ n) X) (p - n) τ * leftU A τ) *
              NormedSpace.exp (τ • a)‖
          ≤ ‖(τ ^ n / n !) • (remainder A ((ad a ^ n) X) (p - n) τ * leftU A τ)‖ *
              ‖NormedSpace.exp (τ • a)‖ := norm_mul_le _ _
        _ ≤ (τ ^ n / n ! * (alphaComm A ((ad a ^ n) X) (p - n) * τ ^ (p - n) / (p - n)! *
              Real.exp (τ * ∑ i, c i))) * Real.exp (τ * ca) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left ih (by positivity)) hEa (norm_nonneg _)
              (by positivity)
        _ = alphaComm A ((ad a ^ n) X) (p - n) * (Real.exp (τ * ca) * Real.exp (τ * ∑ i, c i)) *
              (|τ| ^ n / n ! * (|τ| ^ (p - n) / (p - n)!)) := by rw [hτn]; ring
        _ = (p.choose n : ℝ) * alphaComm A ((ad a ^ n) X) (p - n) * (τ ^ p / (p ! : ℝ)) *
              (Real.exp (τ * ca) * Real.exp (τ * ∑ i, c i)) := by
            rw [pow_div_factorial_mul τ hn', hτn]; ring
    have hsplit : remainder (Fin.cons a A : Fin (s + 1) → M) X p τ *
        leftU (Fin.cons a A : Fin (s + 1) → M) τ =
          conj A T τ * leftU A τ * NormedSpace.exp (τ • a) +
            ∑ n ∈ Finset.range p, (τ ^ n / n !) • (remainder A ((ad a ^ n) X) (p - n) τ *
              leftU A τ) * NormedSpace.exp (τ • a) := by
      rw [remainder_cons a A X hp τ, leftU_cons, add_mul, Finset.sum_mul]
      congr 1
      · simp only [mul_assoc]; rfl
      · refine Finset.sum_congr rfl fun n _ => ?_
        simp only [smul_mul_assoc, mul_assoc]
    rw [hsplit]
    calc _ ≤ ‖conj A T τ * leftU A τ * NormedSpace.exp (τ • a)‖ +
          ∑ n ∈ Finset.range p, ‖(τ ^ n / n !) • (remainder A ((ad a ^ n) X) (p - n) τ *
            leftU A τ) * NormedSpace.exp (τ • a)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ _ := add_le_add h1 (Finset.sum_le_sum h2)
      _ = alphaComm (Fin.cons a A : Fin (s + 1) → M) X p * τ ^ p / (p ! : ℝ) *
            Real.exp (τ * ∑ i, (Fin.cons ca c : Fin (s + 1) → ℝ) i) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, Fin.sum_cons, mul_add, Real.exp_add,
          alphaComm_cons, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
          alphaComm_zero_right, Nat.cast_one]
        ring

end QCertBench.TROTTERCOMM
