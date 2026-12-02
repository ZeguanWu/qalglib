import QCertBench.VTAAPORT.AA

/-!
# Nested variable-time amplification schedules

Block `i+1` consists of stages `e i, …, e (i+1) - 1`.  The schedule is
`A'_0 = I`, `A'_{i+1} = Q^{k_{i+1}} B_{i+1}` with `B_{i+1} = (block i+1) ∘ A'_i`,
amplifying the maybe-good set `mgSet (e (i+1))`.

Main facts: the maybe-good part of `A'_i|0⟩` is `cSeq i • g_{e i}`; the cost
is `∑_i Δ_{i+1} ∏_{l ∈ (i, n]} (2 k_l + 1)`; and the products telescope
against `|cSeq|`.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-- The gate for stage `j` (empty if `j ≥ m`). -/
def stageGate (j : ℕ) : Circuit m W := if h : j < m then [Gate.query ⟨j, h⟩] else []

/-- Cost of stage `j` (`0` if `j ≥ m`). -/
def stageCostN (t : Fin m → ℕ) (j : ℕ) : ℕ := if h : j < m then stageCost t ⟨j, h⟩ else 0

/-- Stages `a, …, a+n-1` as a circuit. -/
def segCircuit (a : ℕ) : ℕ → Circuit m W
  | 0 => []
  | n + 1 => segCircuit a n ++ stageGate (a + n)

lemma stageGate_toMatrix (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : ℕ) :
    (stageGate j : Circuit m W).toMatrix U = stageAt U j := by
  unfold stageGate stageAt
  split_ifs <;> simp [Circuit.toMatrix, Gate.toMatrix]

lemma stageGate_cost (t : Fin m → ℕ) (j : ℕ) :
    (stageGate j : Circuit m W).cost t = stageCostN t j := by
  unfold stageGate stageCostN
  split_ifs <;> simp [Circuit.cost, Gate.cost]

lemma segCircuit_toMatrix (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (a : ℕ) :
    ∀ n, (segCircuit a n : Circuit m W).toMatrix U = segOp U a n
  | 0 => rfl
  | n + 1 => by
    rw [segCircuit, Circuit.toMatrix_append, stageGate_toMatrix, segCircuit_toMatrix U a n]; rfl

lemma segCircuit_cost (t : Fin m → ℕ) (a : ℕ) :
    ∀ n, (segCircuit a n : Circuit m W).cost t = ∑ d ∈ Finset.range n, stageCostN t (a + d)
  | 0 => rfl
  | n + 1 => by
    rw [segCircuit, Circuit.cost_append, stageGate_cost, segCircuit_cost t a n,
      Finset.sum_range_succ]

variable (e k : ℕ → ℕ)

/-- The schedule circuits `A'_i`. -/
def schedCirc : ℕ → Circuit m W
  | 0 => []
  | i + 1 => ampCircuit (schedCirc i ++ segCircuit (e i) (e (i + 1) - e i))
      (mgSet (e (i + 1))) (k (i + 1))

/-- The circuit `B_{i+1}` that block `i+1` amplifies. -/
def blockIn (i : ℕ) : Circuit m W := schedCirc e k i ++ segCircuit (e i) (e (i + 1) - e i)

lemma schedCirc_succ (i : ℕ) :
    (schedCirc e k (i + 1) : Circuit m W) = ampCircuit (blockIn e k i) (mgSet (e (i + 1))) (k (i + 1)) :=
  rfl

/-- Squared pre-amplification amplitude `β²_{i+1}` of block `i+1`. -/
def beta2 (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (i : ℕ) : ℝ :=
  weight (mgSet (e (i + 1))) ((blockIn e k i : Circuit m W).run U)

/-- Coefficient of `g_{e i}` in the maybe-good part of `A'_i|0⟩`. -/
def cSeq (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (aSeq (beta2 (W := W) e k U i) (k (i + 1))).1 * cSeq U i

variable {e k}

lemma blockIn_run (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (i : ℕ) :
    (blockIn e k i : Circuit m W).run U =
      segOp U (e i) (e (i + 1) - e i) *ᵥ (schedCirc e k i : Circuit m W).run U := by
  simp only [blockIn, Circuit.run, Circuit.toMatrix_append, segCircuit_toMatrix, mulVec_mulVec]

theorem proj_blockIn {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (he0 : e 0 = 0) (hmono : Monotone e) (i : ℕ)
    (ih : proj (mgSet (e i)) ((schedCirc e k i : Circuit m W).run U) =
      ((cSeq e k U i : ℝ) : ℂ) • gVec U (e i)) :
    proj (mgSet (e (i + 1))) ((blockIn e k i : Circuit m W).run U) =
      ((cSeq e k U i : ℝ) : ℂ) • gVec U (e (i + 1)) := by
  have hle : e i ≤ e (i + 1) := hmono (Nat.le_succ i)
  have hsum : e i + (e (i + 1) - e i) = e (i + 1) := Nat.add_sub_cancel' hle
  rw [blockIn_run]
  have h1 := proj_mg_segOp U (e i) (e (i + 1) - e i) ((schedCirc e k i : Circuit m W).run U)
  rw [hsum] at h1
  rw [← h1, ih, mulVec_smul, proj_smul]
  have h2 := gVec_step U (e i) (e (i + 1) - e i)
  rw [hsum] at h2
  rw [h2]

theorem proj_sched {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (he0 : e 0 = 0) (hmono : Monotone e) :
    ∀ i, proj (mgSet (e i)) ((schedCirc e k i : Circuit m W).run U) =
      ((cSeq e k U i : ℝ) : ℂ) • gVec U (e i)
  | 0 => by
    simp only [schedCirc, cSeq, Complex.ofReal_one, one_smul, gVec, he0]
    rfl
  | i + 1 => by
    rw [schedCirc_succ, proj_ampCircuit hU, proj_blockIn hU he0 hmono i (proj_sched hU he0 hmono i),
      cSeq, smul_smul]
    push_cast
    rfl

lemma nsq_smul_gVec (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (c : ℝ) (e' : ℕ) :
    nsq (((c : ℝ) : ℂ) • gVec U e') = c ^ 2 * qMass U e' := by
  rw [nsq_smul_ofReal, nsq_gVec]

/-- Squared maybe-good amplitude after block `i`: `α_i² = c_i² q(e_i)`. -/
theorem weight_sched {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (he0 : e 0 = 0) (hmono : Monotone e) (i : ℕ) :
    weight (mgSet (e i)) ((schedCirc e k i : Circuit m W).run U) =
      cSeq e k U i ^ 2 * qMass U (e i) := by
  rw [weight_eq_nsq_proj, proj_sched hU he0 hmono, nsq_smul_gVec]

/-- `β²_{i+1} = c_i² q(e_{i+1})`. -/
theorem beta2_eq {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (he0 : e 0 = 0) (hmono : Monotone e) (i : ℕ) :
    beta2 (W := W) e k U i = cSeq e k U i ^ 2 * qMass U (e (i + 1)) := by
  rw [beta2, weight_eq_nsq_proj, proj_blockIn hU he0 hmono i (proj_sched hU he0 hmono i),
    nsq_smul_gVec]

/-! ### Cost -/

/-- `∏_{l ∈ (i, n]} (2 k_l + 1)`: number of uses of block `i+1` inside `A'_n`. -/
def prodK (k : ℕ → ℕ) (i n : ℕ) : ℕ := ∏ l ∈ Finset.Ioc i n, (2 * k l + 1)

/-- Cost of block `i+1`. -/
def blockCost (t : Fin m → ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (e (i + 1) - e i), stageCostN t (e i + d)

theorem sched_cost (t : Fin m → ℕ) :
    ∀ n, (schedCirc e k n : Circuit m W).cost t =
      ∑ i ∈ Finset.range n, blockCost t e i * prodK k i n
  | 0 => rfl
  | n + 1 => by
    rw [schedCirc_succ, ampCircuit_cost, blockIn, Circuit.cost_append, sched_cost t n,
      segCircuit_cost, Finset.sum_range_succ]
    have hlast : prodK k n (n + 1) = 2 * k (n + 1) + 1 := by
      simp [prodK, Nat.Ioc_succ_singleton]
    have hsum : ∑ i ∈ Finset.range n, blockCost t e i * prodK k i (n + 1) =
        (∑ i ∈ Finset.range n, blockCost t e i * prodK k i n) * (2 * k (n + 1) + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.1 hi
      rw [prodK, prodK, Finset.prod_Ioc_succ_top (by omega)]; ring
    rw [hsum, hlast, blockCost]; ring

/-! ### Telescoping -/

/-- Per-block inequality `(2k_l+1)|c_{l-1}| ≤ ob_l |c_l|` gives
`prodK i n · |c_i| ≤ (∏_{l ∈ (i,n]} ob_l) · |c_n|`. -/
theorem prodK_telescope (c ob : ℕ → ℝ) (hob : ∀ l, 0 ≤ ob l)
    (hstep : ∀ l, (2 * k (l + 1) + 1 : ℝ) * |c l| ≤ ob (l + 1) * |c (l + 1)|) (i : ℕ) :
    ∀ n, i ≤ n → (prodK k i n : ℝ) * |c i| ≤ (∏ l ∈ Finset.Ioc i n, ob l) * |c n| := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [prodK]
  | succ n hin ih =>
    have e1 : (prodK k i (n + 1) : ℝ) = (prodK k i n : ℝ) * (2 * k (n + 1) + 1) := by
      unfold prodK; rw [Finset.prod_Ioc_succ_top (by omega)]; push_cast; ring
    have e2 : ∏ l ∈ Finset.Ioc i (n + 1), ob l = (∏ l ∈ Finset.Ioc i n, ob l) * ob (n + 1) :=
      Finset.prod_Ioc_succ_top (by omega) _
    rw [e1, e2]
    calc (prodK k i n : ℝ) * (2 * k (n + 1) + 1) * |c i|
        = ((prodK k i n : ℝ) * |c i|) * (2 * k (n + 1) + 1) := by ring
      _ ≤ ((∏ l ∈ Finset.Ioc i n, ob l) * |c n|) * (2 * k (n + 1) + 1) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (∏ l ∈ Finset.Ioc i n, ob l) * ((2 * k (n + 1) + 1) * |c n|) := by ring
      _ ≤ (∏ l ∈ Finset.Ioc i n, ob l) * (ob (n + 1) * |c (n + 1)|) :=
          mul_le_mul_of_nonneg_left (hstep n) (Finset.prod_nonneg fun l _ => hob l)
      _ = (∏ l ∈ Finset.Ioc i n, ob l) * ob (n + 1) * |c (n + 1)| := by ring

/-! ### Per-block gain inequality -/

/-- `x - x³/4 < sin x` for `0 < x ≤ 1`: the form of `Real.sin_gt_sub_cube` in Mathlib `fabf563a`
(VTAA's version). Mathlib v4.35.0's `Real.sin_gt_sub_cube` gives `x - x³/6 < sin x` for every `x > 0`,
which implies it. -/
lemma sin_gt_sub_cube_four {x : ℝ} (h0 : 0 < x) (_h1 : x ≤ 1) : x - x ^ 3 / 4 < Real.sin x := by
  have h6 := Real.sin_gt_sub_cube h0
  have h3 : 0 < x ^ 3 := pow_pos h0 3
  linarith

lemma x_le_sin_mul (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) : x ≤ (1 + x ^ 2 / 2) * Real.sin x := by
  have hs := sin_gt_sub_cube_four h0 h1
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have : x ≤ (1 + x ^ 2 / 2) * (x - x ^ 3 / 4) := by nlinarith [sq_nonneg x, pow_pos h0 3, pow_pos h0 5]
  calc x ≤ (1 + x ^ 2 / 2) * (x - x ^ 3 / 4) := this
    _ ≤ (1 + x ^ 2 / 2) * Real.sin x := by
        apply mul_le_mul_of_nonneg_left hs.le; positivity

/-- Gain inequality for one amplification: with `β = sin θ > 0`,
`(2k+1) ≤ ob · |aSeq β² k|`, where `ob = 1` if `k = 0` and otherwise
`ob = 1 + x²/2` for `x = (2k+1)θ ≤ 1`. -/
theorem gain_ineq {s2 : ℝ} (h0 : 0 < s2) (h1 : s2 ≤ 1) (kk : ℕ)
    (hx : kk = 0 ∨ (2 * kk + 1) * Real.arcsin (√s2) ≤ 1) :
    (2 * kk + 1 : ℝ) ≤
      (if kk = 0 then 1 else 1 + ((2 * kk + 1) * Real.arcsin (√s2)) ^ 2 / 2) * |(aSeq s2 kk).1| := by
  by_cases hk : kk = 0
  · subst hk; simp [aSeq]
  · rw [ite_eq_right hk]
    have hx1 : (2 * kk + 1) * Real.arcsin (√s2) ≤ 1 := hx.resolve_left hk
    have hs : 0 < √s2 := Real.sqrt_pos.2 h0
    have hθ : 0 < Real.arcsin (√s2) := Real.arcsin_pos.2 hs
    have hθs : √s2 ≤ Real.arcsin (√s2) := by
      have := Real.sin_le hθ.le
      rwa [Real.sin_arcsin (by linarith) (Real.sqrt_le_one.mpr h1)] at this
    set x := (2 * kk + 1) * Real.arcsin (√s2)
    have hxpos : 0 < x := by positivity
    have htrig := (aSeq_trig h0.le h1 kk).1
    have hsinx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hxpos.le (by linarith [Real.pi_gt_three])
    have key : (2 * kk + 1 : ℝ) * √s2 ≤ (1 + x ^ 2 / 2) * (|(aSeq s2 kk).1| * √s2) := by
      have e1 : |(aSeq s2 kk).1| * √s2 = Real.sin x := by
        rw [← abs_of_pos hs, ← abs_mul, htrig, abs_of_nonneg hsinx]
      rw [e1]
      calc (2 * kk + 1 : ℝ) * √s2 ≤ (2 * kk + 1) * Real.arcsin (√s2) :=
            mul_le_mul_of_nonneg_left hθs (by positivity)
        _ ≤ (1 + x ^ 2 / 2) * Real.sin x := x_le_sin_mul x hxpos hx1
    have : (2 * kk + 1 : ℝ) * √s2 ≤ ((1 + x ^ 2 / 2) * |(aSeq s2 kk).1|) * √s2 := by
      linarith [key]
    exact le_of_mul_le_mul_right this hs

end

end QCertBench.VTAAPORT
