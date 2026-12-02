import QCertBench.QDLBM.Statement
import QCertBench.DLBMINEXACT.Sanity

/-!
# QDLBM: sanity checks

* **The exact solver** `Δȳ = M⁻¹v/‖M⁻¹v‖₂` (`E^Q = 0`) meets Proposition 3.4's accuracy at every
  state (`exact_accurate`), so the accuracy hypothesis can hold in every iteration.
* **The hypotheses can hold together.**
  - `Thm38Loop`: item CENTRALPATH's `n = 1` instance (`A = (1)`, `b = 1`, `c = 2`) at the center
    `s⁰ = 1`, `μ⁰ = 1`, with `y⁰ = 1`, `ζ = 1/2` (so the loop runs) and the exact solver
    (`thm38_hyps`).
  - `Prop34` with `Δy ≠ 0`: the same instance at `s = 1/2`, `μ = 1` (`Δs = 1/4`), with the exact
    output (`prop34_hyps`).
  - `Lemma35`: `M = (1)`, `u = v = 1`, `γ₁ = 0`, `γ₂ = 1/2` (`lemma35_hyps`).
  - `Eq3`: any `Δȳ ≠ 0`, such as `Δȳ = 1` (`eq3_hyps`).
* **Lemma 3.11 is false as printed** (`lemma311Base_false`; QDLBM24 §3.3, p. 18). Its case `k = 1`
  says that `s⁽¹⁾`, the output of Algorithm 2 run with `ζ = ζ̂`, has `δ(s⁽¹⁾, ζ̂) ≤ 0.5`. Take
  `n = m = 4`, `A = I`, `b = e`, `y⁰ = 0`, `c = s⁰ = (1/400)e`, `μ⁰ = 1/400` (so `δ(s⁰, μ⁰) = 0`) and
  `ζ̂ = 1/100`: since `nμ⁰ = ζ̂`, the loop `nμ > ζ̂` does not run, `s⁽¹⁾ = s⁰`, and
  `s⁻¹Δs = e − sb/ζ̂ = (3/4)e`, so `δ(s⁰, ζ̂) = 3/2`. The proof's step "`δ_IR(ŝ, ζ̂) ≤ 0.5` by the
  proof of Theorem 3.3" reads the stopping precision `ζ̂` as the final barrier parameter `μ̂`, but
  Algorithm 2 gives only `nμ̂ ≤ ζ̂`.
-/

namespace QCertBench.QDLBM

open Matrix QCertBench.CENTRALPATH QCertBench.DLBMINEXACT

noncomputable section

variable {m n : ℕ}

/-! ## The exact solver -/

/-- The exact solver: `Δȳ = M⁻¹v/‖M⁻¹v‖₂`, the case `E^Q = 0`. -/
def exactSolver : Solver m := fun _ M v => (1 / norm2 (M⁻¹ *ᵥ v)) • (M⁻¹ *ᵥ v)

theorem dybOf_exact (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) (p : Alg2State m n) :
    dybOf A b exactSolver k p = unitDy A b p.μ p.s := by
  simp only [dybOf, exactSolver, unitDy, newtonDy, mulVec_smul]

theorem qAcc_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) : 0 ≤ qAcc A s := by
  unfold qAcc
  positivity

theorem norm2_zero' : norm2 (0 : Fin m → ℝ) = 0 := by
  simp [norm2]

/-- The exact solver meets Proposition 3.4's accuracy at every state. -/
theorem exact_accurate (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ)
    (p : Alg2State m n) :
    norm2 (dybOf A b exactSolver k p - unitDy A b p.μ p.s) ≤ qAcc A p.s := by
  rw [dybOf_exact, sub_self, norm2_zero']
  exact qAcc_nonneg A p.s

/-! ## The hypotheses hold together -/

/-- `Thm38Loop`'s hypotheses at item CENTRALPATH's `n = 1` instance, with `ζ = 1/2`, the exact
solver, and a loop that runs. -/
theorem thm38_hyps :
    A1.rank = 1 ∧ (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      A1ᵀ *ᵥ (fun _ => 1) + (fun _ => 1) = c1 ∧ EntrywisePos (fun _ : Fin 1 => (1 : ℝ)) ∧
      proximity A1 b1 1 (fun _ => 1) ≤ 1 / 2 ∧
      (∀ θ k, norm2 (dybOf A1 b1 exactSolver k
          (alg2Run A1 b1 θ exactSolver (fun _ => 1) (fun _ => 1) 1 k) -
          unitDy A1 b1 (alg2Run A1 b1 θ exactSolver (fun _ => 1) (fun _ => 1) 1 k).μ
            (alg2Run A1 b1 θ exactSolver (fun _ => 1) (fun _ => 1) 1 k).s) ≤
        qAcc A1 (alg2Run A1 b1 θ exactSolver (fun _ => 1) (fun _ => 1) 1 k).s) ∧
      ∀ θ, (1 / 2 : ℝ) < ((1 : ℕ) : ℝ) *
        (alg2Run A1 b1 θ exactSolver (fun _ => 1) (fun _ => 1) 1 0).μ := by
  refine ⟨rank_A1, le_rfl, by norm_num, one_pos, le_rfl, ?_, fun _ => one_pos, ?_,
    fun θ k => exact_accurate _ _ _ _, fun θ => ?_⟩
  · funext i
    simp [A1, c1]
    norm_num
  · rw [proximity_center_1]
    norm_num
  · simp [alg2Run]
    norm_num

theorem newtonDy_sh_ne : newtonDy A1 b1 1 sh ≠ 0 := by
  intro h
  have h0 : newtonDs A1 b1 1 sh = 0 := by rw [newtonDs, h, mulVec_zero, neg_zero]
  rw [newtonDs_sh] at h0
  have := congrFun h0 0
  norm_num at this

/-- `Prop34`'s hypotheses with `Δy ≠ 0`. -/
theorem prop34_hyps :
    A1.rank = 1 ∧ (0 : ℝ) < 1 ∧ EntrywisePos sh ∧
      norm2 (unitDy A1 b1 1 sh - unitDy A1 b1 1 sh) ≤ qAcc A1 sh ∧ newtonDy A1 b1 1 sh ≠ 0 := by
  refine ⟨rank_A1, one_pos, sh_feasible.2, ?_, newtonDy_sh_ne⟩
  rw [sub_self, norm2_zero']
  exact qAcc_nonneg A1 sh

/-- `Lemma35`'s hypotheses. -/
theorem lemma35_hyps :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧ norm2 (fun _ : Fin 1 => (1 : ℝ)) = 1 ∧
      ∀ hM : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef,
        (0 : ℝ) ≤ 1 / 2 / Real.sqrt (condNum hM.isHermitian) := by
  refine ⟨Matrix.PosDef.one, by rw [norm2_fin_one]; norm_num, fun hM => ?_⟩
  positivity

/-- `Eq3`'s hypothesis `Δȳ ≠ 0`. -/
theorem eq3_hyps : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num at this

/-! ## Lemma 3.11 is false as printed -/

/-- **Lemma 3.11 at `k = 1`, as printed** (QDLBM24 p. 18): the output `s⁽¹⁾` of "Solve dual problem
with `ζ̂`", i.e. Algorithm 2 run with `ζ = ζ̂` under Theorem 3.8's hypotheses, satisfies
`δ(s⁽¹⁾, ζ̂) ≤ 0.5`. `K` is the stopping index of the loop `nμ > ζ̂`. -/
def Lemma311Base : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (ζh μ0 τ θ : ℝ)
    (y0 : Fin m → ℝ) (s0 : Fin n → ℝ) (solve : Solver m),
    A.rank = m → 1 ≤ n → 0 < ζh → 0 < μ0 → θ = 1 / (4 * Real.sqrt n) → τ ≤ 1 / 2 →
    Aᵀ *ᵥ y0 + s0 = c → EntrywisePos s0 → proximity A b μ0 s0 ≤ τ →
    (∀ k, ζh < (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 k).μ →
      norm2 (dybOf A b solve k (alg2Run A b θ solve y0 s0 μ0 k) -
          unitDy A b (alg2Run A b θ solve y0 s0 μ0 k).μ (alg2Run A b θ solve y0 s0 μ0 k).s) ≤
        qAcc A (alg2Run A b θ solve y0 s0 μ0 k).s) →
      ∀ K : ℕ, (∀ k < K, ζh < (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 k).μ) →
        (n : ℝ) * (alg2Run A b θ solve y0 s0 μ0 K).μ ≤ ζh →
          proximity A b ζh (alg2Run A b θ solve y0 s0 μ0 K).s ≤ 1 / 2

/-- `s⁰ = (1/400)e` in `ℝ⁴`. -/
abbrev s400 : Fin 4 → ℝ := fun _ => 1 / 400
/-- `b = e` in `ℝ⁴`. -/
abbrev e4 : Fin 4 → ℝ := fun _ => 1

theorem s400_pos : EntrywisePos s400 := fun _ => by norm_num

/-- `δ(s⁰, μ⁰) = 0`: `s⁰` is the `μ⁰`-center. -/
theorem proximity_s400_center : proximity (1 : Matrix (Fin 4) (Fin 4) ℝ) e4 (1 / 400) s400 = 0 := by
  have h : scaledStep (1 : Matrix (Fin 4) (Fin 4) ℝ) e4 (1 / 400) s400 = 0 := by
    funext j
    rw [scaledStep_one (by norm_num) e4 s400_pos j]
    norm_num
  rw [proximity, h, norm2_zero']

/-- `δ(s⁰, ζ̂) = 3/2` for `ζ̂ = 1/100`. -/
theorem proximity_s400_hat : proximity (1 : Matrix (Fin 4) (Fin 4) ℝ) e4 (1 / 100) s400 = 3 / 2 := by
  have h : scaledStep (1 : Matrix (Fin 4) (Fin 4) ℝ) e4 (1 / 100) s400 = fun _ => 3 / 4 := by
    funext j
    rw [scaledStep_one (by norm_num) e4 s400_pos j]
    norm_num
  rw [proximity, h, norm2]
  rw [show ∑ _j : Fin 4, (3 / 4 : ℝ) ^ 2 = (3 / 2) ^ 2 by simp; norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **Lemma 3.11 is false as printed** (QDLBM-3). -/
theorem lemma311Base_false : ¬ Lemma311Base := by
  intro h
  have hrank : (1 : Matrix (Fin 4) (Fin 4) ℝ).rank = 4 := by simp
  have key := h (1 : Matrix (Fin 4) (Fin 4) ℝ) e4 s400 (1 / 100) (1 / 400) (1 / 2)
    (1 / (4 * Real.sqrt ((4 : ℕ) : ℝ))) 0 s400 exactSolver hrank (by norm_num) (by norm_num)
    (by norm_num) rfl le_rfl (by simp) s400_pos (by rw [proximity_s400_center]; norm_num)
    (fun k _ => exact_accurate _ _ _ _) 0 (fun k hk => absurd hk (Nat.not_lt_zero k))
    (by norm_num [alg2Run])
  have h0 : (alg2Run (1 : Matrix (Fin 4) (Fin 4) ℝ) e4 (1 / (4 * Real.sqrt ((4 : ℕ) : ℝ)))
      exactSolver 0 s400 (1 / 400) 0).s = s400 := rfl
  rw [h0, proximity_s400_hat] at key
  norm_num at key

end

end QCertBench.QDLBM
