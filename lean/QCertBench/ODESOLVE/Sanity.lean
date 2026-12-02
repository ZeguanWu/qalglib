import QCertBench.ODESOLVE.Statement
import QCertBench.ODETAYLORLS.Sanity
import QCertBench.ODETAYLORLS.System

/-!
# ODESOLVE: sanity checks

Not part of the proof. They show that the hypotheses of each claim can hold together:

* **Lemma 8** (`lemma8_hyps`, `lemma8_register`): for every `n` and all norms `ax, ab ≥ 0` there are
  oracles of Lemma 8 for vectors with these norms (the identity, for `x_in = ax|0⟩`, `b = ab|0⟩`), and
  for all `m, k, p` a first register of `r = d + 1` qubits holds the labels.
* **Lemmas 13–15** (`lemma13_hyps`, `lemma14_hyps`): unit vectors in `ℂ¹`.
* **Sparsity** (`sparsity_hyps`): the identity matrix on `ℂ¹` with `s = k = 1`.
* **Parameters** (`parameters_hyps`): `Ω = 70`.
* **Correctness** (`correctness_hyps`, `exists_close`; after the review, `correctness_hyps_range` and
  `exists_close_b`): ODETAYLORLS's example (`N = 1`, `A = 0`,
  `V = 1`, `λ = 0`, `x_in = e₀`, `b = 0`) with `T = 1`, `ε = 1/2` and the exact values as the known
  bounds; and for every `m, k`, a unit vector within `δ ≥ 0` of `|x̃⟩` exists (the solution `|x⟩` is
  nonzero when `x_in ≠ 0`, by ODETAYLORLS's `nonsingular`). Added after the review (Astra's note N1, 2026-11-13):
  every `T > 0`, also with `x_in = 0`, `b = e₀`, and a unit vector within `δ` for `b ≠ 0`, `h ≠ 0`.
-/

namespace QCertBench.ODESOLVE.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.ODETAYLORLS QCertBench.ODESOLVE
open QCertBench.ODETAYLORLS.Sanity (e0 odeSol_example phiInt_zero)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Lemma 8 -/

lemma norm_ket {n : ℕ} (x : Qubits n) : ‖ket x‖ = 1 := by
  simp [ket]

/-- The identity is an oracle of Lemma 8 for `ax|0⟩`, with either control value. -/
lemma isPrepOracle_one {n : ℕ} (on off : Fin 2) (ax : ℝ) (hax : 0 ≤ ax) :
    IsPrepOracle on off (1 : Op (1 + n)) ((ax : ℂ) • ket fun _ => 0) ∧
      ‖((ax : ℂ) • ket fun _ => 0 : State n)‖ = ax := by
  have hn : ‖((ax : ℂ) • ket fun _ => 0 : State n)‖ = ax := by
    rw [norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_of_nonneg hax]
  refine ⟨⟨one_mem _, fun φ => by simp [act], ket fun _ => 0, norm_ket _, by rw [hn], by simp [act]⟩,
    hn⟩

/-- **The hypotheses of Lemma 8 on the oracles hold** for every `n` and all norms `ax, ab ≥ 0`. -/
theorem lemma8_hyps (n : ℕ) (ax ab : ℝ) (hax : 0 ≤ ax) (hab : 0 ≤ ab) :
    ∃ (Ox Ob : Op (1 + n)) (xin b : State n),
      IsPrepOracle 0 1 Ox xin ∧ IsPrepOracle 1 0 Ob b ∧ ‖xin‖ = ax ∧ ‖b‖ = ab :=
  ⟨1, 1, _, _, (isPrepOracle_one 0 1 ax hax).1, (isPrepOracle_one 1 0 ab hab).1,
    (isPrepOracle_one 0 1 ax hax).2, (isPrepOracle_one 1 0 ab hab).2⟩

/-- **A first register for every `m, k, p`**: `r = d + 1` qubits hold the `d + 1` labels. -/
theorem lemma8_register (m k p : ℕ) : dim m k p ≤ 2 ^ dim m k p :=
  Nat.lt_two_pow_self.le

/-- The numerical hypotheses of Lemma 8 for `ax = 1`. -/
theorem lemma8_numeric (m : ℕ) (h ab : ℝ) : 0 < (1 : ℝ) ^ 2 + m * h ^ 2 * ab ^ 2 := by
  positivity

/-! ## Lemmas 13–15 -/

lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

/-- **The hypotheses of Lemma 13 hold together.** -/
theorem lemma13_hyps : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ ‖e0‖ ∧ ‖e0 - e0‖ ≤ 0 := by
  simp [norm_e0]

/-- **The hypotheses of Lemmas 14–15 hold together** (all four vectors `e₀`, `α = β = 1`, `δ = 0`). -/
theorem lemma14_hyps :
    ‖e0‖ = 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖twoBlock 1 e0 e0 - twoBlock 1 e0 e0‖ ≤ 0 ∧
      (0 : ℝ) < 1 := by
  refine ⟨norm_e0, ⟨zero_le_one, le_rfl⟩, by simp, one_pos⟩

/-! ## Sparsity and the parameters -/

/-- **The hypotheses of the sparsity claim hold** for `M = 1` on `ℂ¹`, `s = k = 1`. -/
theorem sparsity_hyps :
    (∀ a : Fin 1, (Finset.univ.filter fun a' => (1 : Matrix (Fin 1) (Fin 1) ℂ) a a' ≠ 0).card ≤ 1) ∧
      (∀ a' : Fin 1, (Finset.univ.filter fun a => (1 : Matrix (Fin 1) (Fin 1) ℂ) a a' ≠ 0).card ≤ 1) :=
  ⟨fun _ => (Finset.card_filter_le _ _).trans (by simp),
    fun _ => (Finset.card_filter_le _ _).trans (by simp)⟩

/-- **The hypothesis of the parameter claim holds** at `Ω = 70`. -/
theorem parameters_hyps : (70 : ℝ) ≤ 70 := le_rfl

/-! ## Correctness -/

variable {N : ℕ}

lemma norm_nrm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : E} (hv : v ≠ 0) :
    ‖nrm v‖ = 1 := by
  rw [nrm, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma rhs_first (m k p : ℕ) (h : ℝ) (xin b : EuclideanSpace ℂ (Fin N)) (a : Fin N) :
    (rhs m k p h xin b).ofLp (⟨0, by unfold dim; omega⟩, a) = xin.ofLp a := by
  simp [rhs]

/-- If the solution `|x⟩` is `0`, so is the right-hand side (`C_{m,k,p}(Ah)` is invertible). -/
lemma rhs_eq_zero_of_sol {m k p : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {h : ℝ}
    {xin b : EuclideanSpace ℂ (Fin N)} (hs : sol m k p A h xin b = 0) : rhs m k p h xin b = 0 := by
  have hC := (Matrix.isUnit_iff_isUnit_det _).mp (nonsingular N m k p ((h : ℂ) • A))
  have : toEuclideanCLM (𝕜 := ℂ) (cMat m k p ((h : ℂ) • A)) (sol m k p A h xin b) =
      rhs m k p h xin b := by
    rw [sol, ← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _ hC, map_one,
      one_apply_eq_self]
  rw [← this, hs, map_zero]

/-- The solution `|x⟩` of the linear system is nonzero when `x_in ≠ 0`. -/
lemma sol_ne_zero (m k p : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ)
    (xin b : EuclideanSpace ℂ (Fin N)) (hx : xin ≠ 0) : sol m k p A h xin b ≠ 0 := by
  intro hs
  have hz := rhs_eq_zero_of_sol hs
  apply hx
  ext a
  have := rhs_first m k p h xin b a
  rw [hz] at this
  simpa using this.symm

/-- **A unit vector within `δ` of `|x̃⟩` exists** for every `m, k`, every `A`, `h`, `b`, `x_in ≠ 0`, and
`ε, ḡ ≥ 0`. -/
theorem exists_close (m k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ)
    (xin b : EuclideanSpace ℂ (Fin N)) (hx : xin ≠ 0) (ε gb : ℝ) (hε : 0 ≤ ε) (hg : 0 ≤ gb) :
    ∃ x' : EuclideanSpace ℂ (Fin (dim m k m) × Fin N),
      ‖x'‖ = 1 ∧ ‖x' - nrm (sol m k m A h xin b)‖ ≤ deltaP ε gb m :=
  ⟨nrm (sol m k m A h xin b), norm_nrm (sol_ne_zero m k m A h xin b hx), by
    rw [sub_self, norm_zero, deltaP]; positivity⟩

lemma odeSol_const (t : ℝ) : odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 t = e0 := by
  simp [odeSol, phiInt_zero]

/-- **The hypotheses of the correctness claim hold together** for `N = 1`, `A = 0`, `V = 1`, `λ = 0`,
`x_in = e₀`, `b = 0`, `T = 1`, `ε = 1/2`, with the exact values `Λ = ‖A‖`, `κ̄ = κ_V`, `ḡ = g`,
`ν = ‖x(T)‖`; and `ḡ ≥ 0`, so `exists_close` applies. -/
theorem correctness_hyps :
    IsUnit (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      (0 : Matrix (Fin 1) (Fin 1) ℂ) = 1 * diagonal (fun _ => (0 : ℂ)) * (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ ∧
      (∀ i : Fin 1, ((fun _ => (0 : ℂ)) i).re ≤ 0) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) ≤ 1 / 2 ∧ 0 < ‖odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 1‖ ∧
      0 ≤ gRatio (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 1 ∧ e0 ≠ 0 := by
  have he0 : e0 ≠ 0 := fun h => by simpa [h] using norm_e0
  refine ⟨isUnit_one, by simp, fun _ => by simp, one_pos, by norm_num, le_rfl, ?_, ?_, he0⟩
  · rw [odeSol_const, norm_e0]
    exact one_pos
  · exact Real.sSup_nonneg fun x ⟨t, _, ht⟩ => ht ▸ by positivity

/-! ## Added after the review (Astra's note N1, 2026-11-13): every `T > 0`, and `x_in = 0`, `b ≠ 0` -/

lemma rhs_second (m k p : ℕ) (hm : 0 < m) (h : ℝ) (xin b : EuclideanSpace ℂ (Fin N)) (a : Fin N) :
    (rhs m k p h xin b).ofLp
        (⟨1, by have := Nat.mul_pos hm (by omega : 0 < k + 1); unfold dim; omega⟩, a) = (h : ℂ) * b.ofLp a := by
  simp only [rhs, WithLp.ofLp_toLp, one_ne_zero, ite_false, zero_add]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [ite_eq_right]
    intro he
    have : i * (k + 1) = 0 := by omega
    rcases Nat.mul_eq_zero.1 this with h1 | h1 <;> omega
  · intro h0
    exact absurd (Finset.mem_range.2 hm) h0

/-- The solution `|x⟩` is nonzero when `m ≥ 1`, `h ≠ 0` and `b ≠ 0` (also for `x_in = 0`). -/
lemma sol_ne_zero_b (m k p : ℕ) (hm : 0 < m) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (hh : h ≠ 0)
    (xin b : EuclideanSpace ℂ (Fin N)) (hb : b ≠ 0) : sol m k p A h xin b ≠ 0 := by
  intro hs
  have hz := rhs_eq_zero_of_sol hs
  apply hb
  ext a
  have := rhs_second m k p hm h xin b a
  rw [hz] at this
  simpa [hh] using this.symm

/-- **A unit vector within `δ` of `|x̃⟩` exists** for every `m ≥ 1`, `k`, `A`, `x_in`, `h ≠ 0` (in `Correctness`,
`h = T/m > 0`), `b ≠ 0`, and `ε, ḡ ≥ 0`. -/
theorem exists_close_b (m k : ℕ) (hm : 0 < m) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (hh : h ≠ 0)
    (xin b : EuclideanSpace ℂ (Fin N)) (hb : b ≠ 0) (ε gb : ℝ) (hε : 0 ≤ ε) (hg : 0 ≤ gb) :
    ∃ x' : EuclideanSpace ℂ (Fin (dim m k m) × Fin N),
      ‖x'‖ = 1 ∧ ‖x' - nrm (sol m k m A h xin b)‖ ≤ deltaP ε gb m :=
  ⟨nrm (sol m k m A h xin b), norm_nrm (sol_ne_zero_b m k m hm A h hh xin b hb), by
    rw [sub_self, norm_zero, deltaP]; positivity⟩

lemma odeSol_b (t : ℝ) : odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 e0 t = (t : ℂ) • e0 := by
  rw [odeSol, phiInt_zero]
  ext i
  fin_cases i
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- **The hypotheses of the correctness claim that involve `T` hold for every `T > 0`**, for `N = 1`, `A = 0`,
`V = 1`, `λ = 0`, both with `x_in = e₀, b = 0` (`x(t) = e₀`) and with `x_in = 0, b = e₀` (`x(t) = te₀`); the
others (`IsUnit V`, `A = V diag(λ) V⁻¹`, `Re λ ≤ 0`, `0 < ε ≤ 1/2`, the exact bounds `Λ = ‖A‖`, `κ̄ = κ_V`,
`ḡ = g`, `ν = ‖x(T)‖`) are those of `correctness_hyps` and hold for every `ε ∈ (0, 1/2]`. With `ḡ = g ≥ 0`,
`exists_close` and `exists_close_b` give the vector `x′` in both cases. -/
theorem correctness_hyps_range (T : ℝ) (hT : 0 < T) :
    0 < ‖odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 T‖ ∧ 0 < ‖odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 e0 T‖ ∧
      0 ≤ gRatio (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 T ∧ 0 ≤ gRatio (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 e0 T := by
  refine ⟨?_, ?_, Real.sSup_nonneg fun x ⟨t, _, ht⟩ => ht ▸ by positivity,
    Real.sSup_nonneg fun x ⟨t, _, ht⟩ => ht ▸ by positivity⟩
  · rw [odeSol_const, norm_e0]
    exact one_pos
  · rw [odeSol_b, norm_smul, Complex.norm_real, norm_e0, mul_one, Real.norm_of_nonneg hT.le]
    exact hT

end

end QCertBench.ODESOLVE.Sanity
