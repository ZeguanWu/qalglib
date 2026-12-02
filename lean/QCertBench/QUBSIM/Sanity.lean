import QCertBench.QUBSIM.Main
import QCertBench.QUBITIZATION.Sanity
import QCertBench.LCUEXACT.Sanity

/-!
# QUBSIM: sanity checks

1. **The hypotheses of `Theorem1` hold together, for every `a, s`** (`hyps_hold`): `Ĝ = I`, `Û = I`,
   `Ĥ = I`. With an eigenvalue `|λ| < 1` (`hyps_eigenvalue`): item `QUBITIZATION`'s reflection.
2. **The hypotheses of `Corollary16` hold together, for every `b, s`** (`hyps_corollary16`), and
   for every public norm `w > 0` (`hyps_corollary16_norm`).
3. **The conclusion is not trivial** (`not_simulates_one`): the identity does not simulate
   `e^{−iĤt}` for `Ĥ = I`, `t = π`, `ε = 1/8`.
4. **`Q`**: `degreeQ_zero` (`t = 0` gives `Q = 1`); `degreeQ_example` (`t = 6/5`, `ε = 4/5` gives
   `Q = 2`, so `|t| > Q − 1`: LC (17) of item `JACOBIANGER` does not apply, QUBSIM-6).
5. **Eqs. (32), (34)**: `printed_sign_false` refutes the printed sign at `t = 1`, `q = 3`, `λ = 1`
   (QUBSIM-3).
6. **The additive `1` in `QBound`** (`additive_one_needed`): no `C` gives
   `Q ≤ C(|t| + log(1/ε))` for all `t` and `0 < ε < 1` (`ITEM.md`, D4).
7. **What controlled-`Ŵ` is** (`eval_cA_cR`): the two parts of each step are controlled-`Ŵ`, for
   the operator of Theorem 2's program (`ITEM.md`, D2).
-/

namespace QCertBench.QUBSIM.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QUBITIZATION QCertBench.Query
open QCertBench.QUBSIM
open scoped Nat

noncomputable section

/-! ## 1. The hypotheses -/

/-- All hypotheses of `Theorem1` hold together, for every `a, s`. -/
theorem hyps_hold (a s : ℕ) :
    IsStandardForm (1 : Op s) (1 : Op a) (1 : Op (a + s)) ∧ (1 : Op s).IsHermitian :=
  ⟨(QUBITIZATION.hyps_all a s).2.2.2.2.2.2, isHermitian_one⟩

/-- With an eigenvalue `|λ| < 1`: one ancilla qubit, no system qubit, the reflection
`[[λ, √(1−λ²)], [√(1−λ²), −λ]]`. -/
theorem hyps_eigenvalue {l : ℝ} (h1 : -1 ≤ l) (h2 : l ≤ 1) :
    IsStandardForm (a := 1) (s := 0) (scalarH l) 1 (reflU l) ∧ (scalarH l).IsHermitian ∧
      act (scalarH l) (ket 0) = (l : ℂ) • ket 0 := by
  obtain ⟨-, -, -, h4, -, h6, h7⟩ := hyps_reflection h1 h2
  exact ⟨h7, h4, h6⟩

/-! ## 2. Corollary 16 -/

/-- All hypotheses of `Corollary16` hold together, for every `b, s`, with `Ĥ = I`, one term. -/
theorem hyps_corollary16 (b s : ℕ) :
    (1 : ℕ) ≤ 2 ^ b ∧ (∀ i : Fin 1, 0 ≤ (fun _ : Fin 1 => (1 : ℝ)) i) ∧
      (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 ∧
      (∀ i : Fin 1, (fun _ : Fin 1 => (1 : Op s)) i ∈ unitaryGroup (Qubits s) ℂ) ∧
      (1 : Op b) ∈ unitaryGroup (Qubits b) ℂ ∧
      act (1 : Op b) (ket 0) = LCUEXACT.prepState b (fun _ : Fin 1 => (1 : ℝ)) ∧
      LCUEXACT.normOne (fun _ : Fin 1 => (1 : ℝ)) = 1 ∧
      (LCUEXACT.lcu (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : Op s))).IsHermitian := by
  refine ⟨Nat.one_le_two_pow, fun _ => zero_le_one, ?_, fun _ => one_mem _, one_mem _, ?_, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h 0)
  · rw [act_one_apply, LCUEXACT.prepState_one (a := fun _ => 1) one_pos]
  · simp [LCUEXACT.normOne]
  · simp [LCUEXACT.lcu, isHermitian_one]

/-- The hypotheses of `Corollary16` hold for every public norm `w > 0` (Astra's note N5 of
2026-10-31): one term of weight `w`, `V = I`, `A = I`. -/
theorem hyps_corollary16_norm (b s : ℕ) {w : ℝ} (hw : 0 < w) :
    (1 : ℕ) ≤ 2 ^ b ∧ (∀ i : Fin 1, 0 ≤ (fun _ : Fin 1 => w) i) ∧
      (fun _ : Fin 1 => w) ≠ 0 ∧
      (1 : Op b) ∈ unitaryGroup (Qubits b) ℂ ∧
      act (1 : Op b) (ket 0) = LCUEXACT.prepState b (fun _ : Fin 1 => w) ∧
      LCUEXACT.normOne (fun _ : Fin 1 => w) = w ∧
      (LCUEXACT.lcu (fun _ : Fin 1 => w) (fun _ : Fin 1 => (1 : Op s))).IsHermitian := by
  refine ⟨Nat.one_le_two_pow, fun _ => hw.le, ?_, one_mem _, ?_, ?_, ?_⟩
  · intro h
    exact hw.ne' (congrFun h 0)
  · rw [act_one_apply, LCUEXACT.prepState_one (a := fun _ => w) hw]
  · simp [LCUEXACT.normOne, abs_of_pos hw]
  · simp only [LCUEXACT.lcu, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
    simp

/-! ## 3. The conclusion -/

/-- The identity does not simulate `e^{−iĤt}` for `Ĥ = I`, `t = π`, `ε = 1/8`: its error is `2`. -/
theorem not_simulates_one (n s : ℕ) :
    ¬ Simulates (1 : Op (n + s)) (1 : Op s) Real.pi (1 / 8) := by
  intro h
  have hψ : ‖(ket 0 : State s)‖ = 1 := norm_ket 0
  obtain ⟨-, -, h3⟩ := h (ket 0) hψ
  have hb : block (1 : Op (n + s)) = (1 : Op s) := sig_one (norm_ket 0)
  have he : act (evolution (1 : Op s) Real.pi) (ket 0) = -(ket 0 : State s) := by
    have hv : act (1 : Op s) (ket 0) = ((1 : ℝ) : ℂ) • (ket 0 : State s) := by
      rw [act_one_apply]
      simp
    rw [act_evolution hv]
    have : -(Complex.I * (Real.pi : ℂ)) * ((1 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hb, AA.act_sub, _root_.sub_apply, act_one_apply, he, sub_neg_eq_add, ← two_smul ℂ,
    norm_smul, hψ] at h3
  norm_num at h3

/-! ## 4. `Q` -/

theorem degreeQ_zero {ε : ℝ} (hε : 0 < ε) : degreeQ 0 ε = 1 := by
  obtain ⟨h1, -, h3⟩ := qSpec 0 ε hε
  refine le_antisymm (h3 1 le_rfl ?_) h1
  simpa [tailBound] using hε.le

theorem degreeQ_example : degreeQ (6 / 5) (4 / 5) = 2 ∧ (2 : ℝ) - 1 < |(6 / 5 : ℝ)| := by
  have ht : |(6 / 5 : ℝ)| = 6 / 5 := abs_of_pos (by norm_num)
  obtain ⟨h1, h2, h3⟩ := qSpec (6 / 5) (4 / 5) (by norm_num)
  refine ⟨le_antisymm (h3 2 (by norm_num) ?_) ?_, by rw [ht]; norm_num⟩
  · rw [tailBound, ht]
    norm_num [Nat.factorial]
  · by_contra hlt
    have he : degreeQ (6 / 5) (4 / 5) = 1 := by omega
    rw [he, tailBound, ht] at h2
    norm_num [Nat.factorial] at h2

/-! ## 5. The printed sign of Eqs. (32), (34) -/

/-- **QUBSIM-3**: with the printed `+i` on `C̃`, that is `Ã − i cTilde`, Eq. (34)'s bound fails at
`t = 1`, `q = 3`, `λ = 1`. The truncation with the printed sign is close to `e^{+i}`, not `e^{−i}`. -/
theorem printed_sign_false :
    ¬ ‖((aTilde 1 3 1 : ℝ) : ℂ) + Complex.I * ((-cTilde 1 3 1 : ℝ) : ℂ) -
        Complex.exp (-(Complex.I * (((1 : ℝ) * 1 : ℝ) : ℂ)))‖ ≤ tailBound 1 3 := by
  intro hp
  have hb : tailBound 1 3 = 1 / 12 := by
    norm_num [tailBound, Nat.factorial]
  have htr := truncation 1 3 (by norm_num) (by norm_num) 1 (by norm_num)
  rw [hb] at hp htr
  set A : ℂ := ((aTilde 1 3 1 : ℝ) : ℂ) with hA
  set c : ℝ := cTilde 1 3 1 with hc
  set E : ℂ := Complex.exp (-(Complex.I * (((1 : ℝ) * 1 : ℝ) : ℂ))) with hE
  have hconj : ‖A + Complex.I * ((-c : ℝ) : ℂ) - (starRingEnd ℂ) E‖ ≤ 1 / 12 := by
    have e : A + Complex.I * ((-c : ℝ) : ℂ) - (starRingEnd ℂ) E =
        (starRingEnd ℂ) (A + Complex.I * (c : ℂ) - E) := by
      simp [hA, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [e, Complex.norm_conj]
    exact htr
  have hdiff : ‖E - (starRingEnd ℂ) E‖ ≤ 1 / 6 := by
    have e : E - (starRingEnd ℂ) E = (A + Complex.I * ((-c : ℝ) : ℂ) - (starRingEnd ℂ) E) -
        (A + Complex.I * ((-c : ℝ) : ℂ) - E) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hE1 : E - (starRingEnd ℂ) E = -(2 * Complex.I * ((Real.sin 1 : ℝ) : ℂ)) := by
    have e1 : E = Complex.exp (((-1 : ℝ) : ℂ) * Complex.I) := by
      rw [hE]
      congr 1
      push_cast
      ring
    rw [e1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hs : 3 / 4 < Real.sin 1 := by
    have := Real.sin_gt_sub_cube (x := 1) one_pos
    norm_num at this ⊢
    linarith
  rw [hE1, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at hdiff
  norm_num at hdiff
  linarith

/-! ## 6. The additive `1` -/

theorem additive_one_needed :
    ¬ ∃ C : ℝ, ∀ t ε : ℝ, 0 < ε → ε < 1 →
      (degreeQ t ε : ℝ) ≤ C * (|t| + Real.log (1 / ε)) := by
  rintro ⟨C, hC⟩
  set D : ℝ := max C 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  set ε : ℝ := Real.exp (-(1 / (2 * D))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := by
    rw [hε, Real.exp_lt_one_iff]
    have : 0 < 1 / (2 * D) := by positivity
    linarith
  have h := hC 0 ε hε0 hε1
  rw [degreeQ_zero hε0, abs_zero, zero_add, one_div ε, Real.log_inv, hε, Real.log_exp, neg_neg] at h
  have h1 : C * (1 / (2 * D)) ≤ D * (1 / (2 * D)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : D * (1 / (2 * D)) = 1 / 2 := by
    field_simp
  rw [Nat.cast_one] at h
  linarith

/-! ## 7. Controlled-`Ŵ` -/

/-- The two parts of a step are controlled-`Ŵ` for Theorem 2's `Ŵ`, with no doubly controlled `Û`
and no controlled-`Ĝ`. -/
theorem eval_cA_cR {a s : ℕ} {G : Op a} {U : Op (a + s)} (hG : G ∈ unitaryGroup (Qubits a) ℂ)
    (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    Program.eval (boxes G U) (cA a s ++ cR a s) =
      controlled ((thm2Prog a s).eval (boxes G U)) := by
  rw [AA.Program.eval_append, eval_cR hG, eval_cA G hU, eval_thm2Prog hG, iterate_eq, controlled_mul]

end

end QCertBench.QUBSIM.Sanity
