import QCertBench.LCUCW.Theorem3

/-!
# LCUCW: the printed steps (9) and (10) fail

On `n = 0`, `k = 2`, `C = (50, 50, −1)`, `U = (1, i, 1)`, `ψ = |⟩` (`Δ = √2`, `κ = 100`,
`‖C‖₁ = 101`, `V = 49 + 50i`, `A = (1 + i)/2`, `B = 1`), Theorem 3's algorithm has

* success probability `‖Vψ‖²/‖C‖₁² = 4901/10201`,
* `P₋ = κ‖(A + B)ψ‖²/(κ+1)² = 100 · (5/2)/10201 = 250/10201`,
* `P₊ = 1 − 5151/10201 = 50/101`,

so `P₋/(p₀ + P₋) = 250/5151 > 400/10201 = 4κ/(κ+1)²` ((9) read conditionally fails) and
`P₊ > 200/10201 = (k − 1)Δ²κ/(κ+1)²` (the middle of (10) fails). `theorem3_formulas` gives the three
probabilities for any instance.
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCU2
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The three probabilities of Theorem 3's algorithm. -/
theorem theorem3_formulas {n k : ℕ} (C : Fin (k + 1) → ℝ) (U : Fin (k + 1) → Op n) (Δ : ℝ)
    (hC : ∀ q, C q ≠ 0) (hU : ∀ q, U q ∈ unitaryGroup (Qubits n) ℂ)
    (hΔ : ∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ Δ) (hpos : ∃ q, 0 < C q) (hneg : ∃ q, C q < 0)
    (ψ : State n) (hψ : ‖ψ‖ = 1) :
    prob (meas3 C U) (act (algo C U) (input C U ψ)) 0 = ‖act (vOp C U) ψ‖ ^ 2 / cNorm C ^ 2 ∧
    prob (meas3 C U) (act (algo C U) (input C U ψ)) 1 =
      kappa C / (kappa C + 1) ^ 2 * ‖act (aOp C U + bOp C U) ψ‖ ^ 2 ∧
    prob (meas3 C U) (act (algo C U) (input C U ψ)) 0 +
        prob (meas3 C U) (act (algo C U) (input C U ψ)) 1 +
        prob (meas3 C U) (act (algo C U) (input C U ψ)) 2 = 1 := by
  obtain ⟨hκ, hWA, hWB, hbA, hbB, hc, hV, hAn, hBn, hlen, hbndA, hbndB⟩ :=
    theorem3_data C U Δ hC hU hΔ hpos hneg
  have hkk : (aLen C U : ℝ) + bLen C U + 1 = k := by exact_mod_cast hlen
  obtain ⟨-, -, -, h4⟩ := twoChainMain (m := n) (jA := aLen C U) (jB := bLen C U) hκ hWA hWB hbA
    hbB hc hV hAn hBn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hkk hbndA hbndB
  obtain ⟨-, h1, hsum⟩ := twoChain_probs (m := n) (jA := aLen C U) (jB := bLen C U) hκ hWA hWB hbA
    hbB ψ hψ
  exact ⟨(h4 ψ hψ).2.2.2.1, h1, hsum⟩

/-! ## The instance -/

lemma cEx_ne : ∀ q, cEx q ≠ 0 := by
  intro q
  fin_cases q <;> norm_num [cEx]

lemma I_smul_one_mem : Complex.I • (1 : Op 0) ∈ unitaryGroup (Qubits 0) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, mul_one,
    smul_smul, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

lemma uEx_mem : ∀ q, uEx q ∈ unitaryGroup (Qubits 0) ℂ := by
  intro q
  fin_cases q
  · exact one_mem _
  · exact I_smul_one_mem
  · exact one_mem _

lemma norm_le_sqrt_two {z : ℂ} (h : Complex.normSq z = 2) : ‖z‖ ≤ Real.sqrt 2 := by
  have h2 : ‖z‖ ^ 2 ≤ 2 := by rw [Complex.sq_norm, h]
  have := Real.abs_le_sqrt h2
  rwa [abs_of_nonneg (norm_nonneg z)] at this

lemma d01 : ‖(1 : Op 0) - Complex.I • 1‖ ≤ Real.sqrt 2 := by
  rw [show (1 : Op 0) - Complex.I • 1 = (1 - Complex.I) • 1 by rw [sub_smul, one_smul], norm_smul,
    norm_one, mul_one]
  refine norm_le_sqrt_two ?_
  rw [Complex.normSq_apply]
  simp
  norm_num

lemma d10 : ‖Complex.I • (1 : Op 0) - 1‖ ≤ Real.sqrt 2 := by
  rw [show Complex.I • (1 : Op 0) - 1 = (Complex.I - 1) • 1 by rw [sub_smul, one_smul], norm_smul,
    norm_one, mul_one]
  refine norm_le_sqrt_two ?_
  rw [Complex.normSq_apply]
  simp
  norm_num

lemma d00 : ‖(1 : Op 0) - 1‖ ≤ Real.sqrt 2 := by
  rw [sub_self, norm_zero]
  positivity

lemma uEx_close : ∀ q q', q ≠ q' → ‖uEx q - uEx q'‖ ≤ Real.sqrt 2 := by
  intro q q' h
  fin_cases q <;> fin_cases q'
  · exact absurd rfl h
  · exact d01
  · exact d00
  · exact d10
  · exact absurd rfl h
  · exact d10
  · exact d00
  · exact d01
  · exact absurd rfl h

lemma kappa_cEx : kappa cEx = 100 := by
  simp [kappa, cEx, Fin.sum_univ_three]
  norm_num

lemma cNorm_cEx : cNorm cEx = 101 := by
  simp [cNorm, cEx, Fin.sum_univ_three]
  norm_num

lemma vOp_ex : vOp cEx uEx = (((49 : ℝ) : ℂ) + ((50 : ℝ) : ℂ) * Complex.I) • (1 : Op 0) := by
  rw [vOp, Fin.sum_univ_three]
  show ((50 : ℝ) : ℂ) • (1 : Op 0) + ((50 : ℝ) : ℂ) • (Complex.I • 1) + ((-1 : ℝ) : ℂ) • 1 = _
  push_cast
  module

lemma sP_ex : sP cEx = 100 := by
  rw [sP, Fin.sum_univ_three]
  show (if 0 < (50 : ℝ) then (50 : ℝ) else 0) + (if 0 < (50 : ℝ) then (50 : ℝ) else 0) +
    (if 0 < (-1 : ℝ) then (-1 : ℝ) else 0) = 100
  norm_num

lemma sN_ex : sN cEx = 1 := by
  rw [sN, Fin.sum_univ_three]
  show (if (50 : ℝ) < 0 then |(50 : ℝ)| else 0) + (if (50 : ℝ) < 0 then |(50 : ℝ)| else 0) +
    (if (-1 : ℝ) < 0 then |(-1 : ℝ)| else 0) = 1
  norm_num

lemma vP_ex : vP cEx uEx = ((50 : ℂ) + 50 * Complex.I) • (1 : Op 0) := by
  rw [vP, Fin.sum_univ_three]
  show (if 0 < (50 : ℝ) then ((50 : ℝ) : ℂ) • (1 : Op 0) else 0) +
    (if 0 < (50 : ℝ) then ((50 : ℝ) : ℂ) • (Complex.I • (1 : Op 0)) else 0) +
    (if 0 < (-1 : ℝ) then ((-1 : ℝ) : ℂ) • (1 : Op 0) else 0) = _
  rw [if_pos (by norm_num), if_pos (by norm_num), if_neg (by norm_num)]
  push_cast
  module

lemma vN_ex : vN cEx uEx = (1 : ℂ) • (1 : Op 0) := by
  rw [vN, Fin.sum_univ_three]
  show (if (50 : ℝ) < 0 then ((|(50 : ℝ)| : ℝ) : ℂ) • (1 : Op 0) else 0) +
    (if (50 : ℝ) < 0 then ((|(50 : ℝ)| : ℝ) : ℂ) • (Complex.I • (1 : Op 0)) else 0) +
    (if (-1 : ℝ) < 0 then ((|(-1 : ℝ)| : ℝ) : ℂ) • (1 : Op 0) else 0) = _
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
  simp

lemma aOp_add_bOp_ex :
    aOp cEx uEx + bOp cEx uEx = (((3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) • (1 : Op 0) := by
  rw [aOp, bOp, sP_ex, sN_ex, vP_ex, vN_ex]
  push_cast
  module

lemma norm_act_scalar (z : ℂ) : ‖act (z • (1 : Op 0)) (ket 0)‖ ^ 2 = Complex.normSq z := by
  rw [act_smul, act_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, norm_smul,
    norm_ket, mul_one, Complex.sq_norm]

theorem proofSteps : ProofSteps := by
  obtain ⟨hp0, hp1, hsum⟩ := theorem3_formulas (k := 2) cEx uEx (Real.sqrt 2) cEx_ne uEx_mem
    uEx_close ⟨0, by norm_num [cEx]⟩ ⟨2, by norm_num [cEx]⟩ (ket 0) (norm_ket 0)
  rw [vOp_ex, norm_act_scalar, Complex.normSq_add_mul_I, cNorm_cEx] at hp0
  rw [aOp_add_bOp_ex, norm_act_scalar, Complex.normSq_add_mul_I, kappa_cEx] at hp1
  have hp2 : prob (meas3 cEx uEx) (act (algo cEx uEx) (input cEx uEx (ket 0))) 2 =
      1 - prob (meas3 cEx uEx) (act (algo cEx uEx) (input cEx uEx (ket 0))) 0 -
        prob (meas3 cEx uEx) (act (algo cEx uEx) (input cEx uEx (ket 0))) 1 := by
    linarith
  refine ⟨cEx_ne, uEx_mem, uEx_close, kappa_cEx, ?_, ?_⟩
  · rw [hp0, hp1, kappa_cEx]
    norm_num
  · rw [hp2, hp0, hp1, kappa_cEx, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

end

end QCertBench.LCUCW
