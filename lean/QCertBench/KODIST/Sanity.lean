import QCertBench.KODIST.Statement
import QCertBench.CIRCUIT.Main

/-!
# KODIST: sanity checks (not part of the proof)

* `estBits_extra`: with `δ = 1/9` the program has `3` estimate qubits beyond the precision bits.
* `trivial_synth`, `x_valueOracle`: the one-outcome code (`a = g = 0`, `P = 1`) and the value
  oracle `Y = X` on one value bit (`b = 1`, `c = 0`), which writes the code `1`.
* `theorem13_hyp_small`, `theorem13_hyp_large`, `theorem319_hyp`: with `y` constant, the
  hypotheses of each case of Theorems 1.3 and 3.19 hold together.
* `concentration_hyp`: for that code, `|1⟩` is itself an eigenvector of `𝒰` with eigenphase
  `α(y) = −2 arctan y ∈ (−π, π]`, so the hypotheses of `Concentration` hold.
-/

namespace QCertBench.KODIST.Sanity

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS QCertBench.KODIST Matrix
open scoped InnerProductSpace

noncomputable section

/-- The empty register `0 + 0` has one basis label. -/
instance uniqueQubits00 : Unique (Qubits (0 + 0)) :=
  ⟨⟨0⟩, fun x => funext fun i => absurd i.isLt (by omega)⟩

theorem angle_zero : angle 0 = 0 := by
  simp [angle]

/-- `⌈log₂(1/(2 · (1/9)) + 1/2)⌉ = ⌈log₂ 5⌉ = 3`. -/
theorem estBits_extra : ⌈Real.logb 2 (1 / (2 * (1 / 9 : ℝ)) + 1 / 2)⌉₊ = 3 := by
  have h5 : (1 / (2 * (1 / 9 : ℝ)) + 1 / 2) = 5 := by norm_num
  rw [h5, Nat.ceil_eq_iff (by norm_num)]
  constructor
  · rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num,
      Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num

/-- **The one-outcome synthesizer**: `a = g = 0`, `P = 1`, `p = 1`. -/
theorem trivial_synth : SynthWith 0 0 (1 : Op (0 + 0)) (fun _ => 1) (fun _ => ket 0) := by
  refine ⟨one_mem _, fun _ => zero_le_one, ?_, fun _ => ?_, ?_⟩
  · simp
  · simp [ket]
  · rw [act_one]
    simp only [Real.sqrt_one, Complex.ofReal_one, one_smul, Fintype.sum_unique, tensor_ket]
    rw [Subsingleton.elim (Fin.append (default : Qubits 0) (0 : Qubits 0)) (0 : Qubits (0 + 0))]
    rfl

/-- **The value oracle `Y = X`** on one value bit (`a = 0`, `b = 1`, `c = 0`): it writes the code
`1`. -/
theorem x_valueOracle :
    IsValueOracle 0 1 0 (Gate.X.mat : Op (0 + (1 + 0))) (fun _ => fun _ => 1) := by
  refine ⟨(gates_unitary 1 Gate.X).1, fun ℓ => ?_⟩
  rw [tensor_ket, tensor_ket, tensor_ket]
  have h0 : (Fin.append ℓ (0 : Qubits (1 + 0)) : Qubits (0 + (1 + 0))) = ![0] := by
    funext i
    fin_cases i
    rfl
  have h1 : (Fin.append ℓ (Fin.append (fun _ => (1 : Fin 2)) (0 : Qubits 0)) :
      Qubits (0 + (1 + 0))) = ![1] := by
    funext i
    fin_cases i
    rfl
  rw [h0, h1]
  exact gate_actions.2.1 0

/-- The values `y = dec ∘ code` of the one-outcome code with the value oracle `X`. -/
def decConst (t : ℝ) : Qubits 1 → ℝ :=
  fun v => if v 0 = 1 then t else 0

lemma mean_const (t : ℝ) :
    mean (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst t) fun _ => fun _ => 1) = t := by
  simp [mean, value, decConst]

lemma secondMoment_const (t : ℝ) :
    secondMoment (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst t) fun _ => fun _ => 1) = t ^ 2 := by
  simp [secondMoment, value, decConst]

/-- Theorem 1.3, case (i): `y = 0`, `ε = 1/4`. -/
theorem theorem13_hyp_small :
    IsSynthesizer 0 0 (1 : Op (0 + 0)) (fun _ => 1) ∧
      IsValueOracle 0 1 0 (Gate.X.mat : Op (0 + (1 + 0))) (fun _ => fun _ => 1) ∧
      secondMoment (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst 0) fun _ => fun _ => 1) ≤ 1 ∧
      |mean (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst 0) fun _ => fun _ => 1)| ≤
        (1 / 4 : ℝ) / 2 := by
  refine ⟨⟨_, trivial_synth⟩, x_valueOracle, ?_, ?_⟩
  · rw [secondMoment_const]
    norm_num
  · rw [mean_const]
    norm_num

/-- Theorem 1.3, case (ii): `y = 1/4`, `ε = 1/4`, so `ε ≤ |μ| ≤ 2ε` and `𝔼[y²] = 1/16 ≤ 1`. -/
theorem theorem13_hyp_large :
    secondMoment (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst (1 / 4)) fun _ => fun _ => 1) ≤ 1 ∧
      (1 / 4 : ℝ) ≤
        |mean (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst (1 / 4)) fun _ => fun _ => 1)| ∧
      |mean (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst (1 / 4)) fun _ => fun _ => 1)| ≤
        2 * (1 / 4 : ℝ) := by
  rw [secondMoment_const, mean_const]
  norm_num [abs_of_pos]

/-- Theorem 3.19, case (ii): `y = 1/32`, `ε = 1/32`, so `s² = 1/1024 ≤ 1/16²` and `|μ| ≥ ε`. -/
theorem theorem319_hyp :
    secondMoment (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst (1 / 32)) fun _ => fun _ => 1) ≤
        (1 / 16) ^ 2 ∧
      (1 / 32 : ℝ) ≤
        |mean (fun _ : Qubits 0 => (1 : ℝ)) (value (decConst (1 / 32)) fun _ => fun _ => 1)| := by
  rw [secondMoment_const, mean_const]
  norm_num [abs_of_pos]

/-- For the one-outcome code, `𝒰` is the scalar `e^{iα(y)}`. -/
lemma koU_trivial (y : Qubits 0 → ℝ) :
    koU (1 : Op (0 + 0)) y = Complex.exp ((angle (y 0) : ℂ) * Complex.I) • (1 : Op (0 + 0)) := by
  have h1 : refl (1 : Op (0 + 0)) = 1 := by
    ext x z
    rw [Subsingleton.elim x 0, Subsingleton.elim z 0]
    simp [refl, proj]
    norm_num
  have ho : outcome (0 : Qubits (0 + 0)) = (0 : Qubits 0) := Subsingleton.elim _ _
  have h2 : rot (g := 0) y = Complex.exp ((angle (y 0) : ℂ) * Complex.I) • (1 : Op (0 + 0)) := by
    ext x z
    rw [Subsingleton.elim x 0, Subsingleton.elim z 0]
    simp only [rot, Matrix.diagonal_apply_eq, ho, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  rw [koU, h1, h2, one_mul]

/-- **`Concentration`'s hypotheses hold**: for the one-outcome code, the one-term decomposition
`|1⟩ = |1⟩` is into an eigenvector of `𝒰` with eigenphase `α(y) ∈ (−π, π]`. -/
theorem concentration_hyp (t : ℝ) :
    act (koU (1 : Op (0 + 0)) fun _ => t) (zvec (fun _ => 1) (fun _ => ket 0) 1) =
        Complex.exp ((angle t : ℂ) * Complex.I) • zvec (fun _ => 1) (fun _ => ket 0) 1 ∧
      -Real.pi < angle t ∧ angle t ≤ Real.pi := by
  refine ⟨?_, ?_, ?_⟩
  · rw [koU_trivial]
    simp only [act, map_smul, map_one]
    rfl
  · unfold angle
    have := Real.arctan_lt_pi_div_two t
    linarith
  · unfold angle
    have := Real.neg_pi_div_two_lt_arctan t
    linarith

end

end QCertBench.KODIST.Sanity
