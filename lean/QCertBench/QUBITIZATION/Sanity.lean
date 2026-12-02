import QCertBench.QUBITIZATION.Main
import QCertBench.ROT2.Statement

/-!
# QUBITIZATION: sanity checks

1. **The hypotheses hold together, for every `a, s`** (`hyps_all`): `|G⟩ = |0⟩`, `Û = I`, `Ŝ = I`,
   `Ĝ = I`, `Ĥ = I` satisfy the hypotheses of every claim.
2. **With an eigenvalue `|λ| < 1`** (`hyps_reflection`): on one ancilla qubit and no system qubit,
   the reflection `Û = [[λ, √(1−λ²)], [√(1−λ²), −λ]]` with `|G⟩ = |0⟩` encodes `Ĥ = λ`, and satisfies
   the hypotheses of Lemma 8, Corollary 9, Lemma 10 and Theorem 2; `Ĥ` has the eigenvector `|0⟩`
   with eigenvalue `λ`, so the block condition of `IsIterate` is exercised.
3. **`IsIterate` is not trivial** (`not_isIterate_reflection`): for `|λ| < 1` that `Û` itself is
   not an iterate of its own `Ĥ`, while Corollary 9 makes `((2|G⟩⟨G| − I) ⊗ I)Û` one.
4. **QUB-1**: for `λ = ±1` every iterate fixes `|G_λ⟩` up to the sign `λ`
   (`iterate_fixed_of_abs_eq_one`, in `Chebyshev`); Eq. (16)'s form of `|G_λ^⊥⟩` is `gPerp_eq`
   (in `Lemma8`).
5. **`T_N(Ĥ)` is LC16's `f[Ĥ] = ∑_λ f(λ)|λ⟩⟨λ|`** on eigenvectors (`act_aeval_eigen`, in
   `Chebyshev`), and Mathlib's `Polynomial.Chebyshev.T` is the block `cheb`'s `T_k`: `T_0 = 1`,
   `T_1 = x`, `T_{k+2} = 2xT_{k+1} − T_k`, `T_k(cos θ) = cos kθ` (`cheb_check`).
6. **Block `refl`**: `2|G⟩⟨G| − I` is minus item `ROT2`'s reflection `R_ψ = I − 2|ψ⟩⟨ψ|`
   (`act_reflG`), and `Ĝ(2|0⟩⟨0| − I)Ĝ† = 2|G⟩⟨G| − I` (`conj_refl0`, in `Construction`).
7. **Lemma 10's output is again a standard form** (`lemma10_standardForm`): `Ĝ' = H ⊗ Ĝ` and `Û'`
   encode `Ĥ` as in Definition 1.
-/

namespace QCertBench.QUBITIZATION

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {a s : ℕ}

/-- Definition 1 from the unitaries and the encoding (the norm bound follows, item `BLOCKENC`). -/
theorem isStandardForm_of {H : Op s} {G : Op a} {U : Op (a + s)}
    (hG : G ∈ unitaryGroup (Qubits a) ℂ) (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ)
    (h : sig (act G (ket 0)) U = H) : IsStandardForm H G U := by
  have hE := embed_mem_unitaryGroup (Fin.castAddEmb s) hG
  have hEh : (embed (Fin.castAddEmb s) G)ᴴ ∈ unitaryGroup (Qubits (a + s)) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hE
  refine (isStandardForm_iff H G U).2 ⟨hG, hU, mul_mem (mul_mem hEh hU) hE, one_pos, le_rfl, ?_⟩
  rw [← standardForm_eq_block, ← sig, h, Complex.ofReal_one, one_smul, sub_self, norm_zero]

/-! ## 1. Every `a, s` -/

/-- The hypotheses of every claim hold with `|G⟩ = |0⟩`, `Û = Ŝ = Ĝ = I` and `Ĥ = I`. -/
theorem hyps_all (a s : ℕ) :
    ‖(ket 0 : State a)‖ = 1 ∧ (1 : Op (a + s)) ∈ unitaryGroup (Qubits (a + s)) ℂ ∧
      (1 : Op (a + s)) * 1 = 1 ∧ (1 : Op a) ∈ unitaryGroup (Qubits a) ℂ ∧
      (1 : Op s).IsHermitian ∧ sig (ket 0 : State a) (1 : Op (a + s)) = 1 ∧
      IsStandardForm (1 : Op s) (1 : Op a) (1 : Op (a + s)) := by
  have hsig : sig (ket 0 : State a) (1 : Op (a + s)) = 1 := sig_one (norm_ket 0)
  refine ⟨norm_ket 0, one_mem _, mul_one _, one_mem _, isHermitian_one, hsig,
    isStandardForm_of (one_mem _) (one_mem _) ?_⟩
  rw [act_one_apply]
  exact hsig

/-! ## 2. A reflection with eigenvalue `λ` -/

/-- `[[λ, √(1−λ²)], [√(1−λ²), −λ]]`. -/
def reflMat (l : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(l : ℂ), ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ); ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ), -(l : ℂ)]

/-- The reflection as an operator on one qubit. -/
def reflU (l : ℝ) : Op 1 :=
  op1 (reflMat l)

/-- `Ĥ = λ` on the empty system register. -/
def scalarH (l : ℝ) : Op 0 :=
  (l : ℂ) • 1

lemma reflMat_conjTranspose (l : ℝ) : (reflMat l)ᴴ = reflMat l := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflMat]

lemma reflMat_mul_self {l : ℝ} (h1 : -1 ≤ l) (h2 : l ≤ 1) : reflMat l * reflMat l = 1 := by
  have hsq : ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) =
      1 - (l : ℂ) * l := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]
    push_cast
    ring
  rw [reflMat, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination hsq | ring1

lemma append_nil1 (f : Qubits 1) (y : Qubits 0) : (Fin.append f y : Qubits (1 + 0)) = f := by
  funext i
  fin_cases i
  rfl

lemma ket_nil_tensor (f : Qubits 1) (y : Qubits 0) :
    (tensor (ket f) (ket y) : State (1 + 0)) = ket f := by
  rw [tensor_ket, append_nil1]

theorem sig_reflU (l : ℝ) : sig (s := 0) (ket ![0]) (reflU l) = scalarH l := by
  ext y y'
  have hy : y' = y := Subsingleton.elim _ _
  subst hy
  rw [sig, LCUEXACT.ancIn_conj_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [append_nil1, scalarH, reflU, op1_apply, reflMat]

theorem hyps_reflection {l : ℝ} (h1 : -1 ≤ l) (h2 : l ≤ 1) :
    ‖(ket ![0] : State 1)‖ = 1 ∧ reflU l ∈ unitaryGroup (Qubits 1) ℂ ∧ reflU l * reflU l = 1 ∧
      (scalarH l).IsHermitian ∧ sig (s := 0) (ket ![0]) (reflU l) = scalarH l ∧
      act (scalarH l) (ket 0) = (l : ℂ) • ket 0 ∧
      IsStandardForm (a := 1) (s := 0) (scalarH l) 1 (reflU l) := by
  have hU : reflU l ∈ unitaryGroup (Qubits 1) ℂ :=
    op1_mem_unitaryGroup (by rw [reflMat_conjTranspose, reflMat_mul_self h1 h2])
  refine ⟨norm_ket _, hU, ?_, ?_, sig_reflU l, ?_, ?_⟩
  · rw [reflU, ← op1_mul, reflMat_mul_self h1 h2, op1_one]
  · show (scalarH l)ᴴ = scalarH l
    rw [scalarH, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  · rw [scalarH, act_smul, act_one]
    rfl
  · refine isStandardForm_of (one_mem _) hU ?_
    have h0 : (0 : Qubits 1) = ![0] := by
      funext i
      fin_cases i
      rfl
    rw [act_one_apply, h0]
    exact sig_reflU l

/-! ## 3. The reflection itself is not an iterate -/

theorem not_isIterate_reflection {l : ℝ} (hl : |l| < 1) :
    ¬ IsIterate (a := 1) (s := 0) (scalarH l) (ket ![0]) (reflU l) := by
  rintro ⟨-, -, hblock⟩
  have hl1 := abs_lt.1 hl
  obtain ⟨-, -, -, h⟩ := hblock l (ket 0) (norm_ket 0)
    (by rw [scalarH, act_smul, act_one]; rfl) hl
  set c : ℂ := ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := sqrt_one_sub_sq_ne_zero hl
  have hx : (tensor (ket ![0]) (ket (0 : Qubits 0)) : State (1 + 0)) = ket ![0] :=
    ket_nil_tensor _ _
  have hU0 : act (reflU l) (ket ![0]) = (l : ℂ) • ket ![0] + c • ket ![1] := by
    rw [reflU, act_op1_ket]
    rfl
  have hU1 : act (reflU l) (ket ![1]) = c • ket ![0] + (-(l : ℂ)) • ket ![1] := by
    rw [reflU, act_op1_ket]
    rfl
  have hy : gPerp (s := 0) (ket ![0]) (reflU l) l (ket 0) = ket ![1] := by
    rw [gPerp, hx, hU0, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [hy, hx, hU1, rotBlock_01, rotBlock_11, ← hc] at h
  have h0 := congrArg (fun φ : State 1 => φ ![0]) h
  simp [ket_apply] at h0
  exact hc0 (by linear_combination h0 / 2)

/-! ## 5. Chebyshev polynomials (block `cheb`) -/

/-- Mathlib's `Polynomial.Chebyshev.T` is the block `cheb`'s `T_k`. -/
theorem cheb_check :
    Polynomial.Chebyshev.T ℂ 0 = 1 ∧ Polynomial.Chebyshev.T ℂ 1 = Polynomial.X ∧
      (∀ n : ℤ, Polynomial.Chebyshev.T ℂ (n + 2) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℂ (n + 1) - Polynomial.Chebyshev.T ℂ n) ∧
      ∀ (θ : ℝ) (n : ℤ), (Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ) = Real.cos (n * θ) :=
  ⟨Polynomial.Chebyshev.T_zero ℂ, Polynomial.Chebyshev.T_one ℂ, Polynomial.Chebyshev.T_add_two ℂ,
    Polynomial.Chebyshev.T_real_cos⟩

/-! ## 6. Block `refl` -/

/-- `2|G⟩⟨G| − I = −R_ψ` with item `ROT2`'s `R_ψ = I − 2|ψ⟩⟨ψ|`. -/
theorem act_reflG (g : State a) : act (reflG g) = -ROT2.reflState (𝕜 := ℂ) g := by
  ext1 u
  rw [reflG, AA.act_sub, act_smul, act_one, _root_.sub_apply,
    _root_.smul_apply, act_outer, _root_.neg_apply, ROT2.reflState,
    _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  simp only [one_apply_eq_self]
  module

/-! ## 7. Lemma 10's output in standard form -/

/-- `Ĝ' = H ⊗ Ĝ` and `Û' = |0⟩⟨0| ⊗ Û + |1⟩⟨1| ⊗ Û†` encode `Ĥ` in standard form. -/
theorem lemma10_standardForm {H : Op s} {G : Op a} {U : Op (a + s)} (hSF : IsStandardForm H G U)
    (hH : H.IsHermitian) :
    IsStandardForm H (embed (Fin.natAddEmb 1) G * onAnc a Gate.H.mat) (uPrime U) := by
  obtain ⟨hG, hU, -, hsig⟩ := hSF
  have hB : embed (Fin.natAddEmb 1) G * onAnc a Gate.H.mat ∈ unitaryGroup (Qubits (1 + a)) ℂ :=
    mul_mem (embed_mem_unitaryGroup _ hG) (embed_mem_unitaryGroup _ hadamard_mem)
  refine isStandardForm_of hB (uPrime_mem hU) ?_
  rw [act_gPrep_ket_zero]
  exact (lemma10_conditions (AA.norm_act_ket_zero hG) hU hH hsig).1

end

end QCertBench.QUBITIZATION
