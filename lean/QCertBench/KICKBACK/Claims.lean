import QCertBench.KICKBACK.Basic

/-!
# KICKBACK: the kickback claims

Proofs of `Kickback`, `KickbackPow`, `Interference`, `KickbackFamily` and `BitOracleKickback`
of `QCertBench.KICKBACK.Statement`. Each is the sources' direct computation: linearity of the
controlled operator, its action `|a⟩|v⟩ ↦ |a⟩U^a|v⟩` on product states (CIRCUIT), and the
eigenvalue equation.
-/

namespace QCertBench.KICKBACK

open QCertBench.CIRCUIT Matrix
open scoped Kronecker

noncomputable section

variable {k n : ℕ}

/-! ## One control qubit -/

lemma act_mul_apply (A B : Op k) (v : State k) : act (A * B) v = act A (act B v) := by
  rw [act_mul]
  rfl

/-- The kickback computation for any eigenvalue `c`: if `U ψ = c ψ`, controlled-`U` maps
`(α|0⟩ + β|1⟩)ψ` to `(α|0⟩ + βc|1⟩)ψ`. -/
lemma act_controlled_eigen (U : Op k) (ψ : State k) (c : ℂ) (h : act U ψ = c • ψ) (α β : ℂ) :
    act (controlled U) (tensor (α • ket ![0] + β • ket ![1]) ψ) =
      tensor (α • ket ![0] + (β * c) • ket ![1]) ψ := by
  rw [tensor_add_left, tensor_smul_left, tensor_smul_left, map_add, map_smul, map_smul,
    act_controlled_tensor, act_controlled_tensor, tensor_add_left, tensor_smul_left,
    tensor_smul_left]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one, pow_one, act_one, h,
    tensor_smul_right, smul_smul]
  rfl

theorem kickback : Kickback :=
  fun _ U ψ _ _ h α β => act_controlled_eigen U ψ _ h α β

/-- `U ψ = c ψ` gives `U^j ψ = c^j ψ`. -/
lemma act_pow_eigen (U : Op k) (ψ : State k) (c : ℂ) (h : act U ψ = c • ψ) (j : ℕ) :
    act (U ^ j) ψ = c ^ j • ψ := by
  induction j with
  | zero => simp [act_one]
  | succ j ih =>
    rw [pow_succ, act_mul_apply, h, map_smul, ih, smul_smul, pow_succ']

theorem kickback_pow : KickbackPow := by
  intro k U ψ φ _ h j
  have hj : act (U ^ j) ψ = Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * φ)) • ψ := by
    rw [act_pow_eigen U ψ _ h j, ← Complex.exp_nat_mul]
    congr 1
    congr 1
    push_cast
    ring
  exact ⟨hj, fun α β => act_controlled_eigen _ ψ _ hj α β⟩

/-! ## CEMM Eq. (1.2) -/

lemma act_H_first (v : State 1) (u : State k) :
    act (embed (Fin.castAddEmb k) Gate.H.mat) (tensor v u) = tensor (act Gate.H.mat v) u := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one]
  rfl

lemma act_H_ket0 : act Gate.H.mat (ket ![0]) =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1]) := by
  rw [gate_actions.1 0]
  simp

lemma act_H_ket1 : act Gate.H.mat (ket ![1]) =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] - ket ![1]) := by
  rw [gate_actions.1 1]
  simp [sub_eq_add_neg]

/-- `(1 + e^{iφ})/2 = e^{iφ/2} cos(φ/2)` and `(1 - e^{iφ})/2 = e^{iφ/2}(-i sin(φ/2))`. -/
lemma half_angle (φ : ℝ) :
    (1 / 2 : ℂ) * (1 + Complex.exp (φ * Complex.I)) =
        Complex.exp ((φ / 2 : ℝ) * Complex.I) * (Real.cos (φ / 2) : ℂ) ∧
    (1 / 2 : ℂ) * (1 - Complex.exp (φ * Complex.I)) =
        Complex.exp ((φ / 2 : ℝ) * Complex.I) * (-(Complex.I * (Real.sin (φ / 2) : ℂ))) := by
  set x : ℂ := ((φ / 2 : ℝ) : ℂ) with hx
  have hφ : (φ : ℂ) = 2 * x := by
    rw [hx]
    push_cast
    ring
  rw [hφ, Complex.ofReal_cos, Complex.ofReal_sin, ← hx, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_two_mul, Complex.sin_two_mul]
  constructor
  · ring
  · linear_combination (-1 : ℂ) * Complex.cos_sq_add_sin_sq x + Complex.sin x ^ 2 * Complex.I_sq

theorem interference : Interference := by
  intro k U u φ _ h
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hs
  set e : ℂ := Complex.exp (φ * Complex.I) with he
  have h1 : act (embed (Fin.castAddEmb k) Gate.H.mat) (tensor (ket ![0]) u) =
      tensor (s • (ket ![0] + ket ![1])) u := by
    rw [act_H_first, act_H_ket0]
  have h2 : act (controlled U * embed (Fin.castAddEmb k) Gate.H.mat) (tensor (ket ![0]) u) =
      tensor (s • (ket ![0] + e • ket ![1])) u := by
    rw [act_mul_apply, h1, smul_add, act_controlled_eigen U u e h,
      smul_add, smul_smul]
  refine ⟨h1, h2, ?_⟩
  rw [mul_assoc, act_mul_apply, h2, act_H_first]
  congr 1
  obtain ⟨c0, c1⟩ := half_angle φ
  have hss : s * s = 1 / 2 := inv_sqrt_two_mul_self
  rw [map_smul, map_add, map_smul, act_H_ket0, act_H_ket1]
  calc s • (s • (ket ![0] + ket ![1]) + e • s • (ket ![0] - ket ![1]))
      = (s * s * (1 + e)) • ket ![0] + (s * s * (1 - e)) • ket ![1] := by module
    _ = (Complex.exp ((φ / 2 : ℝ) * Complex.I) * (Real.cos (φ / 2) : ℂ)) • ket ![0] +
          (Complex.exp ((φ / 2 : ℝ) * Complex.I) * (-(Complex.I * (Real.sin (φ / 2) : ℂ)))) •
            ket ![1] := by rw [hss, c0, c1]
    _ = _ := by module

/-! ## A family with a common eigenvector (CEMM §7) -/

theorem kickback_family : KickbackFamily := by
  intro n k V Ψ φ _ hV c
  rw [tensor_sum_left, tensor_sum_left, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensor_smul_left, tensor_smul_left, map_smul, act_condOp_tensor, hV x, tensor_smul_right,
    smul_smul]

/-! ## Bit oracles (DHM §2.6, CEMM §2) -/

lemma one_add_eq_one_sub (b : Fin 2) : 1 + b = 1 - b := by
  fin_cases b <;> rfl

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- `O_f|x⟩|−⟩ = |x⟩(|0 ⊕ f(x)⟩ - |1 ⊕ f(x)⟩)/√2`. -/
lemma act_oracle_minus (f : Qubits n → Fin 2) (O : Op (n + 1))
    (hO : ∀ (x : Qubits n) (q : Fin 2),
      act O (tensor (ket x) (ket ![q])) = tensor (ket x) (ket ![q + f x])) (x : Qubits n) :
    act O (tensor (ket x) ketMinus) =
      tensor (ket x) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0 + f x] - ket ![1 + f x])) := by
  rw [ketMinus, tensor_smul_right, tensor_sub_right, map_smul, map_sub, hO, hO,
    ← tensor_sub_right, ← tensor_smul_right]

lemma act_oracle_minus_phase (f : Qubits n → Fin 2) (O : Op (n + 1))
    (hO : ∀ (x : Qubits n) (q : Fin 2),
      act O (tensor (ket x) (ket ![q])) = tensor (ket x) (ket ![q + f x])) (x : Qubits n) :
    act O (tensor (ket x) ketMinus) = ((-1 : ℂ) ^ (f x : ℕ)) • tensor (ket x) ketMinus := by
  rw [act_oracle_minus f O hO x, ketMinus, ← tensor_smul_right]
  congr 1
  rcases fin2_cases (f x) with hb | hb <;> rw [hb]
  · simp
  · have h11 : (1 : Fin 2) + 1 = 0 := rfl
    rw [zero_add, h11]
    simp only [Fin.isValue, Fin.val_one, pow_one]
    module

theorem bit_oracle_kickback : BitOracleKickback := by
  refine ⟨fun b W hW => ?_, fun n f O hO => ⟨fun x => ⟨?_, act_oracle_minus_phase f O hO x⟩, ?_⟩⟩
  · rw [map_sub, hW, hW]
    rcases fin2_cases b with rfl | rfl
    · simp
    · have h11 : (1 : Fin 2) + 1 = 0 := rfl
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((((1 : Fin 2) : ℕ) / 2 : ℝ) : ℂ)) =
          -1 := by
        rw [← Complex.exp_pi_mul_I]
        congr 1
        simp only [Fin.isValue, Fin.val_one, Nat.cast_one]
        push_cast
        ring
      rw [zero_add, h11, hexp, neg_one_smul, neg_sub]
  · rw [act_oracle_minus f O hO x, zero_add, one_add_eq_one_sub]
  · intro c
    rw [tensor_sum_left, tensor_sum_left, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tensor_smul_left, tensor_smul_left, map_smul, act_oracle_minus_phase f O hO x, smul_smul]

end

end QCertBench.KICKBACK
