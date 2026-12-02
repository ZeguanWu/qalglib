import QCertBench.SSOLCU.Basic

/-!
# SSOLCU: Eq. (39) and Eq. (40)

`swapAction` (Eq. (39)); `entry_W` (the entries of `U_x†U_yS` between `|j'⟩|0̃⟩` and `|j⟩|0̃⟩` as an inner
product of the vectors of (37) and (38)); `eq40`; `printed40Fails` (issue SSO-15).
-/

namespace QCertBench.SSOLCU

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron kron_apply kron_mul_kron kron_conjTranspose kron_one_one)
open QCertBench.SSOHAM (Amat)
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

lemma act_mul_apply {k : ℕ} (M N : Op k) (v : State k) : act (M * N) v = act M (act N v) := by
  rw [act_mul]
  rfl

/-! ## The swap -/

lemma swapLab_append (j j' : Qubits (1 + n)) (z : Qubits (1 + 1)) :
    swapLab (Fin.append j (Fin.append j' z)) = Fin.append j' (Fin.append j z) := by
  simp [swapLab]

lemma swapLab_invol (y : Qubits ((1 + n) + L n)) : swapLab (swapLab y) = y := by
  rw [← DENSITY.append_split y, ← DENSITY.append_split (fun i => y (Fin.natAdd (1 + n) i))]
  simp only [swapLab_append]

lemma act_S_ket (y : Qubits ((1 + n) + L n)) : act (S n) (ket y) = ket (swapLab y) := by
  rw [act_ket]
  ext x
  simp [S, ket_apply]

theorem swapAction : SwapAction := by
  intro n
  refine ⟨?_, fun j j' z => ?_⟩
  · rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext x y
    rw [mul_apply, one_apply, Finset.sum_eq_single (swapLab x)]
    · simp only [S, conjTranspose_apply, of_apply, swapLab_invol, ite_true, one_mul]
      by_cases h : x = y
      · subst h; simp
      · simp [Ne.symm h, h]
    · intro k _ hk
      have : x ≠ swapLab k := fun h => hk (by rw [h, swapLab_invol])
      simp [S, this]
    · simp
  · rw [tensor_ket, tensor_ket, act_S_ket, swapLab_append, ← tensor_ket, ← tensor_ket]

/-! ## The entries of `W` on `|·⟩|0̃⟩` -/

lemma act_Pl_tensor_ket (j : Qubits (1 + n)) (z : Qubits (L n)) :
    act (Pl n) (tensor (ket j) (ket z)) = if z = 0 then tensor (ket j) (zt n) else 0 := by
  rw [Pl, act_kron_tensor, act_one]
  by_cases hz : z = 0
  · subst hz
    rw [ite_eq_left rfl, P, zt, act_ket]
    congr 1
    ext x
    simp [proj, Matrix.single_apply, ket_apply, eq_comm]
  · rw [ite_eq_right hz, P, act_ket]
    have : (WithLp.toLp 2 fun x => proj (0 : Qubits (L n)) x z : State (L n)) = 0 := by
      ext x
      simp [proj, Ne.symm hz]
    rw [this]
    ext x
    simp [tensor_apply]

/-- The entries of `PMP` (`P = |0̃⟩⟨0̃|` on the last registers). -/
lemma PlWPl_apply (M : Op ((1 + n) + L n)) (j' j : Qubits (1 + n)) (z' z : Qubits (L n)) :
    (Pl n * M * Pl n) (Fin.append j' z') (Fin.append j z) =
      if z' = 0 ∧ z = 0 then ⟪tensor (ket j') (zt n), act M (tensor (ket j) (zt n))⟫_ℂ else 0 := by
  rw [entry_eq_inner (Pl n * M * Pl n), ← tensor_ket, ← tensor_ket, act_mul_apply, act_mul_apply]
  have hadj : ∀ u v : State ((1 + n) + L n), ⟪u, act (Pl n) v⟫_ℂ = ⟪act (Pl n) u, v⟫_ℂ := fun u v => by
    rw [← inner_act_adj, Pl_isHermitian.eq]
  rw [hadj, act_Pl_tensor_ket, act_Pl_tensor_ket]
  by_cases h' : z' = 0 <;> by_cases h : z = 0 <;> simp [h', h]

/-- **The entry of `U_x†U_yS`** between `|j'⟩|0̃⟩` and `|j⟩|0̃⟩`, for any amplitude `g` in (37):
`|(d+1)^{−1/2}|² [j ∈ F_{j'}][j' ∈ F_j] √a conj(g(a))` with `a = A(s)_{j'j}`. -/
theorem entry_W {d : ℕ} {A : Op n} {s : ℝ} {F : Qubits (1 + n) → Finset (Qubits (1 + n))} {g : ℂ → ℂ}
    {Ux Uy : Op ((1 + n) + L n)} (hx : IsUx d A s F g Ux) (hy : IsUy d A s F Uy) (j' j : Qubits (1 + n)) :
    ⟪tensor (ket j') (zt n), act (W Ux Uy) (tensor (ket j) (zt n))⟫_ℂ =
      conj (nrm d) * nrm d * ((if j ∈ F j' then 1 else 0) * ((if j' ∈ F j then 1 else 0) *
        (csqrt (Amat A s j' j) * conj (g (Amat A s j' j))))) := by
  have hS : act (S n) (tensor (ket j) (zt n)) = tensor (ket 0) (tensor (ket j) (ket 0 : State (1 + 1))) := by
    rw [zt, ket_zero_split, (swapAction n).2]
  have key : ∀ i ∈ F j', ⟪tensor (ket j') (tensor (ket i) (tensor (ket 0 : State 1)
      (qb (g (Amat A s j' i)) ((Real.sqrt (1 - ‖Amat A s j' i‖) : ℝ) : ℂ)))),
      ∑ i' ∈ F j, tensor (ket i') (tensor (ket j) (tensor
        (qb (csqrt (Amat A s i' j)) ((Real.sqrt (1 - ‖Amat A s i' j‖) : ℝ) : ℂ)) (ket 0 : State 1)))⟫_ℂ =
      if i = j then (if j' ∈ F j then 1 else 0) * (csqrt (Amat A s j' j) * conj (g (Amat A s j' j)))
      else 0 := by
    intro i _
    rw [inner_sum]
    simp_rw [inner_tensor, inner_ket_ket, inner_ket0_qb, inner_qb_ket0, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    by_cases hi : i = j
    · subst hi; by_cases h2 : j' ∈ F i <;> simp [h2]
    · simp [hi]
  rw [W, act_mul_apply, act_mul_apply, hS, inner_act_adj, hx j', hy j, inner_smul_left, inner_smul_right,
    sum_inner, Finset.sum_congr rfl key, Finset.sum_ite_eq']
  by_cases h1 : j ∈ F j' <;> simp [h1, mul_assoc]

/-! ## Eq. (40) -/

lemma one_sub_ePi_Pl : 1 - ePi (Pl n) = (2 : ℂ) • Pl n := by
  rw [expPiProj _ _ Pl_mul_self]
  abel

lemma P_apply (z' z : Qubits (L n)) : P n z' z = if z' = 0 ∧ z = 0 then 1 else 0 := by
  by_cases h' : z' = 0 <;> by_cases h : z = 0 <;> simp [P, proj, h', h, eq_comm]

theorem eq40 : Eq40 := by
  intro n d A s F Ux Uy hA hpad _ _ hx hy
  have hH := SSOHAM.Amat_isHermitian hA s
  have h1 : kron (Amat A s) (P n) = ((d + 1 : ℕ) : ℂ) • (Pl n * W Ux Uy * Pl n) := by
    refine DENSITY.op_ext_append fun j' j z' z => ?_
    rw [kron_apply, Matrix.smul_apply, PlWPl_apply, entry_W hx hy, smul_eq_mul, P_apply]
    set a := Amat A s j' j with ha
    have hsq : csqrt a * conj (gX a) = a := by
      rw [gX, starRingEnd_apply, star_star, ← sq, csqrt_sq]
    rw [hsq]
    by_cases hz : z' = 0 ∧ z = 0
    · simp only [hz, and_self, ite_true]
      by_cases ha0 : a = 0
      · simp [ha0]
      · have hj : j ∈ F j' := (hpad j').2 j ha0
        have hj' : j' ∈ F j := (hpad j).2 j' (by rw [← hH.apply j j']; exact star_ne_zero.2 ha0)
        simp only [hj, hj', ite_true, one_mul]
        linear_combination (-a) * nrm_sq_mul d
    · simp only [hz, ite_false, mul_zero]
  refine ⟨h1, ?_⟩
  rw [h1, one_sub_ePi_Pl]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- **(40) as printed fails** (issue SSO-15). -/
theorem printed40Fails : Printed40Fails := by
  intro n d A s F Ux Uy hA hpad hs0 hs1 _ _ hx hy heq
  let j0 : Qubits (1 + n) := Fin.append (fun _ : Fin 1 => (1 : Fin 2)) (0 : Qubits n)
  set a := Amat A s j0 j0 with ha
  have haval : a = ((-(1 - s) : ℝ) : ℂ) := by
    rw [ha, SSOHAM.Amat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, kron_apply, kron_apply]
    simp [op1, pauliXMat, PAULI.pauliZMat]
  have ha0 : a ≠ 0 := by
    rw [haval]
    exact_mod_cast (show (-(1 - s) : ℝ) ≠ 0 by linarith)
  have hj : j0 ∈ F j0 := (hpad j0).2 j0 ha0
  have h := congrFun (congrFun heq (Fin.append j0 0)) (Fin.append j0 0)
  rw [kron_apply, Matrix.smul_apply, PlWPl_apply, ite_eq_left ⟨rfl, rfl⟩, entry_W hx hy, ite_eq_left hj,
    one_mul, one_mul, smul_eq_mul, ← ha, P_apply, ite_eq_left ⟨rfl, rfl⟩, mul_one] at h
  have hstar : star a = a := by rw [haval]; simp
  have hc : csqrt a * conj (gPrinted a) = ((1 - s : ℝ) : ℂ) := by
    rw [gPrinted, hstar, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, norm_csqrt_sq, haval,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    push_cast
    ring
  rw [hc] at h
  have h' : ((-(1 - s) : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) := by
    rw [← haval, h]
    linear_combination ((1 - s : ℝ) : ℂ) * nrm_sq_mul d
  have h'' := Complex.ofReal_inj.1 h'
  linarith

end

end QCertBench.SSOLCU
