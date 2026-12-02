import QCertBench.SSOLCU.Basic
import QCertBench.QLSP.Sanity

/-!
# SSOLCU: the hypotheses can hold together

For every `n`, every `A` with the QLSP promise and every `s ∈ [0, 1]`, with `d = 2^{1+n} − 1` and `F_j` all
indices, there are unitaries `U_x`, `U_y` acting as (37) (with the read amplitude `gX`, and also with the printed
`gPrinted`) and as (38) (`hyps40`); and for every unit `b` a unitary `U_b̄` with `U_b̄|0⟩ = |b̄⟩` (`hyps48`).
So none of `Eq40`, `Printed40Fails` (take `s = 0`), `Eq48`, `Eq49` is vacuous.
-/

namespace QCertBench.SSOLCU.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.SSOLCU
open QCertBench.SSOHAM (Amat bbar)
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-- A unitary with prescribed images on a set of basis labels whose images are orthonormal. -/
theorem exists_unitary_on {N : ℕ} (s : Set (Qubits N)) (v : Qubits N → State N)
    (hv : Orthonormal ℂ (s.domRestrict v)) : ∃ U : Op N, IsU U ∧ ∀ x ∈ s, act U (ket x) = v x := by
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (Qubits N) ℂ).toBasis.toMatrix B,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, fun x hx => ?_⟩
  rw [act_ket, ← hB x hx]
  ext y
  simp [Module.Basis.toMatrix_apply]

lemma norm_eq_one_of_inner {k : ℕ} {x : State k} (h : ⟪x, x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have h2 : (‖x‖ : ℂ) ^ 2 = 1 := by rw [← h]; exact (inner_self_eq_norm_sq_to_K x).symm
  have h3 : ‖x‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg x]

/-- The one-qubit vector of (37)–(38) has norm one when `‖g‖² = ‖a‖ ≤ 1`. -/
lemma inner_qb_self {g a : ℂ} (hg : ‖g‖ ^ 2 = ‖a‖) (ha : ‖a‖ ≤ 1) :
    ⟪qb g ((Real.sqrt (1 - ‖a‖) : ℝ) : ℂ), qb g ((Real.sqrt (1 - ‖a‖) : ℝ) : ℂ)⟫_ℂ = 1 := by
  rw [inner_qb_qb, Complex.conj_mul', Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by linarith), ← Complex.ofReal_pow, hg]
  push_cast
  ring

/-- The `R₂q₃q₄` part of the vector of (37). -/
def phiX (d : ℕ) (A : Op n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n))) (g : ℂ → ℂ)
    (j : Qubits (1 + n)) : State (L n) :=
  nrm d • ∑ i ∈ F j, tensor (ket i) (tensor (ket 0 : State 1)
    (qb (g (Amat A s j i)) ((Real.sqrt (1 - ‖Amat A s j i‖) : ℝ) : ℂ)))

/-- The vector of (38). -/
def psiY (d : ℕ) (A : Op n) (s : ℝ) (F : Qubits (1 + n) → Finset (Qubits (1 + n))) (j' : Qubits (1 + n)) :
    State ((1 + n) + L n) :=
  nrm d • ∑ i' ∈ F j', tensor (ket i') (tensor (ket j') (tensor
    (qb (csqrt (Amat A s i' j')) ((Real.sqrt (1 - ‖Amat A s i' j'‖) : ℝ) : ℂ)) (ket 0 : State 1)))

section
variable {d : ℕ} {A : Op n} {s : ℝ} {F : Qubits (1 + n) → Finset (Qubits (1 + n))}

lemma inner_phiX_self {g : ℂ → ℂ} (hpad : IsPad d A s F) (hg : ∀ z, ‖g z‖ ^ 2 = ‖z‖)
    (h1 : ∀ j i, ‖Amat A s j i‖ ≤ 1) (j : Qubits (1 + n)) : ⟪phiX d A s F g j, phiX d A s F g j⟫_ℂ = 1 := by
  rw [phiX, inner_smul_left, inner_smul_right, inner_sum_tensor_ket, Finset.inter_self]
  rw [Finset.sum_congr rfl fun i _ => by
      rw [inner_tensor, inner_ket_ket, ite_eq_left rfl, one_mul, inner_qb_self (hg _) (h1 j i)],
    Finset.sum_const, (hpad j).1, nsmul_eq_mul, mul_one, ← mul_assoc]
  exact nrm_sq_mul d

lemma inner_psiY (hpad : IsPad d A s F) (h1 : ∀ j i, ‖Amat A s j i‖ ≤ 1) (j' j'' : Qubits (1 + n)) :
    ⟪psiY d A s F j', psiY d A s F j''⟫_ℂ = if j' = j'' then 1 else 0 := by
  rw [psiY, psiY, inner_smul_left, inner_smul_right, inner_sum_tensor_ket]
  by_cases h : j' = j''
  · subst h
    rw [Finset.inter_self, Finset.sum_congr rfl fun i _ => by
        rw [inner_tensor, inner_ket_ket, ite_eq_left rfl, one_mul, inner_tensor,
          inner_qb_self (norm_csqrt_sq _) (h1 i j'), inner_ket_ket, ite_eq_left rfl, one_mul],
      Finset.sum_const, (hpad j').1, nsmul_eq_mul, mul_one, ← mul_assoc, ite_eq_left rfl]
    exact nrm_sq_mul d
  · rw [Finset.sum_congr rfl fun i _ => by rw [inner_tensor, inner_ket_ket, ite_eq_right h, zero_mul],
      Finset.sum_const_zero, mul_zero, mul_zero, ite_eq_right h]

/-- **`U_x` exists** for any amplitude `g` with `‖g(z)‖² = ‖z‖`. -/
theorem exists_Ux {g : ℂ → ℂ} (hpad : IsPad d A s F) (hg : ∀ z, ‖g z‖ ^ 2 = ‖z‖)
    (h1 : ∀ j i, ‖Amat A s j i‖ ≤ 1) : ∃ Ux, IsU Ux ∧ IsUx d A s F g Ux := by
  let fst : Qubits ((1 + n) + L n) → Qubits (1 + n) := fun x i => x (Fin.castAdd (L n) i)
  have hfst : ∀ j : Qubits (1 + n), fst (Fin.append j 0) = j := fun j => funext fun i => by simp [fst]
  obtain ⟨U, hU, hact⟩ := exists_unitary_on (Set.range fun j : Qubits (1 + n) => Fin.append j (0 : Qubits (L n)))
    (fun x => tensor (ket (fst x)) (phiX d A s F g (fst x))) (by
      refine ⟨fun x => ?_, fun x y hxy => ?_⟩
      · obtain ⟨_, j, rfl⟩ := x
        simp only [Set.domRestrict_apply, hfst, norm_tensor, norm_ket, one_mul]
        exact norm_eq_one_of_inner (inner_phiX_self hpad hg h1 j)
      · obtain ⟨_, j, rfl⟩ := x
        obtain ⟨_, j', rfl⟩ := y
        have hj : j ≠ j' := fun h => hxy (by subst h; rfl)
        simp only [Set.domRestrict_apply, hfst]
        rw [inner_tensor, inner_ket_ket, ite_eq_right hj, zero_mul])
  refine ⟨U, hU, fun j => ?_⟩
  rw [zt, tensor_ket, hact _ ⟨j, rfl⟩, hfst, phiX, tensor_smul_right, tensor_sum_right']

/-- **`U_y` exists.** -/
theorem exists_Uy (hpad : IsPad d A s F) (h1 : ∀ j i, ‖Amat A s j i‖ ≤ 1) : ∃ Uy, IsU Uy ∧ IsUy d A s F Uy := by
  let snd : Qubits ((1 + n) + L n) → Qubits (1 + n) :=
    fun x i => x (Fin.natAdd (1 + n) (Fin.castAdd (1 + 1) i))
  have hsnd : ∀ j' : Qubits (1 + n), snd (Fin.append 0 (Fin.append j' 0)) = j' :=
    fun j' => funext fun i => by simp [snd]
  obtain ⟨U, hU, hact⟩ := exists_unitary_on
    (Set.range fun j' : Qubits (1 + n) => Fin.append (0 : Qubits (1 + n)) (Fin.append j' (0 : Qubits (1 + 1))))
    (fun x => psiY d A s F (snd x)) (by
      refine ⟨fun x => ?_, fun x y hxy => ?_⟩
      · obtain ⟨_, j', rfl⟩ := x
        simp only [Set.domRestrict_apply, hsnd]
        exact norm_eq_one_of_inner (by rw [inner_psiY hpad h1, ite_eq_left rfl])
      · obtain ⟨_, j', rfl⟩ := x
        obtain ⟨_, j'', rfl⟩ := y
        have hj : j' ≠ j'' := fun h => hxy (by subst h; rfl)
        simp only [Set.domRestrict_apply, hsnd]
        rw [inner_psiY hpad h1, ite_eq_right hj])
  refine ⟨U, hU, fun j' => ?_⟩
  rw [tensor_ket, tensor_ket, hact _ ⟨j', rfl⟩, hsnd, psiY]

end

/-- **The hypotheses of `Eq40` and of `Printed40Fails` hold together** for every `n`, every `A` with the QLSP
promise and every `s ∈ [0, 1]`, with `d = 2^{1+n} − 1` and `F_j` all indices. -/
theorem hyps40 {κ : ℝ} {A : Op n} (hA : QLSP.IsQLSPMatrix κ A) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    A.IsHermitian ∧ IsPad (2 ^ (1 + n) - 1) A s (fun _ => Finset.univ) ∧
      (∃ Ux Uy, IsU Ux ∧ IsU Uy ∧ IsUx (2 ^ (1 + n) - 1) A s (fun _ => Finset.univ) gX Ux ∧
        IsUy (2 ^ (1 + n) - 1) A s (fun _ => Finset.univ) Uy) ∧
      ∃ Ux, IsU Ux ∧ IsUx (2 ^ (1 + n) - 1) A s (fun _ => Finset.univ) gPrinted Ux := by
  have hpad : IsPad (2 ^ (1 + n) - 1) A s (fun _ => Finset.univ) := fun j => by
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.sub_add_cancel Nat.one_le_two_pow]
  have h1 : ∀ j i, ‖Amat A s j i‖ ≤ 1 := fun j i =>
    (HAMSIM.norm_entry_le (Amat A s) j i).trans (SSOHAM.norm_Amat_le hA hs)
  obtain ⟨Ux, hUx, hx⟩ := exists_Ux hpad norm_gX_sq h1
  obtain ⟨Uy, hUy, hy⟩ := exists_Uy hpad h1
  obtain ⟨Up, hUp, hp⟩ := exists_Ux hpad norm_gPrinted_sq h1
  exact ⟨hA.2.1, hpad, ⟨Ux, Uy, hUx, hUy, hx, hy⟩, Up, hUp, hp⟩

/-- **The further hypotheses of `Eq48` and `Eq49`**: for every unit `b` there is a unitary `U_b̄` with
`U_b̄|0⟩ = |b̄⟩`. -/
theorem hyps48 {b : State n} (hb : ‖b‖ = 1) : ∃ Ub : Op (1 + n), IsU Ub ∧ act Ub (ket 0) = bbar b :=
  QLSP.exists_unitary_ket_zero (SSOHAM.norm_bbar hb)

end

end QCertBench.SSOLCU.Sanity
