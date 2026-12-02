import QCertBench.GADGETTHM.Ops

/-!
# GADGETTHM: joint eigenvectors on the output register, and the byproduct

Proof module, on item CIRCUIT's `n`-qubit register.

* `eq_of_eigen_Z`: for a unitary `T`, a vector `φ` with `T σ_z^{(i)} T† φ = (−1)^{z_i} φ` for all `i`
  is a multiple of `T|z⟩` (RBB03 Eq. (93): the `n` commuting `Uσ_z^{(i)}U†` fix the output up to a
  factor).
* `eq_of_eigen_X`: a vector with `T σ_x^{(i)} T† φ = φ` for all `i` is a multiple of `T ∑_z |z⟩`
  (Eq. (98)).
* The byproduct `U_Σ` (Eq. (84)) is unitary, `U_Σ σ_z^{(i)} U_Σ† = (−1)^{λ_{z,i}} σ_z^{(i)}` and
  `U_Σ σ_x^{(i)} U_Σ† = (−1)^{s_i + λ_{x,i}} σ_x^{(i)}`.
-/

namespace QCertBench.GADGETTHM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER

noncomputable section

variable {n : ℕ}

/-! ## `σ_z` and `σ_x` in coordinates -/

lemma act_onSite_Z_apply (i : Fin n) (χ : State n) (w : Qubits n) :
    act (onSite i pauliZMat) χ w = (if w i = 1 then -1 else 1) * χ w := by
  rw [← vact_fin, VLocal.onSite_Z, VLocal.vact_diagonal_apply]

lemma act_onSite_X_apply (i : Fin n) (χ : State n) (w : Qubits n) :
    act (onSite i pauliXMat) χ w = χ (Function.update w i (w i + 1)) := by
  rw [act_apply, Finset.sum_eq_single (Function.update w i (w i + 1))]
  · rw [onSite_apply, ite_eq_left fun b hb => by rw [Function.update_of_ne hb], Function.update_self]
    generalize w i = c
    fin_cases c <;> simp [pauliXMat]
  · intro y _ hy
    rw [onSite_apply]
    by_cases h : ∀ b, b ≠ i → w b = y b
    · rw [ite_eq_left h]
      have hyi : y i ≠ w i + 1 := fun he => hy (funext fun b => by
        by_cases hb : b = i
        · subst hb
          rw [Function.update_self, he]
        · rw [Function.update_of_ne hb, h b hb])
      have hyi' : y i = w i := by
        generalize w i = c at hyi
        generalize y i = e at hyi
        fin_cases c <;> fin_cases e <;> simp_all
      rw [hyi']
      generalize w i = c
      fin_cases c <;> simp [pauliXMat]
    · rw [ite_eq_right h, zero_mul]
  · simp

/-! ## Joint eigenvectors (RBB03 Eqs. (93), (98)) -/

lemma act_mul_apply' (A B : Op n) (φ : State n) : act (A * B) φ = act A (act B φ) := by
  rw [act_mul]
  rfl

lemma act_one_apply' (φ : State n) : act (1 : Op n) φ = φ := by
  rw [act_one]
  rfl

lemma conj_act {T : Op n} (hT : T ∈ unitaryGroup (Qubits n) ℂ) (A : Op n) (φ : State n) :
    act A (act Tᴴ φ) = act Tᴴ (act (T * A * Tᴴ) φ) := by
  have h1 : Tᴴ * T = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hT
  rw [← act_mul_apply', ← act_mul_apply', ← mul_assoc, ← mul_assoc, h1, one_mul]

lemma act_act_conjTranspose {T : Op n} (hT : T ∈ unitaryGroup (Qubits n) ℂ) (φ : State n) :
    act T (act Tᴴ φ) = φ := by
  have h2 : T * Tᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hT
  rw [← act_mul_apply', h2, act_one_apply']

/-- **Eq. (93)**: a joint eigenvector of the `T σ_z^{(i)} T†` with eigenvalues `(−1)^{z_i}` is a
multiple of `T|z⟩`. -/
theorem eq_of_eigen_Z {T : Op n} (hT : T ∈ unitaryGroup (Qubits n) ℂ) (z : Qubits n)
    {φ : State n} (h : ∀ i, act (T * onSite i pauliZMat * Tᴴ) φ = (-1 : ℂ) ^ (z i : ℕ) • φ) :
    φ = (act Tᴴ φ) z • act T (ket z) := by
  set χ := act Tᴴ φ with hχ
  have hZ : ∀ i w, (if w i = 1 then -1 else 1) * χ w = (-1 : ℂ) ^ (z i : ℕ) * χ w := by
    intro i w
    rw [← act_onSite_Z_apply, hχ, conj_act hT, h i, map_smul]
    rfl
  have hχz : χ = χ z • ket z := by
    ext w
    rw [PiLp.smul_apply, ket_apply, smul_eq_mul]
    by_cases hw : w = z
    · rw [hw, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hw, mul_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
      have hsub : ((if w i = 1 then (-1 : ℂ) else 1) - (-1 : ℂ) ^ (z i : ℕ)) * χ w = 0 := by
        rw [sub_mul, hZ i w, sub_self]
      have hne : (if w i = 1 then (-1 : ℂ) else 1) - (-1 : ℂ) ^ (z i : ℕ) ≠ 0 := by
        generalize w i = c at hi ⊢
        generalize z i = e at hi ⊢
        fin_cases c <;> fin_cases e <;> simp at hi ⊢
        norm_num
      exact (mul_eq_zero.1 hsub).resolve_left hne
  calc φ = act T χ := (act_act_conjTranspose hT φ).symm
    _ = act T (χ z • ket z) := by rw [← hχz]
    _ = χ z • act T (ket z) := map_smul _ _ _

/-- **Eq. (98)**: a common `+1` eigenvector of the `T σ_x^{(i)} T†` is a multiple of `T ∑_z |z⟩`. -/
theorem eq_of_eigen_X {T : Op n} (hT : T ∈ unitaryGroup (Qubits n) ℂ) {φ : State n}
    (h : ∀ i, act (T * onSite i pauliXMat * Tᴴ) φ = φ) :
    φ = (act Tᴴ φ) 0 • act T GateCluster.ones := by
  set χ := act Tᴴ φ with hχ
  have hX : ∀ i w, χ (Function.update w i (w i + 1)) = χ w := by
    intro i w
    rw [← act_onSite_X_apply, hχ, conj_act hT, h i]
  have hS : ∀ S : Finset (Fin n), χ (fun j => if j ∈ S then 1 else 0) = χ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (fun j : Fin n => if j ∈ (∅ : Finset (Fin n)) then (1 : Fin 2) else 0) = 0 := by
        funext j
        simp
      rw [h0]
    | insert i S hi ih =>
      have heq : (fun j : Fin n => if j ∈ insert i S then (1 : Fin 2) else 0) =
          Function.update (fun j => if j ∈ S then 1 else 0) i
            ((fun j : Fin n => if j ∈ S then (1 : Fin 2) else 0) i + 1) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      rw [heq, hX, ih]
  have hconst : ∀ w, χ w = χ 0 := by
    intro w
    have hw : w = fun j => if j ∈ Finset.univ.filter (fun j => w j = 1) then 1 else 0 := by
      funext j
      by_cases hj : w j = 1
      · simp [hj]
      · have : w j = 0 := by omega
        simp [this]
    rw [hw]
    exact hS _
  have hχo : χ = χ 0 • GateCluster.ones := by
    ext w
    rw [PiLp.smul_apply, hconst w]
    show χ 0 = χ 0 * 1
    rw [mul_one]
  calc φ = act T χ := (act_act_conjTranspose hT φ).symm
    _ = act T (χ 0 • GateCluster.ones) := by rw [← hχo]
    _ = χ 0 • act T GateCluster.ones := map_smul _ _ _

/-! ## The byproduct (RBB03 Eq. (84)) -/

/-- The factor `σ_z^a σ_x^b` of the byproduct. -/
abbrev byFactor (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat ^ (a : ℕ) * pauliXMat ^ (b : ℕ)

lemma byFactor_mul_conjTranspose (a b : Fin 2) : byFactor a b * (byFactor a b)ᴴ = 1 := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

lemma byFactor_Z (a b : Fin 2) :
    byFactor a b * pauliZMat * (byFactor a b)ᴴ = (-1 : ℂ) ^ (b : ℕ) • pauliZMat := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

lemma byFactor_X (a b : Fin 2) :
    byFactor a b * pauliXMat * (byFactor a b)ᴴ = (-1 : ℂ) ^ (a : ℕ) • pauliXMat := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

section Byproduct

variable {V : Type*} [Fintype V] [DecidableEq V] (g : GateCluster V n) (s : V → Fin 2)
  (lx lz : Fin n → Fin 2)

omit [Fintype V] [DecidableEq V] in
lemma byproduct_eq : byproduct g s lx lz =
    siteProd fun i : Fin n => byFactor (s (g.inp i) + lx i) (lz i) :=
  rfl

omit [Fintype V] [DecidableEq V] in
lemma byproduct_mem_unitaryGroup : byproduct g s lx lz ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, byproduct_eq, siteProd_conjTranspose,
    siteProd_mul]
  rw [siteProd_congr fun i => byFactor_mul_conjTranspose _ _, siteProd_one]

/-- A conjugation of a one-site operator by a tensor product. -/
lemma siteProd_conj_onSite (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ∀ j, B j * (B j)ᴴ = 1) (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (hA : B i * A * (B i)ᴴ = c • A) :
    siteProd B * onSite i A * (siteProd B)ᴴ = c • onSite i A := by
  rw [onSite_eq_siteProd, siteProd_conjTranspose, siteProd_mul, siteProd_mul]
  have : (fun j => B j * Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A j * (B j)ᴴ) =
      Function.update (Function.update (fun _ => 1) i A) i
        (c • Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact hA
    · simp only [Function.update_of_ne hj, mul_one, hB j]
  rw [this, siteProd_update_smul]

omit [Fintype V] [DecidableEq V] in
lemma byproduct_conj_Z (i : Fin n) :
    byproduct g s lx lz * onSite i pauliZMat * (byproduct g s lx lz)ᴴ =
      (-1 : ℂ) ^ (lz i : ℕ) • onSite i pauliZMat := by
  rw [byproduct_eq]
  exact siteProd_conj_onSite _ (fun j => byFactor_mul_conjTranspose _ _) i _ _
    (byFactor_Z _ _)

omit [Fintype V] [DecidableEq V] in
lemma byproduct_conj_X (i : Fin n) :
    byproduct g s lx lz * onSite i pauliXMat * (byproduct g s lx lz)ᴴ =
      (-1 : ℂ) ^ ((s (g.inp i) + lx i : Fin 2) : ℕ) • onSite i pauliXMat := by
  rw [byproduct_eq]
  exact siteProd_conj_onSite _ (fun j => byFactor_mul_conjTranspose _ _) i _ _
    (byFactor_X _ _)

end Byproduct

/-- Signs of sums of bits. -/
lemma neg_one_pow_add (a b : Fin 2) :
    (-1 : ℂ) ^ ((a + b : Fin 2) : ℕ) = (-1 : ℂ) ^ (a : ℕ) * (-1 : ℂ) ^ (b : ℕ) := by
  fin_cases a <;> fin_cases b <;> simp

lemma neg_one_pow_mul_self (a : Fin 2) : (-1 : ℂ) ^ (a : ℕ) * (-1 : ℂ) ^ (a : ℕ) = 1 := by
  fin_cases a <;> simp

end

end QCertBench.GADGETTHM
