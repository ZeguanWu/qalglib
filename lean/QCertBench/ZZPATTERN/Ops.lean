import QCertBench.ZZPATTERN.Statement
import QCertBench.JORDANWIGNER.Main
import QCertBench.CLUSTERGATES.Main
import QCertBench.CLUSTER2DUNIV.Main

/-!
# ZZPATTERN: operator tools

Local derivation steps that both patterns use (LQRSS22 SM §I):

* **One qubit.** `R_z(φ) σ_x R_z(−φ) = r⃗(φ)·σ⃗ = σ_x e^{iφσ_z}` (`rz_conj_X`, `rz_conj_X'`); `σ_z` flips the
  outcome of the `x`–`y` projector (`Z_blochProj_Z`).
* **Rotations of a `Z`-string** on `k` wires: `R(−a) X_j R(a) = X_j R(2a)` and `R(−a) Z_j R(a) = Z_j` (item
  JORDANWIGNER's byproduct rule); the closed form placed on the outputs.
* **Operators on a cluster.** `place w (A^{(i)}) = A^{(w i)}`; operators on disjoint sites commute; the
  body projector splits into the central projector and the first round.
* **Permutation matrices** (`U_swap`): conjugation moves one-qubit operators and tensor products.
* **Eigenvalues from stabilizer products** for the first round (`eigen_X`), with item CLUSTERGATES'
  `corr_eigen`.
-/

namespace QCertBench.ZZPATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.CLUSTERGATES
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.LOCALCOMP

noncomputable section

/-! ## Signs -/

lemma sgn_add (a b : Fin 2) : sgn (a + b) = sgn a * sgn b :=
  GADGETTHM.neg_one_pow_add a b

lemma sgn_mul_self (a : Fin 2) : sgn a * sgn a = 1 :=
  GADGETTHM.neg_one_pow_mul_self a

lemma neg_one_pow_cases (k : Fin 2) : (-1 : ℝ) ^ (k : ℕ) = 1 ∨ (-1 : ℝ) ^ (k : ℕ) = -1 := by
  fin_cases k <;> simp

lemma cast_neg_one_pow (k : Fin 2) : (((-1 : ℝ) ^ (k : ℕ) : ℝ) : ℂ) = sgn k := by
  simp [sgn]

/-! ## One qubit -/

lemma blochOp_xyDir_exp (φ : ℝ) : blochOp (xyDir φ) = expPauli (-φ) 3 * pauliMat 1 := by
  rw [blochOp_xyDir_eq, expPauli_eq _ (by decide), Real.cos_neg, Real.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma rz_conj_X (φ : ℝ) : rzMat φ * pauliXMat * rzMat (-φ) = blochOp (xyDir φ) := by
  rw [rzMat_expPauli, rzMat_expPauli, ← pauliMat_one, Matrix.mul_assoc,
    pauliMat_mul_expPauli_of_anticomm (by decide) (by decide), ← Matrix.mul_assoc, expPauli_mul,
    blochOp_xyDir_exp]
  congr 3
  ring

lemma rz_conj_X' (φ : ℝ) : rzMat φ * pauliXMat * rzMat (-φ) = pauliXMat * expPauli φ 3 := by
  rw [rz_conj_X, blochOp_xyDir_exp, ← pauliMat_one,
    pauliMat_mul_expPauli_of_anticomm (by decide) (by decide)]

lemma blochOp_xyDir_sq (φ : ℝ) : blochOp (xyDir φ) * blochOp (xyDir φ) = 1 := by
  rw [blochOp_xyDir_exp, Matrix.mul_assoc, ← Matrix.mul_assoc (pauliMat 1),
    pauliMat_mul_expPauli_of_anticomm (by decide) (by decide), Matrix.mul_assoc,
    pauliMat_mul_self, Matrix.mul_one, expPauli_mul, neg_neg, neg_add_cancel, expPauli_zero]

lemma Z_blochOp_Z (φ : ℝ) : pauliZMat * blochOp (xyDir φ) * pauliZMat = -blochOp (xyDir φ) := by
  rw [blochOp_xyDir_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma Z_blochProj_Z (φ : ℝ) (t : Fin 2) :
    pauliZMat * blochProj (xyDir φ) t * pauliZMat = blochProj (xyDir φ) (t + 1) := by
  have hZZ : pauliZMat * pauliZMat = 1 := by rw [← pauliMat_three, pauliMat_mul_self]
  rw [blochProj, blochProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hZZ, Matrix.mul_smul, Matrix.smul_mul, Z_blochOp_Z]
  fin_cases t <;> simp

lemma blochProj_add_flip (r : EuclideanSpace ℝ (Fin 3)) (t : Fin 2) :
    blochProj r t + blochProj r (t + 1) = 1 := by
  fin_cases t
  · exact blochProj_add r
  · rw [add_comm]
    exact blochProj_add r

lemma onSite_expPauli_three {V : Type*} [Fintype V] [DecidableEq V] (c : V) (φ : ℝ) :
    onSite c (expPauli φ 3) = (Real.cos φ : ℂ) • (1 : VOp V) + (Complex.I * Real.sin φ) • zAt c := by
  rw [expPauli_eq _ (by decide), onSite_add, onSite_smul, onSite_smul, onSite_one, pauliMat_three]

/-! ## Operators on a vertex type -/

section Vert

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma vact_comm_apply {U W : VOp V} (h : Commute U W) (v : VState V) :
    vact U (vact W v) = vact W (vact U v) := by
  rw [← vact_mul_apply, h.eq, vact_mul_apply]

lemma zAt_mul_self (a : V) : zAt a * zAt a = (1 : VOp V) := by
  rw [zAt, ← onSite_mul, ← pauliMat_three, pauliMat_mul_self, onSite_one]

lemma onSite_blochOp_sq (a : V) (φ : ℝ) :
    onSite a (blochOp (xyDir φ)) * onSite a (blochOp (xyDir φ)) = (1 : VOp V) := by
  rw [← onSite_mul, blochOp_xyDir_sq, onSite_one]

/-- `place w (A^{(i)}) = A^{(w i)}`. -/
lemma place_onSite {k : ℕ} (w : Fin k ↪ V) (i : Fin k) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    place w (onSite i A) = onSite (w i) A := by
  ext x y
  rw [onSite_apply (w i)]
  simp only [place, Matrix.of_apply]
  rw [onSite_apply i]
  simp only [Function.comp_apply]
  by_cases h : ∀ b, b ≠ w i → x b = y b
  · rw [ite_of_pos (fun b hb => h b fun hbi => hb i hbi.symm),
      ite_of_pos (fun j hj => h (w j) fun hji => hj (w.injective hji)), ite_of_pos h]
  · rw [ite_of_neg h]
    push Not at h
    obtain ⟨b, hb, hxy⟩ := h
    by_cases hr : ∃ j, w j = b
    · obtain ⟨j, rfl⟩ := hr
      have hj : j ≠ i := fun hji => hb (by rw [hji])
      by_cases h1 : ∀ b, (∀ i, w i ≠ b) → x b = y b
      · rw [ite_of_pos h1, ite_of_neg (fun h2 => hxy (h2 j hj))]
      · rw [ite_of_neg h1]
    · push Not at hr
      rw [ite_of_neg (fun h1 => hxy (h1 b hr))]

lemma commute_onSite_place {k : ℕ} (a : V) (w : Fin k ↪ V) (h : ∀ i, w i ≠ a)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (U : Op k) : Commute (onSite a A) (place w U) :=
  place_commute (site a) w (fun _ j hj => h j hj.symm) (op1 A) U

lemma onSite_eq_siteProd' (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a A = siteProd fun b => if b = a then A else 1 := by
  rw [onSite_eq_siteProd]
  congr 1
  funext b
  by_cases h : b = a
  · subst h
    simp
  · simp [h]

lemma commute_onSite_measProj (a : V) (T : Finset V) (ha : a ∉ T) (r : V → EuclideanSpace ℝ (Fin 3))
    (s : V → Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) : Commute (onSite a A) (measProj T r s) := by
  rw [Commute, SemiconjBy, onSite_eq_siteProd', GADGETTHM.measProj, siteProd_mul, siteProd_mul]
  refine siteProd_congr fun b => ?_
  by_cases hb : b = a
  · subst hb
    simp [ha]
  · simp [hb]

/-- The body projector is the central projector after the first round. -/
lemma measProj_insert (c : V) (T : Finset V) (hc : c ∉ T) (r : V → EuclideanSpace ℝ (Fin 3))
    (s : V → Fin 2) :
    measProj (insert c T) r s = onSite c (blochProj (r c) (s c)) * measProj T r s := by
  rw [Finset.insert_eq, ← CLUSTER2DUNIV.measProj_mul_disjoint {c} T
    (Finset.disjoint_singleton_left.2 hc), onSite_eq_siteProd']
  congr 1
  rw [GADGETTHM.measProj]
  refine siteProd_congr fun b => ?_
  by_cases hb : b = c
  · subst hb
    simp
  · simp [hb]

/-- Eigenvalues of a Pauli string on a graph state after `σ_x` measurements of `T`, from a stabilizer
product `L` (decidable label checks), as item CLUSTERGATES' `corr_eigen`. -/
lemma eigen_X (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (s : V → Fin 2)
    (o : V → Fin 4) (L : List V) (ho : ∀ a ∈ T, o a = 0)
    (hmX : ∀ a, pauliXor (o a) (stabLabel G L a) ≠ 0 →
      a ∈ T ∧ pauliXor (o a) (stabLabel G L a) = 1)
    (hk : (stabPhase G L + ∑ a, (pauliPhase (o a) (stabLabel G L a) : ℕ)) % 4 = 0)
    (S : Finset V) (hS : Finset.univ.filter (fun a => pauliXor (o a) (stabLabel G L a) ≠ 0) = S)
    (k : Fin 2) (hsum : ∑ a ∈ S, s a = k) :
    vact (vPauli o) (vact (measProj T (fun _ => xDir) s) (graphState G)) =
      sgn k • vact (measProj T (fun _ => xDir) s) (graphState G) := by
  have h := corr_eigen G T (fun _ => xDir) s o (fun a => pauliXor (o a) (stabLabel G L a)) L ho
    (fun _ => rfl) (fun a ha => (hmX a ha).1)
    (fun a _ ha => by rw [(hmX a ha).2, pauliMat_one]; exact blochOp_xDir')
  rw [h, CLUSTERGATES.I_pow_mod, hk, pow_zero, one_mul, prod_sign, hS, hsum]
  rfl

/-- Two vertex Pauli strings whose product collects no phase. -/
lemma vPauli_mul_of (s t : V → Fin 4) (h : (∑ a, (pauliPhase (s a) (t a) : ℕ)) % 4 = 0) :
    vPauli s * vPauli t = vPauli fun a => pauliXor (s a) (t a) := by
  rw [vPauli_mul, CLUSTERGATES.I_pow_mod, h, pow_zero, one_smul]

/-- The first round is never empty: every outcome of `σ_x` measurements occurs, given one flipping
stabilizer list per measured qubit (item CLUSTERGATES' `measProj_graphState_ne_zero`). -/
lemma xRound_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (F : V → List V)
    (hF : ∀ k ∈ T, Anticommuting (stabLabel G (F k) k) 1 ∧
      ∀ j ∈ T, j ≠ k → ¬ Anticommuting (stabLabel G (F k) j) 1) (s : V → Fin 2) :
    vact (measProj T (fun _ => xDir) s) (graphState G) ≠ 0 :=
  measProj_graphState_ne_zero G T (fun _ => xDir) (fun _ => 1)
    (fun _ _ => by rw [pauliMat_one]; exact blochOp_xDir') (fun k hk => ⟨F k, hF k hk⟩) s

end Vert

/-! ## Rotations of a `Z`-string -/

section Rot

variable {k : ℕ}

lemma onSite_fin_eq (j : Fin k) (p : Fin 4) : onSite j (pauliMat p) = pauliString (str1 j p) := by
  rw [pauliString_str1, onWire, onSite_fin]

/-- `R(−a) X_j R(a) = X_j R(2a)` for a string `s` with one anticommuting letter on wire `j`. -/
lemma rot_conj_X (s : PauliIndex k) (j : Fin k) (h : anticommCount s (str1 j 1) = 1) (a : ℝ) :
    pauliRot s (-a) * onSite j pauliXMat * pauliRot s a = onSite j pauliXMat * pauliRot s (2 * a) := by
  have hb := byproduct s (str1 j 1) a
  rw [h, pow_one, neg_one_mul] at hb
  rw [← pauliMat_one, onSite_fin_eq, ← hb, Matrix.mul_assoc, pauliRot_mul, two_mul]

/-- `R(−a) Z_j R(a) = Z_j` for a string `s` whose letter on wire `j` commutes with `σ_z`. -/
lemma rot_conj_Z (s : PauliIndex k) (j : Fin k) (h : anticommCount s (str1 j 3) = 0) (a : ℝ) :
    pauliRot s (-a) * onSite j pauliZMat * pauliRot s a = onSite j pauliZMat := by
  have hb := byproduct s (str1 j 3) (-a)
  rw [h, pow_zero, one_mul] at hb
  rw [← pauliMat_three, onSite_fin_eq, ← hb, Matrix.mul_assoc, pauliRot_mul, neg_add_cancel,
    pauliRot_zero, Matrix.mul_one]

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma place_rot_conj_X (w : Fin k ↪ V) (s : PauliIndex k) (j : Fin k)
    (h : anticommCount s (str1 j 1) = 1) (a : ℝ) :
    place w (pauliRot s (-a)) * xAt (w j) * place w (pauliRot s a) =
      xAt (w j) * place w (pauliRot s (2 * a)) := by
  rw [xAt, ← place_onSite, ← place_mul, ← place_mul, rot_conj_X s j h, place_mul]

lemma place_rot_conj_Z (w : Fin k ↪ V) (s : PauliIndex k) (j : Fin k)
    (h : anticommCount s (str1 j 3) = 0) (a : ℝ) :
    place w (pauliRot s (-a)) * zAt (w j) * place w (pauliRot s a) = zAt (w j) := by
  rw [zAt, ← place_onSite, ← place_mul, ← place_mul, rot_conj_Z s j h]

lemma place_rot_closed (w : Fin k ↪ V) (s : PauliIndex k) (θ : ℝ) :
    place w (pauliRot s θ) =
      (Real.cos (θ / 2) : ℂ) • (1 : VOp V) - (Complex.I * Real.sin (θ / 2)) • place w (pauliString s) := by
  rw [pauliRot_closedForm, sub_eq_add_neg, ← neg_smul, place_add, place_smul, place_smul, place_one,
    neg_smul, ← sub_eq_add_neg]

lemma place_pauliString_sq (w : Fin k ↪ V) (s : PauliIndex k) :
    place w (pauliString s) * place w (pauliString s) = 1 := by
  rw [← place_mul, pauliString_mul_self, place_one]

end Rot

/-! ## Permutation matrices (`U_swap`) -/

section Perm

variable {k : ℕ}

/-- The matrix of a permutation `σ` of the wires: entry `(x, y)` is `1` exactly when `x = y ∘ σ`. -/
def permMat (σ : Equiv.Perm (Fin k)) : Op k :=
  Matrix.of fun x y => if x = y ∘ σ then 1 else 0

/-- Relabelling the bits along `σ`. -/
def bitPerm (σ : Equiv.Perm (Fin k)) : Qubits k ≃ Qubits k where
  toFun y := y ∘ σ
  invFun x := x ∘ σ.symm
  left_inv y := by funext i; simp
  right_inv x := by funext i; simp

lemma bitPerm_symm_apply (σ : Equiv.Perm (Fin k)) (x : Qubits k) (j : Fin k) :
    (bitPerm σ).symm x j = x (σ.symm j) :=
  rfl

lemma permMat_apply (σ : Equiv.Perm (Fin k)) (x y : Qubits k) :
    permMat σ x y = if x = bitPerm σ y then 1 else 0 :=
  rfl

lemma permMat_mul_apply (σ : Equiv.Perm (Fin k)) (M : Op k) (x z : Qubits k) :
    (permMat σ * M) x z = M ((bitPerm σ).symm x) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((bitPerm σ).symm x)]
  · rw [permMat_apply, Equiv.apply_symm_apply]
    simp
  · intro b _ hb
    rw [permMat_apply, ite_of_neg (fun h => hb (by rw [h, Equiv.symm_apply_apply])), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_permMat_conjTranspose_apply (σ : Equiv.Perm (Fin k)) (M : Op k) (x z : Qubits k) :
    (M * (permMat σ)ᴴ) x z = M x ((bitPerm σ).symm z) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((bitPerm σ).symm z)]
  · rw [Matrix.conjTranspose_apply, permMat_apply, Equiv.apply_symm_apply]
    simp
  · intro b _ hb
    rw [Matrix.conjTranspose_apply, permMat_apply,
      ite_of_neg (fun h => hb (by rw [h, Equiv.symm_apply_apply])), star_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma permMat_conj_apply (σ : Equiv.Perm (Fin k)) (M : Op k) (x z : Qubits k) :
    (permMat σ * M * (permMat σ)ᴴ) x z = M ((bitPerm σ).symm x) ((bitPerm σ).symm z) := by
  rw [mul_permMat_conjTranspose_apply, permMat_mul_apply]

lemma permMat_mul_conjTranspose (σ : Equiv.Perm (Fin k)) : permMat σ * (permMat σ)ᴴ = 1 := by
  ext x z
  rw [mul_permMat_conjTranspose_apply, permMat_apply, Matrix.one_apply, Equiv.apply_symm_apply]

lemma permMat_conjTranspose_mul (σ : Equiv.Perm (Fin k)) : (permMat σ)ᴴ * permMat σ = 1 := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitPerm σ x)]
  · rw [Matrix.conjTranspose_apply, permMat_apply, permMat_apply, Matrix.one_apply]
    by_cases h : x = z
    · subst h
      simp
    · rw [ite_of_neg (fun h' => h ((bitPerm σ).injective h'))]
      simp [h]
  · intro b _ hb
    rw [Matrix.conjTranspose_apply, permMat_apply, ite_of_neg hb, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma permMat_mem (σ : Equiv.Perm (Fin k)) : permMat σ ∈ unitaryGroup (Qubits k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, permMat_mul_conjTranspose]

/-- `P_σ A^{(i)} P_σ† = A^{(σ⁻¹ i)}`. -/
lemma permMat_conj_onSite (σ : Equiv.Perm (Fin k)) (i : Fin k) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    permMat σ * onSite i A * (permMat σ)ᴴ = onSite (σ.symm i) A := by
  ext x z
  rw [permMat_conj_apply, onSite_apply, onSite_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    apply h2
    intro b hb
    have := h1 (σ b) fun h'' => hb (by rw [← h'', Equiv.symm_apply_apply])
    simpa [bitPerm_symm_apply] using this
  · exfalso
    apply h1
    intro j hj
    simpa [bitPerm_symm_apply] using h2 (σ.symm j) fun h' => hj (σ.symm.injective h')
  · rfl

/-- `P_σ (⊗_i B_i) P_σ† = ⊗_i B_{σ i}`. -/
lemma permMat_conj_siteProd (σ : Equiv.Perm (Fin k)) (B : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    permMat σ * siteProd B * (permMat σ)ᴴ = siteProd fun i => B (σ i) := by
  ext x z
  rw [permMat_conj_apply, siteProd_apply, siteProd_apply]
  simp only [bitPerm_symm_apply]
  rw [← Equiv.prod_comp σ (fun a => B a (x (σ.symm a)) (z (σ.symm a)))]
  simp

lemma swapMat_eq : swapMat = permMat (Equiv.swap 0 1) := by
  ext x y
  simp only [swapMat, permMat, Matrix.of_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

lemma swap13_eq : swap13 = permMat (Equiv.swap 0 2) := by
  ext x y
  simp only [swap13, permMat, Matrix.of_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

end Perm

end

end QCertBench.ZZPATTERN
