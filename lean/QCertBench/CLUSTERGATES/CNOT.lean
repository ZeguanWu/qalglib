import QCertBench.CLUSTERGATES.Chain

/-!
# CLUSTERGATES: the CNOT gadget (RBB03 §II G 7)

By item GADGETTHM's Theorem 1, as RBB03 proves it (Eqs. (134)–(136)). Printed qubit `k` is `cnotQ (k − 1)`.

* **The measured observables** of Procedure 1: `σ_y` on qubits `2–6, 8, 12`, `σ_x` on `10, 11, 13, 14`.
* **Every outcome occurs**: one flipping stabilizer product per measured qubit (`flipC`).
* **The correlations** of Eq. (135), each from a stabilizer product:
  `σ_x^{(1)}σ_x^{(7)}σ_x^{(15)} = −K^{(1,3,4,5,7,8,13,15)} σ_y^{(3)}σ_y^{(4)}σ_y^{(5)}σ_y^{(8)}σ_x^{(13)}`,
  `σ_z^{(1)}σ_z^{(7)} = K^{(2,3,5,6)} σ_y^{(2)}σ_y^{(3)}σ_y^{(5)}σ_y^{(6)}`,
  `σ_x^{(9)}σ_x^{(15)} = K^{(9,11,13,15)} σ_x^{(11)}σ_x^{(13)}`,
  `σ_z^{(9)}σ_z^{(7)}σ_z^{(15)} = K^{(5,6,8,10,12,14)} σ_y^{(5)}σ_y^{(6)}σ_y^{(8)}σ_x^{(10)}σ_y^{(12)}σ_x^{(14)}`,
  so `λ_{x,c} = 1 + s_3 + s_4 + s_5 + s_8 + s_13`, `λ_{z,c} = s_2 + s_3 + s_5 + s_6`,
  `λ_{x,t} = s_11 + s_13`, `λ_{z,t} = s_5 + s_6 + s_8 + s_10 + s_12 + s_14` (Eq. (136)).
* **The byproduct**: `CNOT (σ_z^{e_0}σ_x^{f_0} ⊗ σ_z^{e_1}σ_x^{f_1}) = c (σ_x^{f_0}σ_z^{e_0+e_1} ⊗
  σ_x^{f_0+f_1}σ_z^{e_1}) CNOT` (item PAULI's `CNOT_conj`), which turns Eq. (84)'s `U_Σ` into Eq. (24)'s.
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.GADGETTHM QCertBench.CLUSTER

noncomputable section

/-! ## Pauli products as labelled Pauli matrices -/

/-- The label of `σ_z^a σ_x^b`: `I, X, Z, Y`. -/
def zxL (a b : Fin 2) : Fin 4 :=
  ![![0, 1], ![3, 2]] a b

/-- The phase of `σ_z^a σ_x^b`: `σ_z σ_x = i σ_y`. -/
def zxPh (a b : Fin 2) : ℂ :=
  if a = 1 ∧ b = 1 then Complex.I else 1

/-- The label of `σ_x^a σ_z^b`: `I, Z, X, Y`. -/
def xzL (a b : Fin 2) : Fin 4 :=
  ![![0, 3], ![1, 2]] a b

/-- The phase of `σ_x^a σ_z^b`: `σ_x σ_z = −i σ_y`. -/
def xzPh (a b : Fin 2) : ℂ :=
  if a = 1 ∧ b = 1 then -Complex.I else 1

lemma zx_eq (a b : Fin 2) :
    pauliZMat ^ (a : ℕ) * pauliXMat ^ (b : ℕ) = zxPh a b • pauliMat (zxL a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [zxPh, zxL, pauliMat, pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma xz_eq (a b : Fin 2) :
    pauliXMat ^ (a : ℕ) * pauliZMat ^ (b : ℕ) = xzPh a b • pauliMat (xzL a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [xzPh, xzL, pauliMat, pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma zxPh_ne (a b : Fin 2) : zxPh a b ≠ 0 := by
  unfold zxPh
  split_ifs
  · exact Complex.I_ne_zero
  · exact one_ne_zero

lemma xzPh_ne (a b : Fin 2) : xzPh a b ≠ 0 := by
  unfold xzPh
  split_ifs
  · exact neg_ne_zero.2 Complex.I_ne_zero
  · exact one_ne_zero

lemma cnotS_ne (p q : Fin 4) : cnotS p q ≠ 0 := by
  unfold cnotS
  split_ifs <;> norm_num

/-! ## `CNOT` and Pauli strings -/

lemma cnot_mul_pauliString (p q : Fin 4) :
    cliffordMat 2 .CNOT * pauliString ![p, q] =
      cnotS p q • (pauliString ![cnotA p q, cnotB p q] * cliffordMat 2 .CNOT) := by
  have hCC : (cliffordMat 2 .CNOT)ᴴ * cliffordMat 2 .CNOT = 1 := by
    have h := cliffordMat_mul_conjTranspose 2 .CNOT
    rw [cnot_conjTranspose] at h ⊢
    exact h
  calc cliffordMat 2 .CNOT * pauliString ![p, q]
      = cliffordMat 2 .CNOT * pauliString ![p, q] *
          ((cliffordMat 2 .CNOT)ᴴ * cliffordMat 2 .CNOT) := by rw [hCC, Matrix.mul_one]
    _ = cliffordMat 2 .CNOT * pauliString ![p, q] * (cliffordMat 2 .CNOT)ᴴ *
          cliffordMat 2 .CNOT := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [CNOT_conj, Matrix.smul_mul]

/-- **Moving the byproduct past `CNOT`**: `CNOT (σ_z^{e_0}σ_x^{f_0} ⊗ σ_z^{e_1}σ_x^{f_1}) =
c (σ_x^{f_0}σ_z^{e_0+e_1} ⊗ σ_x^{f_0+f_1}σ_z^{e_1}) CNOT` with `c ≠ 0`. -/
lemma cnot_zx (e0 f0 e1 f1 : Fin 2) : ∃ c : ℂ, c ≠ 0 ∧
    cliffordMat 2 .CNOT * siteProd (fun i : Fin 2 =>
        pauliZMat ^ ((![e0, e1] i : Fin 2) : ℕ) * pauliXMat ^ ((![f0, f1] i : Fin 2) : ℕ)) =
      c • (siteProd (fun i : Fin 2 =>
        pauliXMat ^ ((![f0, f0 + f1] i : Fin 2) : ℕ) * pauliZMat ^ ((![e0 + e1, e1] i : Fin 2) : ℕ)) *
          cliffordMat 2 .CNOT) := by
  have hL : siteProd (fun i : Fin 2 =>
      pauliZMat ^ ((![e0, e1] i : Fin 2) : ℕ) * pauliXMat ^ ((![f0, f1] i : Fin 2) : ℕ)) =
        (zxPh e0 f0 * zxPh e1 f1) • pauliString ![zxL e0 f0, zxL e1 f1] := by
    have h1 : ∀ i : Fin 2,
        pauliZMat ^ ((![e0, e1] i : Fin 2) : ℕ) * pauliXMat ^ ((![f0, f1] i : Fin 2) : ℕ) =
          (![zxPh e0 f0, zxPh e1 f1] i) • pauliMat (![zxL e0 f0, zxL e1 f1] i) := by
      intro i
      fin_cases i <;> exact zx_eq _ _
    rw [siteProd_congr h1, siteProd_smul_factor, Fin.prod_univ_two]
    rfl
  have hR : siteProd (fun i : Fin 2 =>
      pauliXMat ^ ((![f0, f0 + f1] i : Fin 2) : ℕ) * pauliZMat ^ ((![e0 + e1, e1] i : Fin 2) : ℕ)) =
        (xzPh f0 (e0 + e1) * xzPh (f0 + f1) e1) •
          pauliString ![xzL f0 (e0 + e1), xzL (f0 + f1) e1] := by
    have h1 : ∀ i : Fin 2,
        pauliXMat ^ ((![f0, f0 + f1] i : Fin 2) : ℕ) * pauliZMat ^ ((![e0 + e1, e1] i : Fin 2) : ℕ) =
          (![xzPh f0 (e0 + e1), xzPh (f0 + f1) e1] i) •
            pauliMat (![xzL f0 (e0 + e1), xzL (f0 + f1) e1] i) := by
      intro i
      fin_cases i <;> exact xz_eq _ _
    rw [siteProd_congr h1, siteProd_smul_factor, Fin.prod_univ_two]
    rfl
  have hlab : ∀ e0 f0 e1 f1 : Fin 2,
      (![cnotA (zxL e0 f0) (zxL e1 f1), cnotB (zxL e0 f0) (zxL e1 f1)] : Fin 2 → Fin 4) =
        ![xzL f0 (e0 + e1), xzL (f0 + f1) e1] := by
    decide
  have hx : xzPh f0 (e0 + e1) * xzPh (f0 + f1) e1 ≠ 0 := mul_ne_zero (xzPh_ne _ _) (xzPh_ne _ _)
  refine ⟨zxPh e0 f0 * zxPh e1 f1 * cnotS (zxL e0 f0) (zxL e1 f1) *
    (xzPh f0 (e0 + e1) * xzPh (f0 + f1) e1)⁻¹, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zxPh_ne _ _) (zxPh_ne _ _)) (cnotS_ne _ _))
      (inv_ne_zero hx)
  · rw [hL, hR, Matrix.mul_smul, cnot_mul_pauliString, hlab, smul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel_right₀ hx]

lemma onSite_fin2_zero (p : Fin 4) : onSite (0 : Fin 2) (pauliMat p) = vPauli ![p, 0] := by
  rw [onSite_pauliMat]
  congr 1
  funext b
  fin_cases b <;> rfl

lemma onSite_fin2_one (p : Fin 4) : onSite (1 : Fin 2) (pauliMat p) = vPauli ![0, p] := by
  rw [onSite_pauliMat]
  congr 1
  funext b
  fin_cases b <;> rfl

/-! ## The CNOT cluster -/

lemma cnot_CM : gCNOT.CM =
    {cnotQ 1, cnotQ 2, cnotQ 3, cnotQ 4, cnotQ 5, cnotQ 7, cnotQ 9, cnotQ 10, cnotQ 11, cnotQ 12,
      cnotQ 13} := by
  decide

/-- The measured Pauli labels of Procedure 1: `σ_y` on qubits `2–6, 8, 12`, `σ_x` on the others. -/
def mC (a : cnot15) : Fin 4 :=
  if a ∈ ({cnotQ 1, cnotQ 2, cnotQ 3, cnotQ 4, cnotQ 5, cnotQ 7, cnotQ 11} : Finset cnot15) then 2
  else 1

lemma blochOp_rC (a : cnot15) : blochOp (rCNOT a) = pauliMat (mC a) := by
  unfold rCNOT mC
  exact blochOp_dir _

lemma flipC : ∀ k ∈ gCNOT.CM, ∃ L : List cnot15,
    Anticommuting (stabLabel (clusterGraph cnot15) L k) (mC k) ∧
      ∀ j ∈ gCNOT.CM, j ≠ k → ¬ Anticommuting (stabLabel (clusterGraph cnot15) L j) (mC j) := by
  intro k hk
  rw [cnot_CM] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[cnotQ 0], by decide +kernel⟩
  · exact ⟨[cnotQ 0, cnotQ 1], by decide +kernel⟩
  · exact ⟨[cnotQ 1, cnotQ 2], by decide +kernel⟩
  · exact ⟨[cnotQ 6, cnotQ 5], by decide +kernel⟩
  · exact ⟨[cnotQ 6], by decide +kernel⟩
  · exact ⟨[cnotQ 8, cnotQ 9, cnotQ 10, cnotQ 11, cnotQ 13], by decide +kernel⟩
  · exact ⟨[cnotQ 8], by decide +kernel⟩
  · exact ⟨[cnotQ 9], by decide +kernel⟩
  · exact ⟨[cnotQ 12, cnotQ 14], by decide +kernel⟩
  · exact ⟨[cnotQ 13], by decide +kernel⟩
  · exact ⟨[cnotQ 14], by decide +kernel⟩

/-- `σ_x^{(1)} σ_x^{(7)} σ_x^{(15)}`. -/
def oCX0 (a : cnot15) : Fin 4 :=
  if a = cnotQ 0 ∨ a = cnotQ 6 ∨ a = cnotQ 14 then 1 else 0

/-- `σ_y^{(3)} σ_y^{(4)} σ_y^{(5)} σ_y^{(8)} σ_x^{(13)}`. -/
def mCX0 (a : cnot15) : Fin 4 :=
  if a = cnotQ 12 then 1 else if a = cnotQ 2 ∨ a = cnotQ 3 ∨ a = cnotQ 4 ∨ a = cnotQ 7 then 2 else 0

/-- `σ_z^{(1)} σ_z^{(7)}`. -/
def oCZ0 (a : cnot15) : Fin 4 :=
  if a = cnotQ 0 ∨ a = cnotQ 6 then 3 else 0

/-- `σ_y^{(2)} σ_y^{(3)} σ_y^{(5)} σ_y^{(6)}`. -/
def mCZ0 (a : cnot15) : Fin 4 :=
  if a = cnotQ 1 ∨ a = cnotQ 2 ∨ a = cnotQ 4 ∨ a = cnotQ 5 then 2 else 0

/-- `σ_x^{(9)} σ_x^{(15)}`. -/
def oCX1 (a : cnot15) : Fin 4 :=
  if a = cnotQ 8 ∨ a = cnotQ 14 then 1 else 0

/-- `σ_x^{(11)} σ_x^{(13)}`. -/
def mCX1 (a : cnot15) : Fin 4 :=
  if a = cnotQ 10 ∨ a = cnotQ 12 then 1 else 0

/-- `σ_z^{(9)} σ_z^{(7)} σ_z^{(15)}`. -/
def oCZ1 (a : cnot15) : Fin 4 :=
  if a = cnotQ 6 ∨ a = cnotQ 8 ∨ a = cnotQ 14 then 3 else 0

/-- `σ_y^{(5)} σ_y^{(6)} σ_y^{(8)} σ_x^{(10)} σ_y^{(12)} σ_x^{(14)}`. -/
def mCZ1 (a : cnot15) : Fin 4 :=
  if a = cnotQ 9 ∨ a = cnotQ 13 then 1
  else if a = cnotQ 4 ∨ a = cnotQ 5 ∨ a = cnotQ 7 ∨ a = cnotQ 11 then 2 else 0

/-- `λ_x` of Eq. (136): `1 + s_3 + s_4 + s_5 + s_8 + s_13` (control) and `s_11 + s_13` (target). -/
def lxC (s : cnot15 → Fin 2) : Fin 2 → Fin 2 :=
  ![1 + (s (cnotQ 2) + (s (cnotQ 3) + (s (cnotQ 4) + (s (cnotQ 7) + s (cnotQ 12))))),
    s (cnotQ 10) + s (cnotQ 12)]

/-- `λ_z` of Eq. (136): `s_2 + s_3 + s_5 + s_6` (control) and `s_5 + s_6 + s_8 + s_10 + s_12 + s_14`
(target). -/
def lzC (s : cnot15 → Fin 2) : Fin 2 → Fin 2 :=
  ![s (cnotQ 1) + (s (cnotQ 2) + (s (cnotQ 4) + s (cnotQ 5))),
    s (cnotQ 4) + (s (cnotQ 5) + (s (cnotQ 7) + (s (cnotQ 9) + (s (cnotQ 11) + s (cnotQ 13)))))]

lemma byproduct_cnot (s : cnot15 → Fin 2) (lx lz : Fin 2 → Fin 2) :
    byproduct gCNOT s lx lz = siteProd fun i : Fin 2 =>
      pauliZMat ^ ((![s (cnotQ 0) + lx 0, s (cnotQ 8) + lx 1] i : Fin 2) : ℕ) *
        pauliXMat ^ ((![lz 0, lz 1] i : Fin 2) : ℕ) := by
  rw [byproduct]
  exact siteProd_congr fun i => by fin_cases i <;> rfl

lemma byprodCNOT_eq (s : cnot15 → Fin 2) :
    byprodCNOT s = siteProd fun i : Fin 2 =>
      pauliXMat ^ ((![s (cnotQ 1) + s (cnotQ 2) + s (cnotQ 4) + s (cnotQ 5),
          s (cnotQ 1) + s (cnotQ 2) + s (cnotQ 7) + s (cnotQ 9) + s (cnotQ 11) + s (cnotQ 13)] i :
            Fin 2) : ℕ) *
        pauliZMat ^ ((![s (cnotQ 0) + s (cnotQ 2) + s (cnotQ 3) + s (cnotQ 4) + s (cnotQ 7) +
            s (cnotQ 8) + s (cnotQ 10) + 1, s (cnotQ 8) + s (cnotQ 10) + s (cnotQ 12)] i :
              Fin 2) : ℕ) := by
  simp only [byprodCNOT, sq]
  rfl

/-- `P^{(C_M)}_{{s}}|φ⟩` for the CNOT gadget. -/
abbrev psiC (s : cnot15 → Fin 2) : VState cnot15 :=
  vact (measProj gCNOT.CM rCNOT s) (clusterState cnot15)

/-- The correlation of the control's `σ_x` (Eq. (135)). -/
lemma corrCX0 (s : cnot15 → Fin 2) :
    vact (corrX gCNOT (cliffordMat 2 .CNOT) 0) (psiC s) = (-1 : ℂ) ^ (lxC s 0 : ℕ) • psiC s :=
  corr_of_labels gCNOT rCNOT s mC (fun a _ => blochOp_rC a) (cliffordMat 2 .CNOT) 0 1
    (cnotS 1 0) ![cnotA 1 0, cnotB 1 0] (by rw [onSite_fin2_zero]; exact CNOT_conj 1 0)
    oCX0 mCX0 [cnotQ 0, cnotQ 2, cnotQ 3, cnotQ 4, cnotQ 6, cnotQ 7, cnotQ 12, cnotQ 14]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 2
    (by decide +kernel) {cnotQ 2, cnotQ 3, cnotQ 4, cnotQ 7, cnotQ 12} (by decide +kernel) (lxC s 0)
    (by
      rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
        Finset.sum_insert (by decide +kernel), Finset.sum_pair (by decide +kernel)]
      show _ = (-1 : ℂ) ^ ((1 + (s (cnotQ 2) + (s (cnotQ 3) + (s (cnotQ 4) +
        (s (cnotQ 7) + s (cnotQ 12))))) : Fin 2) : ℕ)
      rw [neg_one_pow_add 1, Complex.I_sq]
      simp [cnotS])

/-- The correlation of the target's `σ_x` (Eq. (135)). -/
lemma corrCX1 (s : cnot15 → Fin 2) :
    vact (corrX gCNOT (cliffordMat 2 .CNOT) 1) (psiC s) = (-1 : ℂ) ^ (lxC s 1 : ℕ) • psiC s :=
  corr_of_labels gCNOT rCNOT s mC (fun a _ => blochOp_rC a) (cliffordMat 2 .CNOT) 1 1
    (cnotS 0 1) ![cnotA 0 1, cnotB 0 1] (by rw [onSite_fin2_one]; exact CNOT_conj 0 1)
    oCX1 mCX1 [cnotQ 8, cnotQ 10, cnotQ 12, cnotQ 14]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0
    (by decide +kernel) {cnotQ 10, cnotQ 12} (by decide +kernel) (lxC s 1)
    (by
      rw [Finset.sum_pair (by decide +kernel)]
      simp [cnotS, lxC])

/-- The correlation of the control's `σ_z` (Eq. (135)). -/
lemma corrCZ0 (s : cnot15 → Fin 2) :
    vact (corrZ gCNOT (cliffordMat 2 .CNOT) 0) (psiC s) = (-1 : ℂ) ^ (lzC s 0 : ℕ) • psiC s :=
  corr_of_labels gCNOT rCNOT s mC (fun a _ => blochOp_rC a) (cliffordMat 2 .CNOT) 0 3
    (cnotS 3 0) ![cnotA 3 0, cnotB 3 0] (by rw [onSite_fin2_zero]; exact CNOT_conj 3 0)
    oCZ0 mCZ0 [cnotQ 1, cnotQ 2, cnotQ 4, cnotQ 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0
    (by decide +kernel) {cnotQ 1, cnotQ 2, cnotQ 4, cnotQ 5} (by decide +kernel) (lzC s 0)
    (by
      rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
        Finset.sum_pair (by decide +kernel)]
      simp [cnotS, lzC])

/-- The correlation of the target's `σ_z` (Eq. (135)). -/
lemma corrCZ1 (s : cnot15 → Fin 2) :
    vact (corrZ gCNOT (cliffordMat 2 .CNOT) 1) (psiC s) = (-1 : ℂ) ^ (lzC s 1 : ℕ) • psiC s :=
  corr_of_labels gCNOT rCNOT s mC (fun a _ => blochOp_rC a) (cliffordMat 2 .CNOT) 1 3
    (cnotS 0 3) ![cnotA 0 3, cnotB 0 3] (by rw [onSite_fin2_one]; exact CNOT_conj 0 3)
    oCZ1 mCZ1 [cnotQ 4, cnotQ 5, cnotQ 7, cnotQ 9, cnotQ 11, cnotQ 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0
    (by decide +kernel) {cnotQ 4, cnotQ 5, cnotQ 7, cnotQ 9, cnotQ 11, cnotQ 13} (by decide +kernel)
    (lzC s 1)
    (by
      rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
        Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
        Finset.sum_pair (by decide +kernel)]
      simp [cnotS, lzC])

/-- **The CNOT gadget** (RBB03 Procedure 1, Eqs. (23)–(24); proof Eqs. (134)–(136)). -/
theorem cnotGadget : CNOTGadget := by
  intro s
  have kA : ∀ a1 a2 a4 a5 : Fin 2, a1 + (a2 + (a4 + a5)) = a1 + a2 + a4 + a5 := by decide
  have kB : ∀ a1 a2 a4 a5 a7 a9 a11 a13 : Fin 2,
      a1 + (a2 + (a4 + a5)) + (a4 + (a5 + (a7 + (a9 + (a11 + a13))))) =
        a1 + a2 + a7 + a9 + a11 + a13 := by decide +kernel
  have kC : ∀ a0 a2 a3 a4 a7 a8 a10 a12 : Fin 2,
      a0 + (1 + (a2 + (a3 + (a4 + (a7 + a12))))) + (a8 + (a10 + a12)) =
        a0 + a2 + a3 + a4 + a7 + a8 + a10 + 1 := by decide +kernel
  have kD : ∀ a8 a10 a12 : Fin 2, a8 + (a10 + a12) = a8 + a10 + a12 := by decide
  obtain ⟨c, hc, hcU⟩ := cnot_zx (s (cnotQ 0) + lxC s 0) (lzC s 0) (s (cnotQ 8) + lxC s 1) (lzC s 1)
  have hP := measProj_graphState_ne_zero (clusterGraph cnot15) gCNOT.CM rCNOT mC
    (fun a _ => blochOp_rC a) flipC s
  refine gadget_of_theorem1 gCNOT (cliffordMat 2 .CNOT) rCNOT s (lxC s) (lzC s)
    (byprodCNOT s * Gate.mat Gate.CNOT) c (cliffordMat_mem 2 .CNOT)
    (fun a _ => by unfold rCNOT; exact norm_dir _) hP ?_ ?_ hc ?_
  · intro i
    fin_cases i
    · exact corrCX0 s
    · exact corrCX1 s
  · intro i
    fin_cases i
    · exact corrCZ0 s
    · exact corrCZ1 s
  · rw [byproduct_cnot, byprodCNOT_eq,
      ← kA (s (cnotQ 1)) (s (cnotQ 2)) (s (cnotQ 4)) (s (cnotQ 5)),
      ← kB (s (cnotQ 1)) (s (cnotQ 2)) (s (cnotQ 4)) (s (cnotQ 5)) (s (cnotQ 7)) (s (cnotQ 9))
        (s (cnotQ 11)) (s (cnotQ 13)),
      ← kC (s (cnotQ 0)) (s (cnotQ 2)) (s (cnotQ 3)) (s (cnotQ 4)) (s (cnotQ 7)) (s (cnotQ 8))
        (s (cnotQ 10)) (s (cnotQ 12)),
      ← kD (s (cnotQ 8)) (s (cnotQ 10)) (s (cnotQ 12))]
    exact hcU

end

end QCertBench.CLUSTERGATES
