import QCertBench.CLUSTER2DUNIV.Statement
import QCertBench.CIRCUIT.Gates
import QCertBench.VREG.Sites
import QCertBench.HADAMARDTEST.Basic

/-!
# CLUSTER2DUNIV: byproducts, their propagation and the readout (proof)

RBB03 Eqs. (70)–(78), in coordinates on the logical register:
* a byproduct `⊗_i σ_x^{x_i} σ_z^{z_i}` has the entries `[u = v + x] (−1)^{z·v}` (`byp_apply`);
* a one-qubit gate passes a byproduct by a `2 × 2` identity on its qubit (`single_step`);
* CNOT is the permutation `y ↦ y` with `y_t` replaced by `y_t + y_c` (`embed_cnot_apply`), so it
  passes a byproduct by the substitution of Eq. (72) (`cnot_step`);
* two byproducts multiply to their sum up to a sign (`byp_mul`).
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTERGATES

noncomputable section

/-! ## Signs and one-qubit Pauli powers -/

lemma neg_one_pow_fin_add (a b : Fin 2) :
    (-1 : ℂ) ^ ((a + b : Fin 2) : ℕ) = (-1) ^ (a : ℕ) * (-1) ^ (b : ℕ) := by
  fin_cases a <;> fin_cases b <;> simp

lemma prod_neg_one_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → Fin 2) :
    ∏ i ∈ s, (-1 : ℂ) ^ ((g i : Fin 2) : ℕ) = (-1) ^ ((∑ i ∈ s, g i : Fin 2) : ℕ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, neg_one_pow_fin_add]

lemma norm_neg_one_pow_fin (a : Fin 2) : ‖(-1 : ℂ) ^ (a : ℕ)‖ = 1 := by
  simp

/-- The entries of `σ_x^a σ_z^c`: `[u = v + a] (−1)^{c v}`. -/
lemma xz_apply (a c u v : Fin 2) :
    (pauliXMat ^ (a : ℕ) * pauliZMat ^ (c : ℕ)) u v =
      if u = v + a then (-1 : ℂ) ^ ((c * v : Fin 2) : ℕ) else 0 := by
  fin_cases a <;> fin_cases c <;> fin_cases u <;> fin_cases v <;>
    simp [pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The entries of a byproduct**: `byp (x, z)` maps `|v⟩` to `(−1)^{z·v} |v + x⟩`. -/
lemma byp_apply {n : ℕ} (b : (Fin n → Fin 2) × (Fin n → Fin 2)) (u v : Qubits n) :
    byp b u v = if u = v + b.1 then (-1 : ℂ) ^ ((∑ i, b.2 i * v i : Fin 2) : ℕ) else 0 := by
  rw [byp, siteProd_apply]
  simp only [xz_apply]
  rw [Fintype.prod_ite_zero]
  by_cases h : u = v + b.1
  · rw [ite_eq_left (show ∀ i, u i = v i + b.1 i from fun i => by rw [h]; rfl), ite_eq_left h,
      prod_neg_one_pow]
  · rw [ite_eq_right (show ¬ ∀ i, u i = v i + b.1 i from fun hall => h (funext hall)),
      ite_eq_right h]

lemma xz_mul_conj (a c : Fin 2) :
    pauliXMat ^ (a : ℕ) * pauliZMat ^ (c : ℕ) * (pauliXMat ^ (a : ℕ) * pauliZMat ^ (c : ℕ))ᴴ = 1 := by
  fin_cases a <;> fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

/-- A byproduct is unitary. -/
lemma byp_mul_conj {n : ℕ} (b : (Fin n → Fin 2) × (Fin n → Fin 2)) : byp b * (byp b)ᴴ = 1 := by
  rw [byp, siteProd_conjTranspose, siteProd_mul]
  simp only [xz_mul_conj]
  exact siteProd_one

lemma byp_mem_unitaryGroup {n : ℕ} (b : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    byp b ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact byp_mul_conj b

/-! ## Tensor products with a scalar or a gate at one qubit -/

lemma siteProd_update_smul {n : ℕ} (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) (κ : ℂ) :
    siteProd (Function.update B i (κ • B i)) = κ • siteProd B := by
  ext x y
  rw [Matrix.smul_apply, siteProd_apply, siteProd_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma siteProd_smul {n : ℕ} (κ : Fin n → ℂ) (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    siteProd (fun i => κ i • B i) = (∏ i, κ i) • siteProd B := by
  ext x y
  rw [Matrix.smul_apply, siteProd_apply, siteProd_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

lemma embed_eq_place {k n : ℕ} (w : Fin k ↪ Fin n) (U : Op k) : embed w U = place w U := by
  ext x y
  rw [embed_apply]
  simp only [place, Matrix.of_apply]
  by_cases h : Agree w x y
  · rw [ite_eq_left h, ite_eq_left (show ∀ b, (∀ i, w i ≠ b) → x b = y b from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ ∀ b, (∀ i, w i ≠ b) → x b = y b from h)]

lemma embed_site_eq {n : ℕ} (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embed (site i) (op1 A) = siteProd (Function.update (fun _ => 1) i A) := by
  rw [embed_eq_place]
  exact onSite_eq_siteProd i A

/-- **A one-qubit gate passes a byproduct** when it does so on its qubit. -/
lemma single_step {n : ℕ} (i : Fin n) (A A' : Matrix (Fin 2) (Fin 2) ℂ)
    (b : (Fin n → Fin 2) × (Fin n → Fin 2)) (a' c' : Fin 2) (κ : ℂ)
    (h : A * (pauliXMat ^ (b.1 i : ℕ) * pauliZMat ^ (b.2 i : ℕ)) =
      κ • (pauliXMat ^ (a' : ℕ) * pauliZMat ^ (c' : ℕ) * A')) :
    embed (site i) (op1 A) * byp b =
      κ • (byp (Function.update b.1 i a', Function.update b.2 i c') * embed (site i) (op1 A')) := by
  rw [embed_site_eq, embed_site_eq, byp, byp, siteProd_mul, siteProd_mul, ← siteProd_update_smul _ i κ]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, h]
  · simp only [Function.update_of_ne hj, Matrix.one_mul, Matrix.mul_one]

/-! ## CNOT -/

/-- `y` with `y_t` replaced by `y_t + y_c`: the action of `CNOT(c, t)` on labels. -/
def flipC {n : ℕ} (c t : Fin n) (y : Qubits n) : Qubits n :=
  Function.update y t (y t + y c)

lemma fin2_add_add_self (a b : Fin 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

lemma flipC_flipC {n : ℕ} {c t : Fin n} (h : c ≠ t) (y : Qubits n) :
    flipC c t (flipC c t y) = y := by
  funext j
  by_cases hj : j = t
  · subst hj
    simp only [flipC, Function.update_self, Function.update_of_ne h, fin2_add_add_self]
  · simp only [flipC, Function.update_of_ne hj]

lemma flipC_add {n : ℕ} (c t : Fin n) (y w : Qubits n) :
    flipC c t (y + w) = flipC c t y + flipC c t w := by
  funext j
  by_cases hj : j = t
  · subst hj
    simp only [flipC, Function.update_self, Pi.add_apply]
    abel
  · simp only [flipC, Function.update_of_ne hj, Pi.add_apply]

lemma cnot_apply (x y : Qubits 2) :
    Gate.mat Gate.CNOT x y = if x = ![y 0, y 0 + y 1] then 1 else 0 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, y = ![a, b] := ⟨y 0, y 1, by
    funext i
    fin_cases i <;> rfl⟩
  have h := congrArg (fun v : State 2 => v x) (gate_actions.2.2.2.2.1 a b)
  simp only [act_ket, PiLp.toLp_apply, ket_apply] at h
  rw [h]
  rfl

/-- **`CNOT(c, t)` on the logical register** is the permutation `flipC c t`. -/
lemma embed_cnot_apply {n : ℕ} {c t : Fin n} (h : c ≠ t) (x y : Qubits n) :
    embed (sitePair c t h) (Gate.mat Gate.CNOT) x y = if x = flipC c t y then 1 else 0 := by
  rw [embed_apply, cnot_apply]
  have hw0 : (sitePair c t h) 0 = c := rfl
  have hw1 : (sitePair c t h) 1 = t := rfl
  by_cases hx : x = flipC c t y
  · subst hx
    rw [ite_eq_left (show (Agree (sitePair c t h) (flipC c t y) y) from fun j hj => by
      have hjt : j ≠ t := fun e => hj 1 (hw1.trans e.symm)
      simp only [flipC, Function.update_of_ne hjt]), ite_eq_left, ite_eq_left rfl]
    funext k
    fin_cases k
    · show flipC c t y c = y c
      simp only [flipC, Function.update_of_ne h]
    · show flipC c t y t = y c + y t
      simp only [flipC, Function.update_self]
      exact add_comm _ _
  · rw [ite_eq_right hx]
    split_ifs with hA hv
    · exfalso
      apply hx
      funext j
      by_cases hjt : j = t
      · subst hjt
        have := congrFun hv 1
        simp only [Function.comp_apply, hw1, hw0, Matrix.cons_val_one] at this
        simp only [flipC, Function.update_self, this]
        exact add_comm _ _
      · by_cases hjc : j = c
        · subst hjc
          have := congrFun hv 0
          simp only [Function.comp_apply, hw0, Matrix.cons_val_zero] at this
          simp only [flipC, Function.update_of_ne hjt, this]
        · rw [hA j fun k => by fin_cases k <;> simp [hw0, hw1, Ne.symm hjc, Ne.symm hjt]]
          simp only [flipC, Function.update_of_ne hjt]
    · rfl
    · rfl

lemma perm_mul_apply {n : ℕ} {c t : Fin n} (h : c ≠ t) (M : Op n) (u v : Qubits n) :
    (embed (sitePair c t h) (Gate.mat Gate.CNOT) * M) u v = M (flipC c t u) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipC c t u)]
  · rw [embed_cnot_apply, ite_eq_left (flipC_flipC h u).symm, one_mul]
  · intro w _ hw
    rw [embed_cnot_apply, ite_eq_right, zero_mul]
    intro hu
    exact hw (by rw [hu, flipC_flipC h])
  · simp

lemma mul_perm_apply {n : ℕ} {c t : Fin n} (h : c ≠ t) (M : Op n) (u v : Qubits n) :
    (M * embed (sitePair c t h) (Gate.mat Gate.CNOT)) u v = M u (flipC c t v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipC c t v)]
  · rw [embed_cnot_apply, ite_eq_left rfl, mul_one]
  · intro w _ hw
    rw [embed_cnot_apply, ite_eq_right hw, mul_zero]
  · simp

open Fin.CommRing in
lemma two_eq_zero_fin2 : (2 : Fin 2) = 0 := rfl

open Fin.CommRing in
lemma sum_update_mul {n : ℕ} {c t : Fin n} (h : c ≠ t) (z v : Qubits n) :
    (∑ i, Function.update z c (z c + z t) i * flipC c t v i : Fin 2) = ∑ i, z i * v i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ t⟩),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ t⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase c).erase t,
      Function.update z c (z c + z t) i * flipC c t v i = ∑ i ∈ (Finset.univ.erase c).erase t, z i * v i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hit : i ≠ t := Finset.ne_of_mem_erase hi
    have hic : i ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp only [flipC, Function.update_of_ne hit, Function.update_of_ne hic]
  rw [hrest]
  simp only [flipC, Function.update_self, Function.update_of_ne h, Function.update_of_ne h.symm]
  linear_combination (z t * v c) * two_eq_zero_fin2

/-- **RBB03 Eq. (72) on the logical register**: `CNOT(c, t) U_Σ = U_Σ′ CNOT(c, t)` with the
exponents propagated. -/
lemma cnot_step {n : ℕ} {c t : Fin n} (h : c ≠ t) (b : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    embed (sitePair c t h) (Gate.mat Gate.CNOT) * byp b =
      byp (propagate (.cnot c t h) b) * embed (sitePair c t h) (Gate.mat Gate.CNOT) := by
  ext u v
  rw [perm_mul_apply, mul_perm_apply, byp_apply, byp_apply]
  have hprop : (propagate (.cnot c t h) b).1 = flipC c t b.1 := rfl
  have hcond : flipC c t u = v + b.1 ↔ u = flipC c t v + (propagate (.cnot c t h) b).1 := by
    rw [hprop, ← flipC_add]
    constructor
    · intro hu
      rw [← hu, flipC_flipC h]
    · intro hu
      rw [hu, flipC_flipC h]
  by_cases hu : flipC c t u = v + b.1
  · rw [ite_eq_left hu, ite_eq_left (hcond.1 hu)]
    exact congrArg (fun k : Fin 2 => (-1 : ℂ) ^ (k : ℕ)) (sum_update_mul h b.2 v).symm
  · rw [ite_eq_right hu, ite_eq_right (fun h' => hu (hcond.2 h'))]

/-! ## The one-qubit gates -/

lemma uxMat_mul_Z (α : ℝ) : uxMat α * pauliZMat = pauliZMat * uxMat (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uxMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, neg_div, Real.cos_neg,
      Real.sin_neg]

lemma uzMat_mul_X (α : ℝ) : uzMat α * pauliXMat = pauliXMat * uzMat (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uzMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

lemma uzMat_mul_Z (α : ℝ) : uzMat α * pauliZMat = pauliZMat * uzMat α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uzMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma uxMat_mul_X (α : ℝ) : uxMat α * pauliXMat = pauliXMat * uxMat α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uxMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **RBB03 Eq. (73)**, first relation. -/
lemma uRot_mul_X (ξ η ζ : ℝ) : uRot ξ η ζ * pauliXMat = pauliXMat * uRot ξ (-η) ζ := by
  simp only [uRot, Matrix.mul_assoc, uxMat_mul_X]
  rw [← Matrix.mul_assoc (uzMat η), uzMat_mul_X, Matrix.mul_assoc, ← Matrix.mul_assoc (uxMat ζ),
    uxMat_mul_X, Matrix.mul_assoc]

/-- **RBB03 Eq. (73)**, second relation. -/
lemma uRot_mul_Z (ξ η ζ : ℝ) : uRot ξ η ζ * pauliZMat = pauliZMat * uRot (-ξ) η (-ζ) := by
  simp only [uRot, Matrix.mul_assoc, uxMat_mul_Z]
  rw [← Matrix.mul_assoc (uzMat η), uzMat_mul_Z, Matrix.mul_assoc, ← Matrix.mul_assoc (uxMat ζ),
    uxMat_mul_Z, Matrix.mul_assoc]

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma uRot_xz (ξ η ζ : ℝ) (a c : Fin 2) :
    uRot ((-1) ^ (c : ℕ) * ξ) ((-1) ^ (a : ℕ) * η) ((-1) ^ (c : ℕ) * ζ) *
        (pauliXMat ^ (a : ℕ) * pauliZMat ^ (c : ℕ)) =
      (1 : ℂ) • (pauliXMat ^ (a : ℕ) * pauliZMat ^ (c : ℕ) * uRot ξ η ζ) := by
  rw [one_smul]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      Matrix.mul_one]
  · rw [uRot_mul_Z, neg_neg, neg_neg]
  · rw [uRot_mul_X, neg_neg]
  · rw [← Matrix.mul_assoc, uRot_mul_X, Matrix.mul_assoc, uRot_mul_Z]
    simp only [neg_neg, Matrix.mul_assoc]

lemma had_xz (a c : Fin 2) :
    hadamardMat * (pauliXMat ^ (a : ℕ) * pauliZMat ^ (c : ℕ)) =
      (-1 : ℂ) ^ ((a * c : Fin 2) : ℕ) • (pauliXMat ^ (c : ℕ) * pauliZMat ^ (a : ℕ) * hadamardMat) := by
  fin_cases a <;> fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma uzMat_pi_half_X :
    uzMat (Real.pi / 2) * pauliXMat = Complex.I • (pauliXMat * pauliZMat * uzMat (Real.pi / 2)) := by
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) / 2 by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have h2 : Complex.exp ((((Real.pi / 2 : ℝ) : ℂ)) / 2 * Complex.I) =
      Complex.exp (-((((Real.pi / 2 : ℝ) : ℂ)) / 2) * Complex.I) *
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hI] at h2
  rw [uzMat, h2]
  generalize Complex.exp (-((((Real.pi / 2 : ℝ) : ℂ)) / 2) * Complex.I) = e
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | ring1
      | linear_combination e * Complex.I_sq

lemma phaseS_xz (a c : Fin 2) :
    uzMat (Real.pi / 2) * (pauliXMat ^ (a : ℕ) * pauliZMat ^ (c : ℕ)) =
      Complex.I ^ (a : ℕ) •
        (pauliXMat ^ (a : ℕ) * pauliZMat ^ ((c + a : Fin 2) : ℕ) * uzMat (Real.pi / 2)) := by
  have hZZ : pauliZMat * pauliZMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (1 + 1 : Fin 2) = 0 := rfl
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, Matrix.one_mul,
      Matrix.mul_one, zero_add, add_zero, h11]
  · exact uzMat_mul_Z _
  · exact uzMat_pi_half_X
  · rw [← Matrix.mul_assoc, uzMat_pi_half_X, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_assoc, uzMat_mul_Z, Matrix.mul_assoc, ← Matrix.mul_assoc pauliZMat, hZZ,
      Matrix.one_mul]

/-! ## Products of byproducts -/

lemma xz_mul_xz (a c a' c' : Fin 2) :
    pauliXMat ^ (a : ℕ) * pauliZMat ^ (c : ℕ) * (pauliXMat ^ (a' : ℕ) * pauliZMat ^ (c' : ℕ)) =
      (-1 : ℂ) ^ ((c * a' : Fin 2) : ℕ) •
        (pauliXMat ^ ((a' + a : Fin 2) : ℕ) * pauliZMat ^ ((c' + c : Fin 2) : ℕ)) := by
  fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;> ext i j <;> fin_cases i <;>
    fin_cases j <;> simp [pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Two byproducts multiply to their sum**, up to a sign. -/
lemma byp_mul {n : ℕ} (B p : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ byp B * byp p = κ • byp (p + B) := by
  refine ⟨∏ i, (-1 : ℂ) ^ ((B.2 i * p.1 i : Fin 2) : ℕ), by simp [Finset.prod_eq_one], ?_⟩
  rw [byp, byp, byp, siteProd_mul, ← siteProd_smul]
  congr 1
  funext i
  exact xz_mul_xz _ _ _ _

/-! ## The claims of RBB03 §II E -/

lemma embed_pair01 (U : Op 2) (h : (0 : Fin 2) ≠ 1) : embed (sitePair 0 1 h) U = U := by
  ext x y
  have hA : Agree (sitePair 0 1 h) x y := fun j hj => by
    fin_cases j
    · exact absurd rfl (hj 0)
    · exact absurd rfl (hj 1)
  have hx : x ∘ sitePair 0 1 h = x := by
    funext k
    fin_cases k <;> rfl
  have hy : y ∘ sitePair 0 1 h = y := by
    funext k
    fin_cases k <;> rfl
  rw [embed_apply, ite_eq_left hA, hx, hy]

lemma had_X : hadamardMat * pauliXMat = pauliZMat * hadamardMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma had_Z : hadamardMat * pauliZMat = pauliXMat * hadamardMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_eq : pauliYMat = Complex.I • (pauliXMat * pauliZMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliYMat, pauliXMat, pauliZMat]

/-- **RBB03 Eqs. (72)–(74)** as printed. -/
theorem printedRelations : PrintedRelations := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have key : ∀ b : (Fin 2 → Fin 2) × (Fin 2 → Fin 2), Gate.mat Gate.CNOT * byp b =
      byp (propagate (.cnot 0 1 h01) b) * Gate.mat Gate.CNOT := fun b => by
    have := cnot_step h01 b
    rwa [embed_pair01] at this
  have hp : ∀ b b' : (Fin 2 → Fin 2) × (Fin 2 → Fin 2), propagate (.cnot 0 1 h01) b = b' →
      Gate.mat Gate.CNOT * byp b = byp b' * Gate.mat Gate.CNOT := fun b b' hb => by
    rw [key, hb]
  refine ⟨hp _ _ ?_, hp _ _ ?_, hp _ _ ?_, hp _ _ ?_, fun ξ η ζ => ⟨uRot_mul_X ξ η ζ,
    uRot_mul_Z ξ η ζ⟩, had_X, had_Z, ?_, uzMat_mul_Z _⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  · rw [uzMat_pi_half_X, pauliY_eq, Matrix.smul_mul]

/-- A rotation adapted to the byproduct before it is the rotation after the byproduct (Eq. (73)). -/
lemma rot_step {n : ℕ} (i : Fin n) (ξ η ζ : ℝ) (b : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    symOp (adapt (.rot i ξ η ζ) b) * byp b = byp b * symOp (.rot i ξ η ζ) := by
  have h := single_step i _ (uRot ξ η ζ) b (b.1 i) (b.2 i) 1 (uRot_xz ξ η ζ (b.1 i) (b.2 i))
  rw [Function.update_eq_self, Function.update_eq_self, one_smul] at h
  exact h

/-- **One step of the propagation** (RBB03 Eqs. (72)–(74), (77)–(78)). -/
lemma prop_step {n : ℕ} (g : Sym n) (b : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ symOp (adapt g b) * byp b = c • (byp (propagate g b) * symOp g) := by
  cases g with
  | cnot c t h => exact ⟨1, norm_one, by rw [one_smul]; exact cnot_step h b⟩
  | rot i ξ η ζ => exact ⟨1, norm_one, by rw [one_smul]; exact rot_step i ξ η ζ b⟩
  | had i =>
    refine ⟨(-1 : ℂ) ^ ((b.1 i * b.2 i : Fin 2) : ℕ), by simp, ?_⟩
    exact single_step i hadamardMat hadamardMat b (b.2 i) (b.1 i) _ (had_xz (b.1 i) (b.2 i))
  | phaseS i =>
    refine ⟨Complex.I ^ ((b.1 i : Fin 2) : ℕ), by simp, ?_⟩
    have h := single_step i (uzMat (Real.pi / 2)) (uzMat (Real.pi / 2)) b (b.1 i) (b.2 i + b.1 i) _
      (phaseS_xz (b.1 i) (b.2 i))
    rw [Function.update_eq_self] at h
    exact h

/-- **RBB03 Eqs. (75)–(78).** -/
theorem propagation : Propagation := by
  refine ⟨fun n g b => prop_step g b, ?_, ?_, ?_⟩
  · intro n L
    induction L with
    | nil =>
      intro b
      refine ⟨1, norm_one, ?_⟩
      show 1 * byp b = 1 • (byp b * 1)
      rw [Matrix.one_mul, Matrix.mul_one, one_smul]
    | cons gB L ih =>
      intro b
      obtain ⟨g, B⟩ := gB
      obtain ⟨c₁, hc₁, h1⟩ := prop_step g b
      obtain ⟨κ, hκ, hk⟩ := byp_mul B (propagate g b)
      obtain ⟨c₂, hc₂, h2⟩ := ih (propagate g b + B)
      refine ⟨c₁ * κ * c₂, by rw [norm_mul, norm_mul, hc₁, hκ, hc₂, one_mul, one_mul], ?_⟩
      show stepsOp L (propagate g b + B) * (byp B * symOp (adapt g b)) * byp b =
        (c₁ * κ * c₂) • (byp (accByp L (propagate g b + B)) * (symsOp (L.map Prod.fst) * symOp g))
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.mul_smul,
        ← Matrix.mul_assoc (byp B), hk, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, h2,
        Matrix.smul_mul, smul_smul, smul_smul, Matrix.mul_assoc]
  · intro n g b hg
    cases g with
    | rot i ξ η ζ => exact absurd rfl (hg i ξ η ζ)
    | cnot c t h => rfl
    | had i => rfl
    | phaseS i => rfl
  · intro n i ξ η ζ b
    calc symOp (adapt (.rot i ξ η ζ) b)
        = symOp (adapt (.rot i ξ η ζ) b) * (byp b * (byp b)ᴴ) := by
          rw [byp_mul_conj, Matrix.mul_one]
      _ = byp b * symOp (.rot i ξ η ζ) * (byp b)ᴴ := by
          rw [← Matrix.mul_assoc, rot_step]

lemma add_add_self_fin2 {n : ℕ} (s x : Fin n → Fin 2) : s + x + x = s := by
  funext i
  exact fin2_add_add_self (s i) (x i)

/-- **RBB03 Eqs. (70)–(71).** -/
theorem readout : Readout := by
  intro n b s
  have hop : proj s * byp b = byp b * proj (s + b.1) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single s, Finset.sum_eq_single (s + b.1)]
    · simp only [proj, Matrix.single_apply, byp_apply]
      by_cases hu : u = s
      · subst hu
        by_cases hv : v = u + b.1
        · subst hv
          simp [add_add_self_fin2]
        · have hv' : ¬ u = v + b.1 := fun h => hv (by rw [h, add_add_self_fin2])
          simp [hv', Ne.symm hv]
      · have hu' : ¬ u = s + b.1 + b.1 := by rwa [add_add_self_fin2]
        simp [Ne.symm hu, hu']
    · intro w _ hw
      simp [proj, Ne.symm hw]
    · simp
    · intro w _ hw
      simp [proj, Ne.symm hw]
    · simp
  have hc : ∀ (U V : Op n) (ψ : State n), act (U * V) ψ = act U (act V ψ) := fun U V ψ => by
    rw [act_mul]
    rfl
  refine ⟨hop, fun φ => ?_⟩
  rw [← hc, hop, hc, QCertBench.HADAMARDTEST.norm_act_unitary (byp_mem_unitaryGroup b)]

end

end QCertBench.CLUSTER2DUNIV
