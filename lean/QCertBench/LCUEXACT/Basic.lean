import QCertBench.LCUEXACT.Statement
import QCertBench.BLOCKENC.Sanity
import QCertBench.CIRCUIT.Measure

/-!
# LCUEXACT: the identity and its consequences

The proof is the sources' expansion of the product (LC16 Eq. (10); AGGW17's proof of Lemma 38):
`(⟨0| ⊗ I)(A† ⊗ I) = (A|0⟩)† ⊗ I`, so the block is `(⟨G| ⊗ I)V(|G⟩ ⊗ I)` for `|G⟩ = A|0⟩`, and
SELECT is block diagonal in the index, so this is `∑_x |⟨x|G⟩|² selOp U x = ∑_i (a_i/‖a‖₁) U_i`.

Lemmas that later items can reuse:
* labels of two registers: `sum_append`, `append_inj`, `op_ext_append`, `state_ext_append`,
  `tensor_append`, `reindex_kronecker_apply`;
* SELECT: `select_apply`, `select_mem_unitaryGroup`;
* PREPARE's state: `normOne_pos`, `sum_labels`, `star_prepState_mul_self`, `norm_prepState`;
* the block: `ancIn_conj_apply`, `block_lcuOp`, `block_lcuOp_select`,
  `measProj_act_tensor_zero` (postselecting the index register on `|0⟩` applies the block).
-/

namespace QCertBench.LCUEXACT

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace

noncomputable section

variable {m b s : ℕ}

/-! ## Labels of two registers side by side -/

lemma sum_append {M : Type*} [AddCommMonoid M] (f : Qubits (b + s) → M) :
    ∑ z, f z = ∑ x : Qubits b, ∑ y : Qubits s, f (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv b s) _ _ fun p => rfl).symm

lemma append_inj {x x' : Qubits b} {y y' : Qubits s} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have h1 := (eq_append_iff _ x' y').1 h
    simp only [Fin.append_left, Fin.append_right] at h1
    exact h1
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Two operators on `b + s` qubits agree if they agree on all pairs of joined labels. -/
lemma op_ext_append {M N : Op (b + s)}
    (h : ∀ x y x' y', M (Fin.append x y) (Fin.append x' y') = N (Fin.append x y) (Fin.append x' y')) :
    M = N := by
  ext z z'
  simpa only [Fin.append_castAdd_natAdd] using
    h (fun i => z (Fin.castAdd s i)) (fun j => z (Fin.natAdd b j))
      (fun i => z' (Fin.castAdd s i)) (fun j => z' (Fin.natAdd b j))

lemma state_ext_append {φ χ : State (b + s)}
    (h : ∀ x y, φ (Fin.append x y) = χ (Fin.append x y)) : φ = χ := by
  ext z
  simpa only [Fin.append_castAdd_natAdd] using
    h (fun i => z (Fin.castAdd s i)) (fun j => z (Fin.natAdd b j))

lemma tensor_append (u : State b) (v : State s) (x : Qubits b) (y : Qubits s) :
    tensor u v (Fin.append x y) = u x * v y := by
  rw [tensor_apply]
  simp only [Fin.append_left, Fin.append_right]

lemma reindex_kronecker_apply (M : Op b) (N : Op s) (x x' : Qubits b) (y y' : Qubits s) :
    reindex (Fin.appendEquiv b s) (Fin.appendEquiv b s) (M ⊗ₖ N) (Fin.append x y)
      (Fin.append x' y') = M x x' * N y y' := by
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply]
  simp only [Fin.append_left, Fin.append_right]

/-! ## SELECT -/

lemma selOp_mem_unitaryGroup {U : Fin m → Op s} (hU : ∀ i, U i ∈ unitaryGroup (Qubits s) ℂ)
    (x : Qubits b) : selOp U x ∈ unitaryGroup (Qubits s) ℂ := by
  unfold selOp
  split_ifs
  · exact hU _
  · exact one_mem _

/-- SELECT is block diagonal in the index: entry `(x y, x' y')` is `[x = x'] (selOp U x) y y'`. -/
lemma select_apply (U : Fin m → Op s) (x x' : Qubits b) (y y' : Qubits s) :
    select b U (Fin.append x y) (Fin.append x' y') = if x = x' then selOp U x y y' else 0 := by
  rw [select, reindex_apply, submatrix_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply, Matrix.sum_apply]
  simp only [Fin.append_left, Fin.append_right, kroneckerMap_apply, proj, single_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single x]
    · simp
    · intro x'' _ hx
      simp [hx]
    · simp
  · refine Finset.sum_eq_zero fun x'' _ => ?_
    rw [ite_eq_right fun h' => h (h'.1.symm.trans h'.2), zero_mul]

/-- SELECT is unitary when every `U_i` is. -/
lemma select_mem_unitaryGroup {U : Fin m → Op s} (hU : ∀ i, U i ∈ unitaryGroup (Qubits s) ℂ) :
    select b U ∈ unitaryGroup (Qubits (b + s)) ℂ := by
  rw [mem_unitaryGroup_iff]
  refine op_ext_append fun x y x' y' => ?_
  rw [mul_apply, sum_append]
  simp only [one_apply, append_inj, star_apply, select_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hx : x = x'
    · subst hx
      have h := congrFun (congrFun (mem_unitaryGroup_iff.1 (selOp_mem_unitaryGroup hU (b := b) x)) y) y'
      rw [mul_apply, one_apply] at h
      simpa [star_apply] using h
    · simp [hx, Ne.symm hx]
  · intro x'' _ hx''
    simp [Ne.symm hx'']
  · simp

/-! ## PREPARE's state -/

lemma normOne_nonneg (a : Fin m → ℝ) : 0 ≤ normOne a :=
  Finset.sum_nonneg fun i _ => abs_nonneg (a i)

lemma normOne_pos {a : Fin m → ℝ} (ha0 : a ≠ 0) : 0 < normOne a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
  exact lt_of_lt_of_le (abs_pos.2 hi)
    (Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i))

lemma normOne_eq_sum {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) : normOne a = ∑ i, a i :=
  Finset.sum_congr rfl fun i _ => abs_of_nonneg (ha i)

lemma sum_toNat_range {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ z : Qubits b, G (toNat z) = ∑ i ∈ Finset.range (2 ^ b), G i := by
  refine Finset.sum_nbij toNat (fun z _ => Finset.mem_range.2 (toNat_lt z)) ?_ ?_ fun _ _ => rfl
  · simpa [Finset.coe_univ] using (toNat_bijOn (n := b)).injOn
  · simpa [Finset.coe_univ, Finset.coe_range] using (toNat_bijOn (n := b)).surjOn

/-- A sum over the used labels `toNat x < m` of `b` qubits is a sum over `Fin m`. -/
lemma sum_labels (hm : m ≤ 2 ^ b) {M : Type*} [AddCommMonoid M] (F : Fin m → M) :
    ∑ x : Qubits b, (if h : toNat x < m then F ⟨toNat x, h⟩ else 0) = ∑ i, F i := by
  have h := sum_toNat_range (b := b) (fun n => if h : n < m then F ⟨n, h⟩ else 0)
  rw [h, ← Finset.sum_subset (Finset.range_subset_range.2 hm), ← Fin.sum_univ_eq_sum_range]
  · simp
  · intro n _ hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [not_lt.2 hn]

lemma prepState_apply (a : Fin m → ℝ) (x : Qubits b) :
    prepState b a x =
      if h : toNat x < m then ((Real.sqrt (a ⟨toNat x, h⟩ / normOne a) : ℝ) : ℂ) else 0 :=
  rfl

/-- `|⟨x|G⟩|²`: the label `x` has weight `a_{toNat x}/‖a‖₁` when used, and `0` otherwise. -/
lemma star_prepState_mul_self {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (x : Qubits b) :
    star (prepState b a x) * prepState b a x =
      if h : toNat x < m then ((a ⟨toNat x, h⟩ / normOne a : ℝ) : ℂ) else 0 := by
  rw [prepState_apply]
  split_ifs with h
  · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (ha _) (normOne_nonneg a))]
  · simp

/-- PREPARE's state is a unit vector. -/
lemma norm_prepState (hm : m ≤ 2 ^ b) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (ha0 : a ≠ 0) :
    ‖prepState b a‖ = 1 := by
  have hN := normOne_pos ha0
  have hx : ∀ x : Qubits b, ‖prepState b a x‖ ^ 2 =
      if h : toNat x < m then a ⟨toNat x, h⟩ / normOne a else 0 := by
    intro x
    rw [prepState_apply]
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (ha _) hN.le)]
    · simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp_rw [hx]
  have h3 := sum_labels hm (fun i => a i / normOne a)
  rw [h3, ← Finset.sum_div, ← normOne_eq_sum ha, div_self hN.ne']

/-! ## The block of `(A† ⊗ I) V (A ⊗ I)` -/

lemma ancIn_append (v : State b) (x : Qubits b) (y y₁ : Qubits s) :
    ancIn s v (Fin.append x y₁) y = if y₁ = y then v x else 0 := by
  rw [ancIn_apply, tensor_append, ket_apply]
  split_ifs <;> simp

lemma star_ite_zero (p : Prop) [Decidable p] (z : ℂ) :
    star (if p then z else 0) = if p then star z else 0 := by
  split_ifs <;> simp

/-- `(⟨v| ⊗ I) M (|v⟩ ⊗ I)` in coordinates. -/
lemma ancIn_conj_apply (v : State b) (M : Op (b + s)) (y y' : Qubits s) :
    ((ancIn s v)ᴴ * M * ancIn s v) y y' =
      ∑ x : Qubits b, ∑ x' : Qubits b, star (v x) * M (Fin.append x y) (Fin.append x' y') * v x' := by
  rw [mul_apply, sum_append]
  simp only [ancIn_append, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_apply, conjTranspose_apply, sum_append, ancIn_append, star_ite_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `(⟨0| ⊗ I)(A† ⊗ I) V (A ⊗ I)(|0⟩ ⊗ I) = (⟨G| ⊗ I) V (|G⟩ ⊗ I)` for `|G⟩ = A|0⟩`. -/
lemma block_lcuOp (A : Op b) (V : Op (b + s)) :
    block (lcuOp A V) = (ancIn s (act A (ket 0)))ᴴ * V * ancIn s (act A (ket 0)) := by
  rw [lcuOp, embed_conjTranspose, standardForm_eq_block]

/-- **LC16 Eq. (10), AGGW17 Lemma 38**: the block of `(A† ⊗ I) V (A ⊗ I)` is `L/‖a‖₁`. -/
theorem block_lcuOp_select (hm : m ≤ 2 ^ b) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    (U : Fin m → Op s) {A : Op b} (hA : act A (ket 0) = prepState b a) :
    block (lcuOp A (select b U)) = ((normOne a : ℂ))⁻¹ • lcu a U := by
  rw [block_lcuOp, hA]
  ext y y'
  rw [ancIn_conj_apply]
  have h1 : ∀ x : Qubits b, ∑ x' : Qubits b, star (prepState b a x) *
      select b U (Fin.append x y) (Fin.append x' y') * prepState b a x' =
        (if h : toNat x < m then ((a ⟨toNat x, h⟩ / normOne a : ℝ) : ℂ) else 0) *
          selOp U x y y' := by
    intro x
    rw [← star_prepState_mul_self ha, Finset.sum_eq_single x]
    · rw [select_apply, ite_eq_left rfl]
      ring
    · intro x' _ hx'
      rw [select_apply, ite_eq_right (Ne.symm hx'), mul_zero, zero_mul]
    · simp
  have h2 : ∀ x : Qubits b,
      (if h : toNat x < m then ((a ⟨toNat x, h⟩ / normOne a : ℝ) : ℂ) else 0) * selOp U x y y' =
        if h : toNat x < m then ((a ⟨toNat x, h⟩ / normOne a : ℝ) : ℂ) * U ⟨toNat x, h⟩ y y'
        else 0 := by
    intro x
    unfold selOp
    split_ifs <;> simp
  simp_rw [h1, h2]
  have h3 := sum_labels hm (fun i => ((a i / normOne a : ℝ) : ℂ) * U i y y')
  rw [h3, Matrix.smul_apply, lcu, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Postselecting the index register on `|0⟩`: `(|0⟩⟨0| ⊗ I) M |0⟩|ψ⟩ = |0⟩ ⊗ (block M)|ψ⟩`. -/
lemma measProj_act_tensor_zero (M : Op (b + s)) (ψ : State s) :
    measProj (Fin.castAddEmb s) (0 : Qubits b) (act M (tensor (ket 0) ψ)) =
      tensor (ket 0) (act (block M) ψ) := by
  refine state_ext_append fun x y => ?_
  rw [measProj_apply, tensor_append, ket_apply]
  have hw : Fin.append x y ∘ Fin.castAddEmb s = x := funext fun i => Fin.append_left x y i
  rw [hw]
  split_ifs with hx
  · subst hx
    rw [one_mul, act_apply, act_apply, sum_append, Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun y' _ => ?_
      rw [tensor_append, ket_apply, ite_eq_left rfl, one_mul, block_apply]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y' _ => ?_
      rw [tensor_append, ket_apply, ite_eq_right hx', zero_mul, mul_zero]
    · simp
  · rw [zero_mul]

/-! ## Unitaries -/

lemma norm_act_of_mem {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (φ : State n) :
    ‖act U φ‖ = ‖φ‖ := by
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  have h : ⟪act U φ, act U φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_act]
    change ⟪φ, (act Uᴴ * act U) φ⟫_ℂ = _
    rw [← act_mul, hUU, act_one]
    rfl
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

lemma lcuOp_mem_unitaryGroup {A : Op b} {V : Op (b + s)} (hA : A ∈ unitaryGroup (Qubits b) ℂ)
    (hV : V ∈ unitaryGroup (Qubits (b + s)) ℂ) :
    lcuOp A V ∈ unitaryGroup (Qubits (b + s)) ℂ := by
  have hAh : Aᴴ ∈ unitaryGroup (Qubits b) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hA
  exact mul_mem (mul_mem (embed_mem_unitaryGroup _ hAh) hV) (embed_mem_unitaryGroup _ hA)

/-! ## The claims -/

/-- **LC16 Lemma 5 with Eq. (10); AGGW17 Lemma 38; the block `lcuexact`.** -/
theorem lcuLemma : LCULemma := by
  intro m b s a U A hm ha ha0 hU hAu hA
  have hN := normOne_pos ha0
  have hN' : ((normOne a : ℂ)) ≠ 0 := by exact_mod_cast hN.ne'
  have hid := block_lcuOp_select hm ha U hA
  have hunit := lcuOp_mem_unitaryGroup hAu (select_mem_unitaryGroup (b := b) hU)
  have hproj : ∀ ψ : State s, measProj (Fin.castAddEmb s) (0 : Qubits b)
      (act (lcuOp A (select b U)) (tensor (ket 0) ψ)) =
        tensor (ket 0) (act (((normOne a : ℂ))⁻¹ • lcu a U) ψ) := fun ψ => by
    rw [measProj_act_tensor_zero, hid]
  refine ⟨hid, fun ψ => ?_, ?_, ?_, fun ψ hψ => ?_⟩
  · refine ⟨act (lcuOp A (select b U)) (tensor (ket 0) ψ) -
      tensor (ket 0) (act (((normOne a : ℂ))⁻¹ • lcu a U) ψ), by abel, ?_⟩
    rw [map_sub, hproj, measProj_tensor_ket, ite_eq_left rfl, sub_self]
  · rw [isStandardForm_iff]
    refine ⟨hAu, select_mem_unitaryGroup hU, ?_⟩
    rw [← embed_conjTranspose, ← lcuOp]
    refine ⟨hunit, one_pos, le_rfl, ?_⟩
    rw [hid, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  · refine ⟨hunit, hN, le_rfl, ?_⟩
    rw [hid, smul_smul, mul_inv_cancel₀ hN', one_smul, sub_self, norm_zero]
  · have hact : act (((normOne a : ℂ))⁻¹ • lcu a U) ψ =
        ((normOne a : ℂ))⁻¹ • act (lcu a U) ψ := by
      rw [act_smul, _root_.smul_apply]
    have hnorm : ‖act (((normOne a : ℂ))⁻¹ • lcu a U) ψ‖ = ‖act (lcu a U) ψ‖ / normOne a := by
      rw [hact, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le]
      ring
    refine ⟨?_, ?_, fun _ => ?_⟩
    · rw [norm_act_of_mem hunit, norm_tensor, norm_ket, hψ, one_mul]
    · rw [prob, hproj, norm_tensor, norm_ket, one_mul, hnorm, div_pow]
    · rw [post, hproj, norm_tensor, norm_ket, one_mul, hnorm, ← tensor_smul_right, hact,
        smul_smul]
      congr 2
      by_cases h0 : ‖act (lcu a U) ψ‖ = 0
      · rw [h0]
        simp
      · push_cast
        field_simp

/-- **The block `lcuexact`**: `⌈log₂ m⌉ = Nat.clog 2 m` index qubits hold the `m` labels. -/
theorem logAncilla : LogAncilla := by
  intro m s a U A ha ha0 hU hAu hA
  exact (lcuLemma m (Nat.clog 2 m) s a U A (Nat.le_pow_clog (by norm_num) m) ha ha0 hU hAu
    hA).2.2.2.1

end

end QCertBench.LCUEXACT
