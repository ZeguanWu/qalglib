import QCertBench.CLUSTERGATES.Statement
import QCertBench.GADGETTHM.Main
import QCertBench.GRAPHBASIS.Main
import QCertBench.PAULI.Main

/-!
# CLUSTERGATES: correlations of measured graph states

The tools that RBB03 §II G uses for every gadget, on any graph:

* **Pauli strings on the vertices** multiply label by label (`vPauli_mul`, item PAULI's table).
* **Products of stabilizers** `K_{a_1} ⋯ K_{a_k}` (`stabLabel`, `stabPhase`) fix the graph state up to the
  power of `i` the products collect (`stab_graphState`): "the operators `K^{(a)}` may … be multiplied with
  each other" (RBB03 p. 16).
* **The correlation after the measurements** (`corr_eigen`): if a Pauli string `O` off the measured
  qubits, times a product of stabilizers, is a product of measured observables, then `O` has an
  eigenvalue on the measured state, the product of the outcomes' signs ("the correlation `K` is
  inherited to the resultant state", p. 16).
* **Every outcome occurs** (`measProj_graphState_ne_zero`): if for each measured qubit a stabilizer
  anticommutes with its measured Pauli and commutes with the other measured Paulis, then
  `P^{(T)}_{s}|G⟩ ≠ 0` for every `s` (issue MBU-1, a step the source omits).
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.GADGETTHM

noncomputable section

/-! ## Small helpers -/

lemma ite_of_pos {α : Type*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by
  simp [h]

lemma ite_of_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  simp [h]

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma vact_smul_apply (c : ℂ) (U : VOp V) (v : VState V) : vact (c • U) v = c • vact U v := by
  rw [vact_smul]
  rfl

lemma vact_sum_apply {ι : Type*} (s : Finset ι) (f : ι → VOp V) (v : VState V) :
    vact (∑ i ∈ s, f i) v = ∑ i ∈ s, vact (f i) v := by
  rw [vact_sum]
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

/-! ## Pauli strings on the vertices -/

/-- **The product of two vertex Pauli strings**: `W_s W_t = i^{Σ_a k_a} W_{s ⊕ t}`. -/
lemma vPauli_mul (s t : V → Fin 4) :
    vPauli s * vPauli t =
      (Complex.I ^ (∑ a, (pauliPhase (s a) (t a) : ℕ))) • vPauli fun a => pauliXor (s a) (t a) := by
  rw [vPauli, vPauli, siteProd_mul]
  simp only [pauliMat_mul]
  rw [siteProd_smul_factor, Finset.prod_pow_eq_pow_sum]
  rfl

lemma vPauli_zero : vPauli (fun _ : V => (0 : Fin 4)) = 1 := by
  rw [vPauli]
  simp only [pauliMat_zero]
  exact siteProd_one

/-- A one-site Pauli matrix as a vertex Pauli string. -/
lemma onSite_pauliMat (a : V) (p : Fin 4) :
    onSite a (pauliMat p) = vPauli fun b => if b = a then p else 0 := by
  rw [onSite_eq_siteProd, vPauli]
  refine siteProd_congr fun b => ?_
  by_cases h : b = a
  · subst h
    simp
  · simp [h, pauliMat_zero]

/-- The extension of a label on `Fin k` along an embedding (`0` off its image). -/
def extendLabel {k : ℕ} (w : Fin k ↪ V) (t : Fin k → Fin 4) (a : V) : Fin 4 :=
  ∑ i, if w i = a then t i else 0

omit [Fintype V] in
lemma extendLabel_apply {k : ℕ} (w : Fin k ↪ V) (t : Fin k → Fin 4) (i : Fin k) :
    extendLabel w t (w i) = t i := by
  rw [extendLabel, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [w.injective.ne hj]
  · simp

omit [Fintype V] in
lemma extendLabel_of_not {k : ℕ} (w : Fin k ↪ V) (t : Fin k → Fin 4) {a : V}
    (h : ∀ i, w i ≠ a) : extendLabel w t a = 0 := by
  simp [extendLabel, h]

/-- **A Pauli string placed on vertices** is a vertex Pauli string. -/
lemma place_vPauli {k : ℕ} (w : Fin k ↪ V) (t : Fin k → Fin 4) :
    place w (vPauli t) = vPauli (extendLabel w t) := by
  ext x y
  rw [place, Matrix.of_apply]
  simp only [vPauli, siteProd_apply, Function.comp_apply]
  have hsplit : ∏ a, pauliMat (extendLabel w t a) (x a) (y a) =
      (∏ i, pauliMat (t i) (x (w i)) (y (w i))) *
        ∏ a ∈ Finset.univ.filter (fun a => ∀ i, w i ≠ a), (if x a = y a then 1 else 0) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => ∃ i, w i = a)]
    congr 1
    · have hset : (Finset.univ.filter fun a => ∃ i, w i = a) = Finset.univ.map w := by
        ext a
        simp
      rw [hset, Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ => by rw [extendLabel_apply]
    · refine Finset.prod_congr (by ext a; simp) fun a ha => ?_
      rw [extendLabel_of_not w t (Finset.mem_filter.1 ha).2, pauliMat_zero, Matrix.one_apply]
  rw [hsplit]
  by_cases hag : ∀ b, (∀ i, w i ≠ b) → x b = y b
  · rw [ite_of_pos hag, Finset.prod_eq_one fun a ha => ite_of_pos (hag a (Finset.mem_filter.1 ha).2),
      mul_one]
  · rw [ite_of_neg hag]
    push Not at hag
    obtain ⟨b, hb, hxy⟩ := hag
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) (ite_of_neg hxy), mul_zero]

/-! ## Products of stabilizers (RBB03 p. 16) -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The label of the product `K_{a_1} ⋯ K_{a_k}` of the stabilizers of the list (up to a power of `i`). -/
def stabLabel : List V → V → Fin 4
  | [] => fun _ => 0
  | a :: L => fun b => pauliXor (corrLabel G a b) (stabLabel L b)

/-- The power of `i` collected by the product `K_{a_1} ⋯ K_{a_k}`. -/
def stabPhase : List V → ℕ
  | [] => 0
  | a :: L => (∑ b, (pauliPhase (corrLabel G a b) (stabLabel G L b) : ℕ)) + stabPhase L

/-- **A product of stabilizers fixes the graph state**: `i^k W |G⟩ = |G⟩` for the label `W` and the
power `k` of the product. -/
lemma stab_graphState (L : List V) :
    Complex.I ^ stabPhase G L • vact (vPauli (stabLabel G L)) (graphState G) = graphState G := by
  induction L with
  | nil =>
    simp only [stabPhase, pow_zero, one_smul]
    show vact (vPauli fun _ => (0 : Fin 4)) (graphState G) = graphState G
    rw [vPauli_zero, vact_one]
    rfl
  | cons a L ih =>
    have hK := vPauli_mul (corrLabel G a) (stabLabel G L)
    have h1 : vact (corrOp G a) (vact (vPauli (stabLabel G L)) (graphState G)) =
        Complex.I ^ (∑ b, (pauliPhase (corrLabel G a b) (stabLabel G L b) : ℕ)) •
          vact (vPauli (stabLabel G (a :: L))) (graphState G) := by
      rw [← vact_mul_apply, corrOp, hK, vact_smul_apply]
      rfl
    calc Complex.I ^ stabPhase G (a :: L) • vact (vPauli (stabLabel G (a :: L))) (graphState G)
        = Complex.I ^ stabPhase G L • (Complex.I ^
            (∑ b, (pauliPhase (corrLabel G a b) (stabLabel G L b) : ℕ)) •
              vact (vPauli (stabLabel G (a :: L))) (graphState G)) := by
          rw [smul_smul, ← pow_add, stabPhase, add_comm]
      _ = Complex.I ^ stabPhase G L • vact (corrOp G a)
            (vact (vPauli (stabLabel G L)) (graphState G)) := by rw [h1]
      _ = vact (corrOp G a) (Complex.I ^ stabPhase G L • vact (vPauli (stabLabel G L))
            (graphState G)) := by rw [map_smul]
      _ = graphState G := by rw [ih, corrOp_graphState]

/-! ## Measured observables -/

omit [Fintype V] [DecidableEq V] in
lemma blochProj_mul_blochOp (r : EuclideanSpace ℝ (Fin 3)) (s : Fin 2)
    (h : blochOp r * blochOp r = 1) :
    blochProj r s * blochOp r = (-1 : ℂ) ^ (s : ℕ) • blochProj r s := by
  have hs : ((-1 : ℂ) ^ (s : ℕ)) * (-1 : ℂ) ^ (s : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hd : blochProj r s * blochOp r - (-1 : ℂ) ^ (s : ℕ) • blochProj r s = 0 := by
    rw [blochProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.zero_apply]
    linear_combination (-(1 / 2 : ℂ) * blochOp r i j) * hs
  exact sub_eq_zero.1 hd

/-- **The measured projector absorbs its observables**: `P_s ∏_{a} O_a^{m_a} = (∏ (−1)^{s_a}) P_s` for
the Pauli labels `m` of the measured observables. -/
lemma measProj_mul_vPauli (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    (m : V → Fin 4) (hT : ∀ a, m a ≠ 0 → a ∈ T)
    (hr : ∀ a ∈ T, m a ≠ 0 → blochOp (r a) = pauliMat (m a)) :
    measProj T r s * vPauli m =
      (∏ a, if m a = 0 then (1 : ℂ) else (-1 : ℂ) ^ (s a : ℕ)) • measProj T r s := by
  rw [GADGETTHM.measProj, vPauli, siteProd_mul, ← siteProd_smul_factor]
  refine siteProd_congr fun a => ?_
  by_cases hm : m a = 0
  · rw [hm, pauliMat_zero, Matrix.mul_one, ite_of_pos rfl, one_smul]
  · rw [ite_of_neg hm, ite_of_pos (hT a hm), ← hr a (hT a hm) hm]
    exact blochProj_mul_blochOp _ _ (by rw [hr a (hT a hm) hm, pauliMat_mul_self])

/-- A vertex Pauli string that is the identity on the measured qubits commutes with the projector. -/
lemma commute_vPauli_measProj (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    (o : V → Fin 4) (ho : ∀ a ∈ T, o a = 0) :
    vPauli o * measProj T r s = measProj T r s * vPauli o := by
  rw [GADGETTHM.measProj, vPauli, siteProd_mul, siteProd_mul]
  refine siteProd_congr fun a => ?_
  by_cases h : a ∈ T
  · rw [ho a h, pauliMat_zero, Matrix.one_mul, Matrix.mul_one]
  · rw [ite_of_neg h, Matrix.one_mul, Matrix.mul_one]

/-- **The correlation after the measurements** (RBB03 p. 16 and §II G): if `O = W_o` is the identity
on the measured qubits `T`, and `O` times the stabilizer product of `L` is the product `W_m` of
measured observables, then `O P_s |G⟩ = c P_s |G⟩` with `c` the collected power of `i` times the
signs of the outcomes of the observables in `m`. -/
lemma corr_eigen (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    (o m : V → Fin 4) (L : List V) (ho : ∀ a ∈ T, o a = 0)
    (hm : ∀ a, pauliXor (o a) (stabLabel G L a) = m a) (hT : ∀ a, m a ≠ 0 → a ∈ T)
    (hr : ∀ a ∈ T, m a ≠ 0 → blochOp (r a) = pauliMat (m a)) :
    vact (vPauli o) (vact (measProj T r s) (graphState G)) =
      (Complex.I ^ (stabPhase G L + ∑ a, (pauliPhase (o a) (stabLabel G L a) : ℕ)) *
        ∏ a, if m a = 0 then (1 : ℂ) else (-1 : ℂ) ^ (s a : ℕ)) •
        vact (measProj T r s) (graphState G) := by
  have hstab := stab_graphState G L
  have hOW : vPauli o * vPauli (stabLabel G L) =
      Complex.I ^ (∑ a, (pauliPhase (o a) (stabLabel G L a) : ℕ)) • vPauli m := by
    rw [vPauli_mul]
    congr 2
    exact funext hm
  have hOG : vact (vPauli o) (graphState G) =
      Complex.I ^ (stabPhase G L + ∑ a, (pauliPhase (o a) (stabLabel G L a) : ℕ)) •
        vact (vPauli m) (graphState G) := by
    calc vact (vPauli o) (graphState G)
        = vact (vPauli o) (Complex.I ^ stabPhase G L •
            vact (vPauli (stabLabel G L)) (graphState G)) := by rw [hstab]
      _ = Complex.I ^ stabPhase G L • vact (vPauli o * vPauli (stabLabel G L)) (graphState G) := by
          rw [map_smul, vact_mul_apply]
      _ = _ := by rw [hOW, vact_smul_apply, smul_smul, pow_add]
  calc vact (vPauli o) (vact (measProj T r s) (graphState G))
      = vact (measProj T r s) (vact (vPauli o) (graphState G)) := by
        rw [← vact_mul_apply, commute_vPauli_measProj T r s o ho, vact_mul_apply]
    _ = Complex.I ^ (stabPhase G L + ∑ a, (pauliPhase (o a) (stabLabel G L a) : ℕ)) •
          vact (measProj T r s * vPauli m) (graphState G) := by
        rw [hOG, map_smul, vact_mul_apply]
    _ = _ := by rw [measProj_mul_vPauli T r s m hT hr, vact_smul_apply, smul_smul]

/-! ## Every outcome occurs (issue MBU-1) -/

omit [Fintype V] [DecidableEq V] in
lemma blochProj_add (r : EuclideanSpace ℝ (Fin 3)) : blochProj r 0 + blochProj r 1 = 1 := by
  rw [blochProj, blochProj, ← smul_add]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ),
    smul_smul]
  norm_num

/-- **The projectors of all outcomes sum to a multiple of the identity.** -/
lemma sum_measProj (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) :
    ∑ s : V → Fin 2, measProj T r s = (∏ a : V, if a ∈ T then (1 : ℂ) else 2) • 1 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [GADGETTHM.measProj_apply]
  rw [← Fintype.prod_sum (fun a b => if a ∈ T then blochProj (r a) b (x a) (y a)
    else if x a = y a then (1 : ℂ) else 0)]
  have hδ : (∏ a : V, if x a = y a then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [ite_of_neg hxy]
      obtain ⟨a, ha⟩ : ∃ a, x a ≠ y a := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_of_neg ha)
  rw [← hδ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_two]
  by_cases h : a ∈ T
  · rw [ite_of_pos h, ite_of_pos h, ite_of_pos h, one_mul, ← Matrix.add_apply, blochProj_add,
      Matrix.one_apply]
  · rw [ite_of_neg h, ite_of_neg h, ite_of_neg h]
    ring

omit [Fintype V] [DecidableEq V] in
/-- Conjugating the projector of one qubit by a Pauli matrix: unchanged if they commute, the other
outcome if they anticommute. -/
lemma pauliMat_blochProj_conj (p q : Fin 4) (r : EuclideanSpace ℝ (Fin 3)) (b : Fin 2)
    (hr : blochOp r = pauliMat q) :
    pauliMat p * blochProj r b * pauliMat p =
      blochProj r (if Anticommuting p q then b + 1 else b) := by
  have hc := pauliMat_comm p q
  have hpp := pauliMat_mul_self p
  have key : pauliMat p * pauliMat q * pauliMat p =
      (if Anticommuting p q then (-1 : ℂ) else 1) • pauliMat q := by
    rw [hc, Matrix.smul_mul, Matrix.mul_assoc, hpp, Matrix.mul_one]
  rw [blochProj, blochProj, hr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hpp, Matrix.mul_smul, Matrix.smul_mul, key, smul_smul]
  by_cases h : Anticommuting p q
  · rw [ite_of_pos h, ite_of_pos h]
    congr 2
    fin_cases b <;> simp
  · rw [ite_of_neg h, ite_of_neg h, mul_one]

/-- **Flipping one outcome**: a Pauli string that anticommutes with the measured observable of `k`
and commutes with the other measured observables conjugates `P_s` into `P_{s'}`, `s'` the outcomes
with the bit of `k` flipped. -/
lemma vPauli_measProj_conj (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    (m w : V → Fin 4) (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a)) (k : V) (hk : k ∈ T)
    (hak : Anticommuting (w k) (m k)) (hcom : ∀ j ∈ T, j ≠ k → ¬ Anticommuting (w j) (m j)) :
    vPauli w * measProj T r s * vPauli w = measProj T r (Function.update s k (s k + 1)) := by
  rw [GADGETTHM.measProj, GADGETTHM.measProj, vPauli, siteProd_mul, siteProd_mul]
  refine siteProd_congr fun a => ?_
  by_cases ha : a ∈ T
  · rw [ite_of_pos ha, ite_of_pos ha, pauliMat_blochProj_conj _ _ _ _ (hr a ha)]
    by_cases hak' : a = k
    · subst hak'
      rw [ite_of_pos hak, Function.update_self]
    · rw [ite_of_neg (hcom a ha hak'), Function.update_of_ne hak']
  · rw [ite_of_neg ha, ite_of_neg ha, Matrix.mul_one, pauliMat_mul_self]

/-- **Every outcome occurs** for Pauli measurements, given the flipping stabilizers. -/
lemma measProj_graphState_ne_zero (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (m : V → Fin 4)
    (hr : ∀ a ∈ T, blochOp (r a) = pauliMat (m a))
    (hflip : ∀ k ∈ T, ∃ L : List V, Anticommuting (stabLabel G L k) (m k) ∧
      ∀ j ∈ T, j ≠ k → ¬ Anticommuting (stabLabel G L j) (m j))
    (s : V → Fin 2) : vact (measProj T r s) (graphState G) ≠ 0 := by
  intro h0
  -- flipping one bit keeps the projection zero
  have step : ∀ t : V → Fin 2, vact (measProj T r t) (graphState G) = 0 → ∀ k ∈ T,
      vact (measProj T r (Function.update t k (t k + 1))) (graphState G) = 0 := by
    intro t ht k hk
    obtain ⟨L, hak, hcom⟩ := hflip k hk
    have hW := stab_graphState G L
    have hc : Complex.I ^ stabPhase G L ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hWG : vact (vPauli (stabLabel G L)) (graphState G) =
        (Complex.I ^ stabPhase G L)⁻¹ • graphState G := by
      calc vact (vPauli (stabLabel G L)) (graphState G)
          = (Complex.I ^ stabPhase G L)⁻¹ • (Complex.I ^ stabPhase G L •
              vact (vPauli (stabLabel G L)) (graphState G)) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = _ := by rw [hW]
    rw [← vPauli_measProj_conj T r t m (stabLabel G L) hr k hk hak hcom, vact_mul_apply,
      vact_mul_apply, hWG, map_smul, ht, smul_zero, map_zero]
  -- the projection of every outcome is zero
  have hall : ∀ n : ℕ, ∀ t : V → Fin 2, (T.filter fun a => t a ≠ s a).card = n →
      vact (measProj T r t) (graphState G) = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have heq : measProj T r t = measProj T r s := by
        rw [GADGETTHM.measProj, GADGETTHM.measProj]
        refine siteProd_congr fun a => ?_
        by_cases ha : a ∈ T
        · have hts : t a = s a := by
            by_contra hne
            have hmem : a ∈ T.filter fun a => t a ≠ s a := Finset.mem_filter.2 ⟨ha, hne⟩
            rw [Finset.card_eq_zero.1 ht] at hmem
            exact Finset.notMem_empty a hmem
          rw [ite_of_pos ha, ite_of_pos ha, hts]
        · rw [ite_of_neg ha, ite_of_neg ha]
      rw [heq, h0]
    | succ n ih =>
      intro t ht
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (by rw [ht]; exact Nat.succ_pos n)
      obtain ⟨hkT, hkne⟩ := Finset.mem_filter.1 hk
      set t' := Function.update t k (t k + 1) with ht'
      have hk' : t' k = s k := by
        rw [ht', Function.update_self]
        generalize t k = u at hkne ⊢
        generalize s k = v at hkne ⊢
        revert u v
        decide
      have hfilter : (T.filter fun a => t' a ≠ s a) = (T.filter fun a => t a ≠ s a).erase k := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hak : a = k
        · subst hak
          simp [hk']
        · simp [ht', hak]
      have h' := ih t' (by rw [hfilter, Finset.card_erase_of_mem hk, ht, Nat.add_sub_cancel])
      have h'' := step t' h' k hkT
      have ht'' : Function.update t' k (t' k + 1) = t := by
        funext a
        by_cases hak : a = k
        · subst hak
          rw [Function.update_self, ht', Function.update_self]
          generalize t a = u
          revert u
          decide
        · rw [Function.update_of_ne hak, ht', Function.update_of_ne hak]
      rwa [ht''] at h''
  have hsum : vact (∑ t : V → Fin 2, measProj T r t) (graphState G) = 0 := by
    rw [vact_sum_apply]
    exact Finset.sum_eq_zero fun t _ => hall _ t rfl
  rw [sum_measProj, vact_smul_apply, vact_one] at hsum
  have hc : (∏ a : V, if a ∈ T then (1 : ℂ) else 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => by split_ifs <;> norm_num
  have hG := norm_graphState G
  rcases smul_eq_zero.1 hsum with h | h
  · exact hc h
  · rw [show (1 : VState V →L[ℂ] VState V) (graphState G) = graphState G from rfl] at h
    rw [h, norm_zero] at hG
    exact zero_ne_one hG

end

end QCertBench.CLUSTERGATES
