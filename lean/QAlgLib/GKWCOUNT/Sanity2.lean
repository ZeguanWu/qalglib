import QAlgLib.GKWCOUNT.Statement2
import QAlgLib.CTADAPTIVE.Main

/-!
# GKWCOUNT, part 2: sanity checks (not part of the proof)

The hypotheses of each claim of `Statement2.lean` can hold together, over the source's ranges:
* `factA3_hyps`: on every number `K + 1 ≥ 1` of qubits, `X` and `Z` on the first wire are
  anticommuting Hermitian Paulis. (On `0` qubits no two Pauli operators anticommute.)
* `lemmaA4_hyps`: for every `K` and `r`, with `C_j = I`, `P_j = I` and `|ρ⟩ = |τ⟩ = |0^K⟩`.
* `maps_postZ`: for every `n`, `t`, `a` and every `n`-qubit state `|φ⟩`, the circuit that postselects
  `Z` on each of the `t` magic qubits maps `|φ⟩|T⟩^{⊗t}|0^a⟩` to `|φ⟩|0^{t+a}⟩`. So the hypotheses of
  `TheoremA2` (`theoremA2_hyps`) and of `Lemma48` (`lemma48_hyps`) hold for every `n`, `t`, `a`.
* Definitional checks: `stabFam` of one state is item `PAULI`'s `pauliStabilizer`; `genGroup` with
  no `Q` is `G`, and `genGroup G Q 1` contains `Q_1` (`Q 0`); `mProd 0` is `I`, and
  `mProd 2 P = M_2 M_1` (`P 0` acts first).
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI QAlgLib.CTADAPTIVE

noncomputable section

variable {N : ℕ}

/-! ## Definitional checks -/

/-- Definition A.1 for a set of one state is the stabilizer group of that state. -/
theorem stabFam_single {n : ℕ} (ψ : State n) : stabFam (fun _ : Unit => ψ) = pauliStabilizer ψ := by
  rw [stabFam, pauliStabilizer, iInf_const]

/-- `⟨G⟩` with no `Q` is `G`. -/
theorem genGroup_zero {K r : ℕ} (G : Subgroup (UOp K)) (Q : Fin r → HermPauli K) :
    genGroup G Q 0 = G := by
  have h : {U : UOp K | ∃ l : Fin r, (l : ℕ) < 0 ∧ (U : Op K) = (Q l).op} = ∅ := by
    ext U
    simp
  rw [genGroup, h, Subgroup.closure_empty, sup_bot_eq]

theorem mProd_zero (P : Fin 0 → HermPauli N) : mProd 0 P = 1 := rfl

/-- `⟨Q_1, G⟩` contains `Q_1`, which is `Q 0`. -/
theorem genGroup_one_mem {K r : ℕ} (G : Subgroup (UOp K)) (Q : Fin (r + 1) → HermPauli K) {U : UOp K}
    (hU : (U : Op K) = (Q 0).op) : U ∈ genGroup G Q 1 :=
  Subgroup.mem_sup_right (Subgroup.subset_closure ⟨0, by simp, hU⟩)

/-- The order of the factors: `mProd 2 P = M_2 M_1`, so `P 0` acts first. -/
theorem mProd_two (P : Fin 2 → HermPauli N) : mProd 2 P = (1 + (P 1).op) * (1 + (P 0).op) := by
  have h : mProd 2 P = (1 + (P 1).op) * ((1 + (P 0).op) * 1) := rfl
  rw [h, mul_one]

/-! ## Fact A.3 -/

/-- `X` and `Z` on the first wire anticommute, on every number of qubits from `1` on. -/
theorem factA3_hyps (K : ℕ) : ∃ P Q : HermPauli (K + 1), P.op * Q.op = -(Q.op * P.op) := by
  refine ⟨⟨0, xAt 0⟩, ⟨0, zAt 0⟩, ?_⟩
  have h : anticommCount (xAt (0 : Fin (K + 1))) (zAt 0) = 1 := by
    rw [zAt, anticommCount_single, xAt, Function.update_self]
    decide
  simp only [HermPauli.op, Fin.val_zero, pow_zero, one_smul]
  rw [pauliString_comm, h, pow_one, neg_one_smul]

/-! ## Lemma A.4 -/

/-- The Hermitian Pauli `+I`. -/
def hermOne (N : ℕ) : HermPauli N := ⟨0, fun _ => 0⟩

lemma one_add_hermOne : 1 + (hermOne N).op = (2 : ℂ) • (1 : Op N) := by
  rw [HermPauli.op, hermOne, Fin.val_zero, pow_zero, one_smul, pauliString_zero', two_smul]

lemma altProd_ones : ∀ r : ℕ,
    altProd r (fun _ => (1 : Op N)) (fun _ => 1 + (hermOne N).op) = (2 : ℂ) ^ r • (1 : Op N)
  | 0 => by rw [altProd, pow_zero, one_smul]
  | r + 1 => by
    show (1 : Op N) * (1 + (hermOne N).op) * altProd r (fun _ => 1) (fun _ => 1 + (hermOne N).op) = _
    rw [altProd_ones r, one_add_hermOne, one_mul, smul_mul_smul_comm, mul_one, pow_succ']

/-- The hypotheses of Lemma A.4 hold for every `K` and `r`. -/
theorem lemmaA4_hyps (K r : ℕ) :
    ∃ (ρ τ : Unit → State K) (C : Fin (r + 1) → cliffordGroup K) (P : Fin r → HermPauli K),
      (∀ i, ‖ρ i‖ = 1) ∧ (∀ i, ‖τ i‖ = 1) ∧
      ∀ i, ∃ z : ℂ, τ i = z • act (altProd r (fun j => ((C j : UOp K) : Op K))
        fun j => 1 + (P j).op) (ρ i) := by
  refine ⟨fun _ => ket 0, fun _ => ket 0, fun _ => ⟨1, one_mem _⟩, fun _ => hermOne K,
    fun _ => norm_ket 0, fun _ => norm_ket 0, fun _ => ⟨((2 : ℂ) ^ r)⁻¹, ?_⟩⟩
  change ket 0 = ((2 : ℂ) ^ r)⁻¹ • act (altProd r (fun _ => (1 : Op K))
    (fun _ => 1 + (hermOne K).op)) (ket 0)
  rw [altProd_ones, act_smul_apply, act_one_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero),
    one_smul]

/-! ## Theorem A.2 and Lemma 4.8: postselecting `Z` on the magic qubits -/

/-- The product of postselections of `Z` (with sign `+`) on the wires `L`. -/
lemma act_opOf_postZ (L : List (Fin N)) : ∀ (v : State N) (z : Qubits N),
    act (opOf (L.map fun p => PostStep.post (zPauli p 0))) v z =
      (2 : ℂ) ^ L.length * if ∀ p ∈ L, z p = 0 then v z else 0 := by
  induction L with
  | nil =>
    intro v z
    rw [List.map_nil, opOf, act_one_apply, List.length_nil, pow_zero, one_mul,
      ite_eq_left (by simp)]
  | cons p L ih =>
    intro v z
    rw [List.map_cons, opOf, act_mul_apply, ih]
    change (2 : ℂ) ^ L.length * (if ∀ q ∈ L, z q = 0 then act (1 + (zPauli p 0).op) v z else 0) = _
    rw [one_add_zPauli, act_smul_apply]
    change (2 : ℂ) ^ L.length *
      (if ∀ q ∈ L, z q = 0 then (2 : ℂ) * act (embed (AA.wire p) (proj ![0])) v z else 0) = _
    rw [act_meas, List.length_cons, pow_succ]
    have hc : (∀ q ∈ p :: L, z q = 0) ↔ z p = 0 ∧ ∀ q ∈ L, z q = 0 := List.forall_mem_cons
    by_cases h1 : z p = 0 <;> by_cases h2 : ∀ q ∈ L, z q = 0
    · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left (hc.2 ⟨h1, h2⟩)]
      ring
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hc.1 h).2)]
      ring
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right (fun h => h1 (hc.1 h).1)]
      ring
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hc.1 h).2)]
      ring

/-- The magic wires `n, …, n + t − 1` of `n + t + a` qubits. -/
def magicWire (n t a : ℕ) (j : Fin t) : Fin (n + t + a) :=
  Fin.castAdd a (Fin.natAdd n j)

/-- The circuit that postselects `Z` on each magic qubit. -/
def postZ (n t a : ℕ) : PostCircuit (n + t + a) :=
  (List.finRange t).map fun j => PostStep.post (zPauli (magicWire n t a j) 0)

lemma magic_zero (t : ℕ) : magic t 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ t := by
  change (∏ j : Fin t, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * QAlgLib.CTMODEL.ω ^ ((0 : Qubits t) j : ℕ)) = _
  simp

lemma act_postZ (n t a : ℕ) (φ : State n) :
    act (opOf (postZ n t a)) (tensor (tensor φ (magic t)) (ket 0)) =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ t • tensor (tensor φ (ket (0 : Qubits t))) (ket (0 : Qubits a)) := by
  have hL : postZ n t a = ((List.finRange t).map (magicWire n t a)).map
      fun p => PostStep.post (zPauli p 0) := by
    rw [postZ, List.map_map]
    rfl
  have hs : (2 : ℂ) ^ t * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ t = ((Real.sqrt 2 : ℝ) : ℂ) ^ t := by
    have h2 : (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      positivity
    rw [h2, mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
  have hk : ket (0 : Qubits t) 0 = 1 := by rw [ket_apply, ite_eq_left rfl]
  ext z
  rw [hL, act_opOf_postZ, List.length_map, List.length_finRange, PiLp.smul_apply, smul_eq_mul]
  simp only [tensor_apply]
  have hcond : (∀ p ∈ (List.finRange t).map (magicWire n t a), z p = 0) ↔
      (fun j => z (Fin.castAdd a (Fin.natAdd n j))) = (0 : Qubits t) := by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, magicWire]
    exact ⟨fun h => funext h, fun h j => congrFun h j⟩
  by_cases h : (fun j => z (Fin.castAdd a (Fin.natAdd n j))) = (0 : Qubits t)
  · rw [ite_eq_left (hcond.2 h), h, magic_zero, hk]
    linear_combination (φ (fun i => z (Fin.castAdd a (Fin.castAdd t i))) *
      ket 0 (fun j => z (Fin.natAdd (n + t) j))) * hs
  · have hk0 : ket (0 : Qubits t) (fun j => z (Fin.castAdd a (Fin.natAdd n j))) = 0 := by
      rw [ket_apply, ite_eq_right h]
    rw [ite_eq_right (fun h' => h (hcond.1 h')), hk0]
    ring


/-- **(81) can hold for every `n`, `t`, `a`**: postselecting `Z` on the magic qubits maps
`|φ⟩|T⟩^{⊗t}|0^a⟩` to `|φ⟩|0^{t+a}⟩`. -/
theorem maps_postZ (n t a : ℕ) {φ : State n} (hφ : ‖φ‖ = 1) : (postZ n t a).Maps φ φ := by
  have hw : ‖tensor (tensor φ (ket (0 : Qubits t))) (ket (0 : Qubits a))‖ = 1 := by
    rw [norm_tensor, norm_tensor, hφ, norm_ket, norm_ket, one_mul, one_mul]
  have hv : ‖tensor (tensor φ (magic t)) (ket (0 : Qubits a))‖ = 1 := by
    rw [norm_tensor, norm_tensor, hφ, norm_magic, norm_ket, one_mul, one_mul]
  have hpos : (0 : ℝ) < Real.sqrt 2 ^ t := pow_pos (Real.sqrt_pos.2 (by norm_num)) t
  have hne : act (opOf (postZ n t a)) (tensor (tensor φ (magic t)) (ket 0)) ≠ 0 := by
    rw [act_postZ]
    refine smul_ne_zero (pow_ne_zero _ ?_) (fun h0 => ?_)
    · rw [Complex.ofReal_ne_zero]
      positivity
    · rw [h0, norm_zero] at hw
      exact zero_ne_one hw
  unfold PostCircuit.Maps
  rw [run_eq _ _ hv hne, act_postZ, ← Complex.ofReal_pow, unitOf_smul hpos, unitOf, hw, Complex.ofReal_one, inv_one, one_smul]

/-- The hypotheses of Theorem A.2 hold for every `n`, `t`, `a`, with a non-empty set of states. -/
theorem theoremA2_hyps (n t a : ℕ) :
    ∃ (𝒞 : PostCircuit (n + t + a)) (φ ψ : Unit → State n),
      (∀ i, ‖φ i‖ = 1) ∧ (∀ i, ‖ψ i‖ = 1) ∧ ∀ i, 𝒞.Maps (φ i) (ψ i) :=
  ⟨postZ n t a, fun _ => ket 0, fun _ => ket 0, fun _ => norm_ket 0, fun _ => norm_ket 0,
    fun _ => maps_postZ n t a (norm_ket 0)⟩

/-- The hypotheses of Lemma 4.8 hold for every `n`, `t`, `a`. -/
theorem lemma48_hyps (n t a : ℕ) :
    ∃ (𝒞 : PostCircuit (n + t + a)) (φ : State n), ‖φ‖ = 1 ∧ 𝒞.Maps (ket (0 : Qubits n)) φ :=
  ⟨postZ n t a, ket 0, norm_ket 0, maps_postZ n t a (norm_ket 0)⟩

end

end QAlgLib.GKWCOUNT
