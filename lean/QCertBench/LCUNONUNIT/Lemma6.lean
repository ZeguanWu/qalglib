import QCertBench.LCUNONUNIT.Statement
import QCertBench.LCUEXACT.Main
import QCertBench.AA.Main

/-!
# LCUNONUNIT: CKS Lemma 6, Lemma 7's Eqs. (8)–(10), and the flag law

* `measProj_lcuOp`: the index-zero part of `W|0^m⟩|ψ⟩` is `|0^m⟩ ⊗ α⁻¹Mψ`. `W` acts on `|0^m⟩|ψ⟩` through
  `V|0^m⟩ = prepState m α`, which has no amplitude on the unused labels, so any `U` acting as SELECT there gives the
  same vector as item `LCUEXACT`'s `select` (`act_lcuOp_tensor_zero`); then item `LCUEXACT`'s `block_lcuOp_select`
  (AGGW17 Lemma 38, LC16 Eq. (10)), which uses only `V|0⟩ = prepState`, and `measProj_act_tensor_zero`.
* `lemma6_proof`: Eq. (4). `eq10_proof`: Eqs. (8)–(10), through the flag wires as the index wires followed by the
  ancilla wires (`measProj_flag`). `flagLaw_proof`: item `CIRCUIT`'s register measurement.
-/

namespace QCertBench.LCUNONUNIT

open QCertBench.CIRCUIT QCertBench.LCUEXACT Matrix

noncomputable section

variable {K m t s : ℕ}

/-! ## SELECT on the used labels -/

/-- **SELECT acts as `∑_i |i⟩⟨i| ⊗ U_i` on the used labels.** -/
theorem select_isSelectOn (Us : Fin K → Op s) : IsSelectOn (select m Us) Us := by
  intro x h φ
  refine state_ext_append fun x' y => ?_
  rw [act_apply, sum_append, tensor_append, ket_apply]
  have hs : ∀ x'' : Qubits m, ∑ y' : Qubits s,
      select m Us (Fin.append x' y) (Fin.append x'' y') * tensor (ket x) φ (Fin.append x'' y') =
        if x'' = x then (if x' = x then ∑ y', Us ⟨toNat x, h⟩ y y' * φ y' else 0) else 0 := by
    intro x''
    by_cases hx'' : x'' = x
    · subst hx''
      rw [ite_eq_left rfl]
      by_cases hx' : x' = x''
      · subst hx'
        rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [select_apply, ite_eq_left rfl, tensor_append, ket_apply, ite_eq_left rfl, one_mul,
          selOp, dite_eq_left_of_eq_true (eq_true h)]
      · rw [ite_eq_right hx']
        refine Finset.sum_eq_zero fun y' _ => ?_
        rw [select_apply, ite_eq_right hx', zero_mul]
    · rw [ite_eq_right hx'']
      refine Finset.sum_eq_zero fun y' _ => ?_
      rw [tensor_append, ket_apply, ite_eq_right hx'', zero_mul, mul_zero]
  simp_rw [hs]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
  by_cases hx' : x' = x
  · rw [ite_eq_left hx', ite_eq_left hx', one_mul, act_apply]
  · rw [ite_eq_right hx', ite_eq_right hx', zero_mul]

/-- Two operators acting as SELECT on the used labels have the same columns there. -/
lemma col_eq {Us : Fin K → Op s} {U U' : Op (m + s)} (hU : IsSelectOn U Us)
    (hU' : IsSelectOn U' Us) {x : Qubits m} (hx : toNat x < K) (y : Qubits s)
    (z : Qubits (m + s)) : U z (Fin.append x y) = U' z (Fin.append x y) := by
  have h1 := congrArg (fun v : State (m + s) => v z) (hU x hx (ket y))
  have h2 := congrArg (fun v : State (m + s) => v z) (hU' x hx (ket y))
  simp only [tensor_ket, act_ket] at h1 h2
  exact h1.trans h2.symm

/-- On `prepState m α ⊗ φ`, two operators acting as SELECT on the used labels agree. -/
lemma act_tensor_prep {Us : Fin K → Op s} {U U' : Op (m + s)} (hU : IsSelectOn U Us)
    (hU' : IsSelectOn U' Us) (α : Fin K → ℝ) (φ : State s) :
    act U (tensor (prepState m α) φ) = act U' (tensor (prepState m α) φ) := by
  ext z
  rw [act_apply, act_apply, sum_append, sum_append]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [tensor_append, prepState_apply]
  split_ifs with h
  · rw [col_eq hU hU' h]
  · simp

/-- `V` on the index wires: `(V ⊗ I)(u ⊗ ψ) = Vu ⊗ ψ`. -/
lemma act_embed_castAdd_tensor (V : Op m) (u : State m) (ψ : State s) :
    act (embed (Fin.castAddEmb s) V) (tensor u ψ) = tensor (act V u) ψ := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

/-- `W|0^m⟩|ψ⟩` only sees `U` on the used labels. -/
lemma act_lcuOp_tensor_zero {Us : Fin K → Op s} {α : Fin K → ℝ} {V : Op m} {U U' : Op (m + s)}
    (hU : IsSelectOn U Us) (hU' : IsSelectOn U' Us) (hV : act V (ket 0) = prepState m α)
    (ψ : State s) :
    act (lcuOp V U) (tensor (ket 0) ψ) = act (lcuOp V U') (tensor (ket 0) ψ) := by
  rw [lcuOp, lcuOp, AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply,
    act_embed_castAdd_tensor, hV, act_tensor_prep hU hU']

/-- **The index-zero part of `W|0^m⟩|ψ⟩`** is `|0^m⟩ ⊗ α⁻¹Mψ` (item `LCUEXACT`'s
`block_lcuOp_select`). -/
theorem measProj_lcuOp {Us : Fin K → Op s} {α : Fin K → ℝ} {V : Op m} {U : Op (m + s)}
    (hK : K ≤ 2 ^ m) (hα : ∀ i, 0 < α i) (hV : act V (ket 0) = prepState m α)
    (hU : IsSelectOn U Us) (ψ : State s) :
    measProj (Fin.castAddEmb s) (0 : Qubits m) (act (lcuOp V U) (tensor (ket 0) ψ)) =
      tensor (ket 0) (((normOne α : ℂ))⁻¹ • act (lcu α Us) ψ) := by
  rw [act_lcuOp_tensor_zero hU (select_isSelectOn Us) hV, measProj_act_tensor_zero,
    block_lcuOp_select hK (fun i => (hα i).le) Us hV, act_smul, _root_.smul_apply]

/-- **CKS Lemma 6.** -/
theorem lemma6_proof : Lemma6 := by
  intro K m s α Us V U hK hα _ hV hU ψ
  refine ⟨act (lcuOp V U) (tensor (ket 0) ψ) -
    tensor (ket 0) (((normOne α : ℂ))⁻¹ • act (lcu α Us) ψ), by abel, ?_⟩
  rw [map_sub, measProj_lcuOp hK hα hV hU, measProj_tensor_ket, ite_eq_left rfl, sub_self]

/-! ## The flag wires -/

/-- The ancilla wires: wires `m, …, m + t − 1`. -/
def ancWires (m t s : ℕ) : Fin t ↪ Fin (m + (t + s)) :=
  (Fin.castAddEmb s).trans (Fin.natAddEmb m)

lemma flagWires_castAdd (i : Fin m) :
    flagWires m t s (Fin.castAdd t i) = idxWires m t s i :=
  Fin.ext rfl

lemma flagWires_natAdd (k : Fin t) :
    flagWires m t s (Fin.natAdd m k) = ancWires m t s k :=
  Fin.ext rfl

lemma comp_flagWires_eq_zero {x : Qubits (m + (t + s))} :
    x ∘ flagWires m t s = 0 ↔ x ∘ idxWires m t s = 0 ∧ x ∘ ancWires m t s = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun k => ?_⟩
    · have := congrFun h (Fin.castAdd t i)
      simpa only [Function.comp_apply, Pi.zero_apply, flagWires_castAdd] using this
    · have := congrFun h (Fin.natAdd m k)
      simpa only [Function.comp_apply, Pi.zero_apply, flagWires_natAdd] using this
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · have := congrFun h1 j
      simpa only [Function.comp_apply, Pi.zero_apply, flagWires_castAdd] using this
    · have := congrFun h2 k
      simpa only [Function.comp_apply, Pi.zero_apply, flagWires_natAdd] using this

/-- Measuring the flag wires is measuring the index wires, then the ancilla wires. -/
lemma measProj_flag (v : State (m + (t + s))) :
    measProj (flagWires m t s) (0 : Qubits (m + t)) v =
      measProj (ancWires m t s) 0 (measProj (idxWires m t s) 0 v) := by
  ext x
  rw [measProj_apply, measProj_apply, measProj_apply]
  by_cases h : x ∘ flagWires m t s = 0
  · rw [ite_eq_left h, ite_eq_left (comp_flagWires_eq_zero.1 h).2,
      ite_eq_left (comp_flagWires_eq_zero.1 h).1]
  · rw [ite_eq_right h]
    by_cases h2 : x ∘ ancWires m t s = 0
    · rw [ite_eq_left h2, ite_eq_right fun h1 => h (comp_flagWires_eq_zero.2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h2]

/-- Measuring the ancilla wires of `u ⊗ w`. -/
lemma measProj_anc_tensor (u : State m) (w : State (t + s)) :
    measProj (ancWires m t s) (0 : Qubits t) (tensor u w) =
      tensor u (measProj (Fin.castAddEmb s) 0 w) := by
  refine state_ext_append fun x y => ?_
  rw [measProj_apply, tensor_append, tensor_append, measProj_apply]
  have hw : Fin.append x y ∘ ancWires m t s = y ∘ Fin.castAddEmb s :=
    funext fun k => Fin.append_right x y _
  rw [hw]
  split_ifs <;> simp

/-- `|0^{m+t}⟩ ⊗ x` is unchanged by the flag measurement with outcome `0`. -/
lemma measProj_flag_target (x : State s) :
    measProj (flagWires m t s) (0 : Qubits (m + t)) (tensor (ket 0) (tensor (ket 0) x)) =
      tensor (ket (0 : Qubits m)) (tensor (ket (0 : Qubits t)) x) := by
  rw [measProj_flag, idxWires, measProj_tensor_ket, ite_eq_left rfl, measProj_anc_tensor,
    measProj_tensor_ket, ite_eq_left rfl]

lemma tensor_sum_right {ι : Type*} (S : Finset ι) (u : State m) (f : ι → State s) :
    tensor u (∑ i ∈ S, f i) = ∑ i ∈ S, tensor u (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext z
    simp [tensor_apply]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext z
    simp [tensor_apply, mul_add]

/-- **CKS Eqs. (8)–(10)**: the flag-zero part of `W|0^{m+t}⟩|φ⟩` is `|0^{m+t}⟩ ⊗ α⁻¹Mφ`. -/
theorem measProj_flag_lcuOp {α : Fin K → ℝ} {T : Fin K → Op s} {Us : Fin K → Op (t + s)}
    {V : Op m} {U : Op (m + (t + s))} (hK : K ≤ 2 ^ m) (hα : ∀ i, 0 < α i)
    (hB : ∀ i, IsBlockOf (Us i) (T i)) (hV : act V (ket 0) = prepState m α)
    (hU : IsSelectOn U Us) (φ : State s) :
    measProj (flagWires m t s) (0 : Qubits (m + t))
        (act (lcuOp V U) (tensor (ket 0) (tensor (ket 0) φ))) =
      tensor (ket 0) (tensor (ket 0) (((normOne α : ℂ))⁻¹ • act (lcu α T) φ)) := by
  rw [measProj_flag, idxWires, measProj_lcuOp hK hα hV hU, measProj_anc_tensor]
  congr 1
  have hblk : ∀ i, measProj (Fin.castAddEmb s) (0 : Qubits t) (act (Us i) (tensor (ket 0) φ)) =
      tensor (ket 0) (act (T i) φ) := by
    intro i
    obtain ⟨Φ, hΦ, hΦ0⟩ := hB i φ
    rw [hΦ, map_add, hΦ0, add_zero, measProj_tensor_ket, ite_eq_left rfl]
  simp only [lcu, act_sum, act_smul, map_smul, FunLike.coe_sum, Finset.sum_apply,
    _root_.smul_apply, map_sum, hblk]
  rw [tensor_smul_right, tensor_sum_right]
  simp only [tensor_smul_right]

/-- **CKS Lemma 7, Eqs. (8)–(10).** -/
theorem eq10_proof : Eq10 := by
  intro K m t s α T Us V U hK hα _ hB hV hU φ
  refine ⟨act (lcuOp V U) (tensor (ket 0) (tensor (ket 0) φ)) -
    tensor (ket 0) (tensor (ket 0) (((normOne α : ℂ))⁻¹ • act (lcu α T) φ)), by abel, ?_⟩
  rw [map_sub, measProj_flag_lcuOp hK hα hB hV hU, measProj_flag_target, sub_self]

/-- **The flag law**: item `CIRCUIT`'s register measurement, on the flag wires and on all wires. -/
theorem flagLaw_proof : FlagLaw := by
  intro m t s φ f
  rw [(register_measurement _ _ _).2 φ f]
  exact Finset.sum_congr rfl fun z _ => (AA.prob_measProj_refl φ z).symm

end

end QCertBench.LCUNONUNIT
