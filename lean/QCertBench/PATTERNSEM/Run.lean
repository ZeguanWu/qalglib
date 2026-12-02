import QCertBench.PATTERNSEM.Steps

/-!
# PATTERNSEM: `Σ_𝐬 ⟨A_𝐬 u, A_𝐬 v⟩ = ⟨u, v⟩` along a run

Proof module. The route of `Channel` (`ITEM.md`, R15; issue MC-2): along a command list in which
every command fits the live set (`FitsAll`), every qubit is measured at most once and no command
depends on an outcome measured at its position or later (`Causal`), the sum over the outcomes of
the measured qubits of `⟨run u, run v⟩` is `⟨u, v⟩` (`sum_inner_run`). The steps that are not
measurements preserve inner products (`inner_step_of_measOf_none`); a measurement contributes
`Σ_b ⟨⟨b|ψ, ⟨b|ψ'⟩ = ⟨ψ, ψ'⟩` for an orthonormal basis `b` of one qubit (`sum_inner_braR`), and the
sum over its outcome is split off the sum over all outcomes (`sum_override_insert`).
-/

namespace QCertBench.PATTERNSEM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY QCertBench.VREG
  QCertBench.GRAPHSTATE QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.CPTP
open scoped InnerProductSpace

noncomputable section

variable {Q : Type*} [DecidableEq Q]

/-! ## Outcome maps on a set of qubits -/

/-- The outcome map `σ₀` with the outcomes `s` on the qubits of `M`. -/
def override (σ₀ : Q → Fin 2) (M : Finset Q) (s : {a // a ∈ M} → Fin 2) : Q → Fin 2 :=
  fun a => if h : a ∈ M then s ⟨a, h⟩ else σ₀ a

lemma outcomeMap_eq_override (P : Pattern Q) (s : Outcomes P) :
    outcomeMap P s = override 0 (P.V \ P.O) s :=
  rfl

lemma override_of_not_mem (σ₀ : Q → Fin 2) {M : Finset Q} (s : {a // a ∈ M} → Fin 2) {a : Q}
    (ha : a ∉ M) : override σ₀ M s a = σ₀ a := by
  simp [override, ha]

/-- Outcomes on `insert i M` are an outcome for `i` and outcomes on `M`. -/
def insertEquiv {M : Finset Q} {i : Q} (hi : i ∉ M) :
    ({a // a ∈ insert i M} → Fin 2) ≃ Fin 2 × ({a // a ∈ M} → Fin 2) where
  toFun s := (s ⟨i, Finset.mem_insert_self i M⟩, fun a => s ⟨a.1, Finset.mem_insert_of_mem a.2⟩)
  invFun p a := if h : a.1 ∈ M then p.2 ⟨a.1, h⟩ else p.1
  left_inv s := by
    funext a
    by_cases h : a.1 ∈ M
    · simp only [dif_pos h]
    · have hai : a.1 = i := by
        rcases Finset.mem_insert.1 a.2 with h' | h'
        · exact h'
        · exact absurd h' h
      simp only [dif_neg h]
      exact congrArg s (Subtype.ext hai.symm)
  right_inv p := by
    rcases p with ⟨b, s'⟩
    refine Prod.ext ?_ ?_
    · show (if h : i ∈ M then _ else b) = b
      rw [dif_neg hi]
    · funext a
      show (if h : a.1 ∈ M then s' ⟨a.1, h⟩ else b) = s' a
      rw [dif_pos a.2]

/-- The sum over the outcomes on `insert i M` as a sum over the outcome of `i` and the outcomes on
`M`. -/
lemma sum_override_insert {E : Type*} [AddCommMonoid E] {M : Finset Q} {i : Q} (hi : i ∉ M)
    (σ₀ : Q → Fin 2) (f : (Q → Fin 2) → E) :
    ∑ s : {a // a ∈ insert i M} → Fin 2, f (override σ₀ (insert i M) s) =
      ∑ b : Fin 2, ∑ s : {a // a ∈ M} → Fin 2, f (override (Function.update σ₀ i b) M s) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (insertEquiv hi) _ _ fun s => ?_
  congr 1
  funext a
  simp only [override, insertEquiv, Equiv.coe_fn_mk]
  by_cases ha : a ∈ M
  · simp [ha]
  · by_cases hai : a = i
    · subst hai
      simp [ha]
    · simp [ha, hai]

/-! ## Steps that depend only on the outcomes they read -/

lemma eval_congr {S : Signal Q} {σ σ' : Q → Fin 2} (h : ∀ a ∈ S.dom, σ a = σ' a) :
    S.eval σ = S.eval σ' := by
  simp only [Signal.eval]
  rw [Finset.sum_congr rfl h]

/-- A step reads the outcomes only on the domains of its signals and at its measured qubit. -/
lemma step_congr {σ σ' : Q → Fin 2} (c : Cmd Q) (S : Finset Q) (hd : ∀ a ∈ c.dom, σ a = σ' a)
    (hm : ∀ i, c.measOf = some i → σ i = σ' i) : step σ c S = step σ' c S := by
  cases c with
  | N i => rfl
  | E i j h => rfl
  | M i p α s t =>
    have hs : s.eval σ = s.eval σ' := eval_congr fun a ha => hd a (Finset.mem_union_left _ ha)
    have ht : t.eval σ = t.eval σ' := eval_congr fun a ha => hd a (Finset.mem_union_right _ ha)
    have hi : σ i = σ' i := hm i rfl
    simp only [step, hs, ht, hi]
  | X i s =>
    have hs : s.eval σ = s.eval σ' := eval_congr hd
    simp only [step, hs]
  | Z i s =>
    have hs : s.eval σ = s.eval σ' := eval_congr hd
    simp only [step, hs]

/-! ## Steps that are isometries -/

lemma inner_vact_unitary {V : Type*} [Fintype V] [DecidableEq V] {U : VOp V}
    (hU : U ∈ unitaryGroup (VQubits V) ℂ) (φ ψ : VState V) :
    ⟪vact U φ, vact U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_vact,
    ← vact_mul_apply, hUU, vact_one_apply]

lemma cz_mem_unitaryGroup {V : Type*} [Fintype V] [DecidableEq V] (a b : V) :
    cz a b ∈ unitaryGroup (VQubits V) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, cz, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  split_ifs with h <;> simp [h]

lemma pauliX_pow_mul (k : ℕ) (hk : k < 2) :
    pauliXMat ^ k * (pauliXMat ^ k)ᴴ = 1 := by
  interval_cases k
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_pow_mul (k : ℕ) (hk : k < 2) :
    pauliZMat ^ k * (pauliZMat ^ k)ᴴ = 1 := by
  interval_cases k
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma inner_plus_plus : ⟪plus, plus⟫_ℂ = 1 := by
  rw [OPENGRAPH.inner_state1, OPENGRAPH.plus_at, OPENGRAPH.plus_at]
  have h : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := sqrt_two_inv_mul_self
  simp only [map_inv₀, Complex.conj_ofReal, h]
  norm_num

/-- Preparations, entanglings and corrections that fit the live set preserve inner products. -/
lemma inner_step_of_measOf_none (σ : Q → Fin 2) {c : Cmd Q} {S : Finset Q}
    (hfit : c.LiveStep S (nextLive c S)) (hc : c.measOf = none) (u v : Reg S) :
    ⟪step σ c S u, step σ c S v⟫_ℂ = ⟪u, v⟫_ℂ := by
  cases c with
  | N i =>
    have hi : i ∉ S := hfit.1
    have h : ∀ w : Reg S, step σ (.N i) S w =
        relabel (addQubitEquiv (T := insert i S) hi rfl) (vtensor w plus) := fun w => by
      simp only [step, hi, not_false_eq_true, ↓reduceDIte]
      rfl
    rw [h, h, LinearIsometryEquiv.inner_map_map, inner_vtensor, inner_plus_plus, mul_one]
  | E i j hij =>
    obtain ⟨hi, hj, -⟩ := hfit
    have h : ∀ w : Reg S, step σ (.E i j hij) S w =
        vact (cz (V := {a // a ∈ S}) ⟨i, hi⟩ ⟨j, hj⟩) w := fun w => by
      simp only [step, hi, hj, and_self, ↓reduceDIte]
      rfl
    rw [h, h]
    exact inner_vact_unitary (cz_mem_unitaryGroup _ _) u v
  | M i p α s t => exact absurd hc (by simp [Cmd.measOf])
  | X i s =>
    obtain ⟨hi, -⟩ := hfit
    have h : ∀ w : Reg S, step σ (.X i s) S w =
        vact (onSite (V := {a // a ∈ S}) ⟨i, hi⟩ (pauliXMat ^ (s.eval σ : ℕ))) w := fun w => by
      simp only [step, hi, ↓reduceDIte]
      rfl
    rw [h, h]
    exact inner_vact_unitary (onSite_mem_unitaryGroup _ (pauliX_pow_mul _ (s.eval σ).isLt)) u v
  | Z i s =>
    obtain ⟨hi, -⟩ := hfit
    have h : ∀ w : Reg S, step σ (.Z i s) S w =
        vact (onSite (V := {a // a ∈ S}) ⟨i, hi⟩ (pauliZMat ^ (s.eval σ : ℕ))) w := fun w => by
      simp only [step, hi, ↓reduceDIte]
      rfl
    rw [h, h]
    exact inner_vact_unitary (onSite_mem_unitaryGroup _ (pauliZ_pow_mul _ (s.eval σ).isLt)) u v

/-! ## A measurement: completeness of the basis -/

/-- `Σ_b |b⟩ ⊗ ⟨b|ψ = ψ` for a basis `b` of the measured qubit with `Σ_b |b⟩⟨b| = 1`. -/
lemma sum_vtensor_braR {A : Type*} [Fintype A] [DecidableEq A] (φ : Fin 2 → State 1)
    (hφ : ketbra (φ 0) + ketbra (φ 1) = 1) (ψ : VState (A ⊕ Fin 1)) :
    ∑ b : Fin 2, vtensor (braR (φ b) ψ) (φ b) = ψ := by
  refine state_ext_elim fun x y => ?_
  have hδ : ∀ y' : VQubits (Fin 1),
      φ 0 y * star (φ 0 y') + φ 1 y * star (φ 1 y') = if y = y' then 1 else 0 := fun y' => by
    have := congrFun (congrFun hφ y) y'
    simp only [Matrix.add_apply, ketbra, Matrix.of_apply, Matrix.one_apply] at this
    exact this
  simp only [Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply, vtensor_apply_elim, braR_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single y]
  · have h := hδ y
    rw [if_pos rfl] at h
    linear_combination ψ (Sum.elim x y) * h
  · intro y' _ hy'
    have h := hδ y'
    rw [if_neg (Ne.symm hy')] at h
    linear_combination ψ (Sum.elim x y') * h
  · simp

/-- **A measurement sums to the identity**: `Σ_b ⟨⟨b|ψ, ⟨b|ψ'⟩ = ⟨ψ, ψ'⟩`. -/
lemma sum_inner_braR {A : Type*} [Fintype A] [DecidableEq A] (φ : Fin 2 → State 1)
    (hφ : ketbra (φ 0) + ketbra (φ 1) = 1) (ψ ψ' : VState (A ⊕ Fin 1)) :
    ∑ b : Fin 2, ⟪braR (φ b) ψ, braR (φ b) ψ'⟫_ℂ = ⟪ψ, ψ'⟫_ℂ := by
  have h : ∀ b, ⟪braR (φ b) ψ, braR (φ b) ψ'⟫_ℂ = ⟪vtensor (braR (φ b) ψ) (φ b), ψ'⟫_ℂ :=
    fun b => (inner_vtensor_left _ _ _).symm
  rw [Finset.sum_congr rfl fun b _ => h b, ← sum_inner, sum_vtensor_braR φ hφ ψ]

lemma ketPlane_sum (p : Plane) (α : ℝ) : ketbra (ketPlane p α 0) + ketbra (ketPlane p α 1) = 1 := by
  obtain ⟨θ, φ, h⟩ := ketPlane_eq p α
  rw [h]
  exact ketbra_ketTP_sum θ φ

/-- **The measurement step sums to the identity** over its outcome, when its signals do not read
its own outcome. -/
lemma sum_inner_step_M (σ₀ : Q → Fin 2) {i : Q} (p : Plane) (α : ℝ) (s t : Signal Q)
    {S : Finset Q} (hi : i ∈ S) (hs : i ∉ s.dom) (ht : i ∉ t.dom) (u v : Reg S) :
    ∑ b : Fin 2, ⟪step (Function.update σ₀ i b) (.M i p α s t) S u,
      step (Function.update σ₀ i b) (.M i p α s t) S v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hse : ∀ b, s.eval (Function.update σ₀ i b) = s.eval σ₀ := fun b =>
    eval_congr fun a ha => Function.update_of_ne (fun h : a = i => hs (h ▸ ha)) _ _
  have hte : ∀ b, t.eval (Function.update σ₀ i b) = t.eval σ₀ := fun b =>
    eval_congr fun a ha => Function.update_of_ne (fun h : a = i => ht (h ▸ ha)) _ _
  have key : ∀ b (w : Reg S), step (Function.update σ₀ i b) (.M i p α s t) S w =
      braR (ketPlane p (planeAngle p α (s.eval σ₀) (t.eval σ₀)) b)
        (relabel (addQubitEquiv (S := S.erase i) (T := S) (Finset.notMem_erase i S)
          (Finset.insert_erase hi).symm).symm w) := fun b w => by
    simp only [step, hi, ↓reduceDIte, hse b, hte b, Function.update_self]
    rfl
  simp only [key]
  rw [sum_inner_braR _ (ketPlane_sum p _), LinearIsometryEquiv.inner_map_map]

/-! ## The induction along a run -/

/-- Every command of the list fits the live set where it runs. -/
def FitsAll : List (Cmd Q) → Finset Q → Prop
  | [], _ => True
  | c :: l, S => c.LiveStep S (nextLive c S) ∧ FitsAll l (nextLive c S)

/-- No command depends on an outcome measured at its position or later. -/
def Causal : List (Cmd Q) → Prop
  | [] => True
  | c :: l => Disjoint c.dom (measuredIn (c :: l)) ∧ Causal l

lemma measuredIn_cons_of_none {c : Cmd Q} (l : List (Cmd Q)) (hc : c.measOf = none) :
    measuredIn (c :: l) = measuredIn l := by
  simp [measuredIn, List.filterMap_cons, hc]

lemma measuredIn_cons_M (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q) (l : List (Cmd Q)) :
    measuredIn (Cmd.M i p α s t :: l) = insert i (measuredIn l) := by
  simp [measuredIn, List.filterMap_cons, Cmd.measOf]

/-- **`Σ_𝐬 ⟨run u, run v⟩ = ⟨u, v⟩`** along a list whose commands fit, measure each qubit once and
read only earlier outcomes: the outcomes of its measured qubits are summed over, the others are
those of `σ₀`. -/
theorem sum_inner_run : ∀ (l : List (Cmd Q)) (S : Finset Q) (σ₀ : Q → Fin 2) (M : Finset Q),
    measuredIn l = M → FitsAll l S → (l.filterMap Cmd.measOf).Nodup → Causal l →
    ∀ u v : Reg S, ∑ s : {a // a ∈ M} → Fin 2,
      ⟪run (override σ₀ M s) l S u, run (override σ₀ M s) l S v⟫_ℂ = ⟪u, v⟫_ℂ
  | [], S, σ₀, M, hM, _, _, _, u, v => by
    subst hM
    have hone : ∀ s s' : {a // a ∈ measuredIn ([] : List (Cmd Q))} → Fin 2, s = s' :=
      fun s s' => funext fun a => absurd a.2 (by simp [measuredIn])
    let s₀ : {a // a ∈ measuredIn ([] : List (Cmd Q))} → Fin 2 := fun _ => 0
    rw [Fintype.sum_eq_single s₀ fun s hs => absurd (hone s s₀) hs]
    rfl
  | c :: l, S, σ₀, M, hM, hfit, hnd, hca, u, v => by
    obtain ⟨hstep, hfit'⟩ := hfit
    obtain ⟨hdisj, hca'⟩ := hca
    rw [hM] at hdisj
    have hrun : ∀ (σ : Q → Fin 2) (w : Reg S),
        run σ (c :: l) S w = run σ l (nextLive c S) (step σ c S w) := fun _ _ => rfl
    simp only [hrun]
    by_cases hc : c.measOf = none
    · have hM' : measuredIn l = M := by rw [← hM, measuredIn_cons_of_none l hc]
      have hnd' : (l.filterMap Cmd.measOf).Nodup := by
        simpa [List.filterMap_cons, hc] using hnd
      have hst : ∀ s : {a // a ∈ M} → Fin 2, step (override σ₀ M s) c S = step σ₀ c S :=
        fun s => step_congr c S
          (fun a ha => override_of_not_mem σ₀ s (Finset.disjoint_left.1 hdisj ha))
          (fun j hj => by rw [hc] at hj; cases hj)
      simp only [hst]
      rw [sum_inner_run l _ σ₀ M hM' hfit' hnd' hca']
      exact inner_step_of_measOf_none σ₀ hstep hc u v
    · cases c with
      | N _ => exact absurd rfl hc
      | E _ _ _ => exact absurd rfl hc
      | X _ _ => exact absurd rfl hc
      | Z _ _ => exact absurd rfl hc
      | M i p α s t =>
        have hMi : M = insert i (measuredIn l) := by rw [← hM, measuredIn_cons_M]
        have hnd' : (l.filterMap Cmd.measOf).Nodup := by
          simp only [List.filterMap_cons, Cmd.measOf] at hnd
          exact (List.nodup_cons.1 hnd).2
        have hil : i ∉ measuredIn l := by
          simp only [List.filterMap_cons, Cmd.measOf] at hnd
          intro h
          exact (List.nodup_cons.1 hnd).1 (List.mem_toFinset.1 h)
        subst hMi
        have hdom : ∀ a ∈ (Cmd.M i p α s t).dom, a ∉ insert i (measuredIn l) :=
          fun a ha => Finset.disjoint_left.1 hdisj ha
        have hs : i ∉ s.dom := fun h =>
          hdom i (Finset.mem_union_left _ h) (Finset.mem_insert_self i _)
        have ht : i ∉ t.dom := fun h =>
          hdom i (Finset.mem_union_right _ h) (Finset.mem_insert_self i _)
        refine (sum_override_insert hil σ₀ (fun σ =>
          ⟪run σ l (nextLive (.M i p α s t) S) (step σ (.M i p α s t) S u),
            run σ l (nextLive (.M i p α s t) S) (step σ (.M i p α s t) S v)⟫_ℂ)).trans ?_
        have hst : ∀ (b : Fin 2) (s' : {a // a ∈ measuredIn l} → Fin 2),
            step (override (Function.update σ₀ i b) (measuredIn l) s') (.M i p α s t) S =
              step (Function.update σ₀ i b) (.M i p α s t) S := fun b s' =>
          step_congr _ S
            (fun a ha => override_of_not_mem _ s' fun h => hdom a ha (Finset.mem_insert_of_mem h))
            (fun j hj => by
              cases hj
              exact override_of_not_mem _ s' hil)
        simp only [hst]
        rw [Finset.sum_congr rfl fun b _ =>
          sum_inner_run l _ (Function.update σ₀ i b) (measuredIn l) rfl hfit' hnd' hca' _ _]
        exact sum_inner_step_M σ₀ p α s t hstep.1 hs ht u v

end

end QCertBench.PATTERNSEM
