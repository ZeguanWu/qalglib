import QCertBench.UNIVRESOURCE.Statement
import QCertBench.VREG.Basic
import QCertBench.CIRCUIT.Gates

/-!
# UNIVRESOURCE: the bridge to item LOCC's bipartite model

Grouping the sites into `S` (Alice) and `V ∖ S` (Bob), a protocol with single-qubit parties becomes one of item LOCC's
(`toBi`): a measurement of party `a ∈ S` with operators `M_j` is Alice's measurement with `M_j^a` on `𝓗_S`, and one of
`a ∉ S` is Bob's.
* `onSite_isMeasurement`: `{M_j^a}` satisfies the completeness relation when `{M_j}` does (through VREG's relabelling
  to `Fin n` and CIRCUIT's `embed`).
* `bisplit_onSite_mem`, `bisplit_onSite_not_mem`: `bisplit S (M^a ψ) = (M^a ⊗ I)(bisplit S ψ)` for `a ∈ S`, and
  `(I ⊗ M^a)(bisplit S ψ)` for `a ∉ S`: the label `x` of `V` is `(x_S, x_{V∖S})` (`labelSplit`).
* `valid_toBi`, `ends_toBi`: by induction on the protocol.
-/

namespace QCertBench.UNIVRESOURCE

open Matrix QCertBench.CIRCUIT QCertBench.VREG
open scoped Kronecker

noncomputable section

section Bridge

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## One-site operators -/

lemma op1_sum {k : ℕ} (f : Fin k → Matrix (Fin 2) (Fin 2) ℂ) : op1 (∑ j, f j) = ∑ j, op1 (f j) := by
  ext x y
  simp [op1, Matrix.sum_apply]

/-- `{M_j^a}` is a measurement when `{M_j}` is. -/
lemma onSite_isMeasurement (a : V) {k : ℕ} {M : Fin k → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : LOCC.IsMeasurement M) : LOCC.IsMeasurement (fun j => onSite a (M j)) := by
  unfold LOCC.IsMeasurement at hM ⊢
  set e := Fintype.equivFin V
  apply relabelOp_injective e
  rw [relabelOp_sum, relabelOp_one]
  simp_rw [relabelOp_mul, relabelOp_conjTranspose, relabelOp_onSite_fin, ← embed_conjTranspose,
    ← embed_mul, ← embed_sum, ← op1_conjTranspose, ← op1_mul, ← op1_sum, hM, op1_one, embed_one]

/-- The entries of `A^a`: `A(x_a, y_a)` when `x` and `y` agree off `a`, and `0` otherwise. -/
lemma onSite_apply (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : VQubits V) :
    onSite a A x y = if ∀ b, b ≠ a → x b = y b then A (x a) (y a) else 0 := by
  simp only [onSite, place, op1, Matrix.of_apply]
  refine if_congr ⟨fun h b hb => h b fun _ => Ne.symm hb, fun h b hb => h b (Ne.symm (hb 0))⟩ rfl rfl

/-! ## Splitting a label into its `S` and `V ∖ S` parts -/

variable (S : Finset V)

/-- The label of `V` with the part `s` on `S` and `t` on `V ∖ S`. -/
def comb (s : VQubits {a // a ∈ S}) (t : VQubits {a // a ∉ S}) : VQubits V :=
  fun a => if h : a ∈ S then s ⟨a, h⟩ else t ⟨a, h⟩

/-- A label of `V` is a pair of labels of `S` and `V ∖ S`. -/
def labelSplit : VQubits V ≃ VQubits {a // a ∈ S} × VQubits {a // a ∉ S} where
  toFun x := (fun b => x b.1, fun b => x b.1)
  invFun p := comb S p.1 p.2
  left_inv x := by
    funext a
    by_cases h : a ∈ S <;> simp [comb, h]
  right_inv p := by
    ext b
    · simp [comb, b.2]
    · simp [comb, b.2]

omit [Fintype V] in
lemma comb_mem {a : V} (ha : a ∈ S) (s : VQubits {a // a ∈ S}) (t : VQubits {a // a ∉ S}) :
    comb S s t a = s ⟨a, ha⟩ := by
  simp [comb, ha]

omit [Fintype V] in
lemma comb_not_mem {a : V} (ha : a ∉ S) (s : VQubits {a // a ∈ S}) (t : VQubits {a // a ∉ S}) :
    comb S s t a = t ⟨a, ha⟩ := by
  simp [comb, ha]

/-- `A^a` with `a ∈ S`, on split labels: `A^a ⊗ I`. -/
lemma onSite_comb_mem {a : V} (ha : a ∈ S) (A : Matrix (Fin 2) (Fin 2) ℂ) (s s' : VQubits {a // a ∈ S})
    (t t' : VQubits {a // a ∉ S}) :
    onSite a A (comb S s t) (comb S s' t') =
      onSite ⟨a, ha⟩ A s s' * (1 : Matrix (VQubits {a // a ∉ S}) (VQubits {a // a ∉ S}) ℂ) t t' := by
  rw [onSite_apply, onSite_apply, Matrix.one_apply, comb_mem S ha, comb_mem S ha]
  have hiff : (∀ b, b ≠ a → comb S s t b = comb S s' t' b) ↔
      (∀ b : {a // a ∈ S}, b ≠ ⟨a, ha⟩ → s b = s' b) ∧ t = t' := by
    constructor
    · intro h
      refine ⟨fun b hb => ?_, funext fun b => ?_⟩
      · have := h b.1 fun he => hb (Subtype.ext he)
        rwa [comb_mem S b.2, comb_mem S b.2] at this
      · have := h b.1 fun he => b.2 (he ▸ ha)
        rwa [comb_not_mem S b.2, comb_not_mem S b.2] at this
    · rintro ⟨h1, rfl⟩ b hb
      by_cases hS : b ∈ S
      · rw [comb_mem S hS, comb_mem S hS]
        exact h1 ⟨b, hS⟩ fun he => hb (congrArg Subtype.val he)
      · rw [comb_not_mem S hS, comb_not_mem S hS]
  rw [if_congr hiff rfl rfl, ite_zero_mul_ite_zero, mul_one]

/-- `A^a` with `a ∉ S`, on split labels: `I ⊗ A^a`. -/
lemma onSite_comb_not_mem {a : V} (ha : a ∉ S) (A : Matrix (Fin 2) (Fin 2) ℂ) (s s' : VQubits {a // a ∈ S})
    (t t' : VQubits {a // a ∉ S}) :
    onSite a A (comb S s t) (comb S s' t') =
      (1 : Matrix (VQubits {a // a ∈ S}) (VQubits {a // a ∈ S}) ℂ) s s' * onSite ⟨a, ha⟩ A t t' := by
  rw [onSite_apply, onSite_apply, Matrix.one_apply, comb_not_mem S ha, comb_not_mem S ha]
  have hiff : (∀ b, b ≠ a → comb S s t b = comb S s' t' b) ↔
      s = s' ∧ ∀ b : {a // a ∉ S}, b ≠ ⟨a, ha⟩ → t b = t' b := by
    constructor
    · intro h
      refine ⟨funext fun b => ?_, fun b hb => ?_⟩
      · have := h b.1 fun he => ha (he ▸ b.2)
        rwa [comb_mem S b.2, comb_mem S b.2] at this
      · have := h b.1 fun he => hb (Subtype.ext he)
        rwa [comb_not_mem S b.2, comb_not_mem S b.2] at this
    · rintro ⟨rfl, h1⟩ b hb
      by_cases hS : b ∈ S
      · rw [comb_mem S hS, comb_mem S hS]
      · rw [comb_not_mem S hS, comb_not_mem S hS]
        exact h1 ⟨b, hS⟩ fun he => hb (congrArg Subtype.val he)
  rw [if_congr hiff rfl rfl, ite_zero_mul_ite_zero, one_mul]

omit [Fintype V] in
lemma bisplit_apply (ψ : VState V) (p : VQubits {a // a ∈ S} × VQubits {a // a ∉ S}) :
    bisplit S ψ p = ψ (comb S p.1 p.2) :=
  rfl

/-- `bisplit S (A^a ψ) = (A^a ⊗ I)(bisplit S ψ)` for `a ∈ S`. -/
lemma bisplit_onSite_mem {a : V} (ha : a ∈ S) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : VState V) :
    bisplit S (vact (onSite a A) ψ) = LOCC.onA (onSite ⟨a, ha⟩ A) (bisplit S ψ) := by
  funext p
  obtain ⟨s, t⟩ := p
  rw [bisplit_apply, vact_apply, LOCC.onA, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (labelSplit S) _ _ fun y => ?_
  have hy : y = comb S (labelSplit S y).1 (labelSplit S y).2 := ((labelSplit S).left_inv y).symm
  conv_lhs => rw [hy]
  rw [onSite_comb_mem S ha, kroneckerMap_apply, bisplit_apply]

/-- `bisplit S (A^a ψ) = (I ⊗ A^a)(bisplit S ψ)` for `a ∉ S`. -/
lemma bisplit_onSite_not_mem {a : V} (ha : a ∉ S) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : VState V) :
    bisplit S (vact (onSite a A) ψ) = LOCC.onB (onSite ⟨a, ha⟩ A) (bisplit S ψ) := by
  funext p
  obtain ⟨s, t⟩ := p
  rw [bisplit_apply, vact_apply, LOCC.onB, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (labelSplit S) _ _ fun y => ?_
  have hy : y = comb S (labelSplit S y).1 (labelSplit S y).2 := ((labelSplit S).left_inv y).symm
  conv_lhs => rw [hy]
  rw [onSite_comb_not_mem S ha, kroneckerMap_apply, bisplit_apply]

omit [Fintype V] in
lemma bisplit_smul (c : ℂ) (φ : VState V) : bisplit S (c • φ) = c • bisplit S φ := by
  funext p
  simp [bisplit_apply]

/-! ## The protocol of the coarse-graining -/

/-- **The two-party coarse-graining of a protocol**: a measurement of party `a ∈ S` becomes Alice's, with the
operators `M_j^a` on `𝓗_S`, and one of `a ∉ S` becomes Bob's. -/
def toBi : Protocol V → LOCC.Protocol (VQubits {a // a ∈ S}) (VQubits {a // a ∉ S})
  | .done => .done
  | .meas a k M next =>
    if h : a ∈ S then .alice k (fun j => onSite ⟨a, h⟩ (M j)) (fun j => toBi (next j))
    else .bob k (fun j => onSite ⟨a, h⟩ (M j)) (fun j => toBi (next j))

lemma valid_toBi : ∀ P : Protocol V, P.Valid → (toBi S P).Valid
  | .done, _ => trivial
  | .meas a k M next, ⟨hM, hn⟩ => by
    by_cases h : a ∈ S
    · rw [toBi, dite_eq_left h]
      exact ⟨onSite_isMeasurement _ hM, fun j => valid_toBi (next j) (hn j)⟩
    · rw [toBi, dite_eq_right h]
      exact ⟨onSite_isMeasurement _ hM, fun j => valid_toBi (next j) (hn j)⟩

lemma ends_toBi : ∀ (P : Protocol V) (ψ φ : VState V), P.Ends ψ φ →
    (toBi S P).Ends (bisplit S ψ) (bisplit S φ)
  | .done, ψ, φ, ⟨c, hc⟩ => ⟨c, by rw [hc, bisplit_smul]⟩
  | .meas a k M next, ψ, φ, hE => by
    by_cases h : a ∈ S
    · rw [toBi, dite_eq_left h]
      intro j
      rw [← bisplit_onSite_mem S h]
      exact ends_toBi (next j) _ φ (hE j)
    · rw [toBi, dite_eq_right h]
      intro j
      rw [← bisplit_onSite_not_mem S h]
      exact ends_toBi (next j) _ φ (hE j)

end Bridge

/-- **The bridge to item LOCC**: a deterministic LOCC transformation among single-qubit parties is one of item LOCC's
bipartite model between `S` and `V ∖ S`. -/
theorem bridge : Bridge := by
  intro V _ _ S ψ φ ⟨P, hV, hE⟩
  exact ⟨toBi S P, valid_toBi S P hV, ends_toBi S P ψ φ hE⟩

end

end QCertBench.UNIVRESOURCE
