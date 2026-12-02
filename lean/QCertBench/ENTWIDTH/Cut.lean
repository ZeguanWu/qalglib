import QCertBench.ENTWIDTH.Entropy
import QCertBench.LOCC.Forward
import QCertBench.VREG.Basic

/-!
# ENTWIDTH: reduced states across a cut

* `cutState_eq`: `ρ_A` (VREG's partial trace) is item LOCC's `reducedA` of the coefficients of `|ψ⟩` in the product
  basis of `𝓗_A ⊗ 𝓗_B` (item UNIVRESOURCE's `bisplit`).
* `isState_bisplit`, `cutEntropy_nonneg`, `cutEntropy_empty`: for a state, `E_{A,B} ≥ 0`, and `E_{∅,V} = 0`.
* `entropy_reducedA_extend`: if a bipartite vector is another one placed along injective maps of both sides (zero
  elsewhere), the entropies of the reduced states agree.
* `cutEntropy_pad` (VDMB07 p. 24, "`E_{A,B}(|ψ⟩) = E_{A′,B}(|ψ⟩|0⟩)`", here for qubits in `|0⟩` on any positions):
  `E_{X, Xᶜ}(|φ⟩_A|0⟩_Ā) = E_{e⁻¹X, e⁻¹Xᶜ}(|φ⟩)`.
-/

namespace QCertBench.ENTWIDTH

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

/-! ## `ρ_A` as item LOCC's reduced state -/

section General

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma label_split (A : Finset V) (x : VQubits {a // a ∈ A}) (y : VQubits {a // a ∉ A}) :
    (labelEquiv (splitEquiv A).symm).symm (Sum.elim x y) = fun a => if h : a ∈ A then x ⟨a, h⟩ else y ⟨a, h⟩ := by
  funext a
  by_cases h : a ∈ A <;> simp [labelEquiv_symm_apply, splitEquiv, h]

lemma cutState_eq (A : Finset V) (ψ : VState V) :
    cutState A ψ = LOCC.reducedA (UNIVRESOURCE.bisplit A ψ) := by
  ext x x'
  simp only [cutState, ptraceR, relabelOp, reindex_apply, submatrix_apply, Matrix.of_apply, ketbra,
    LOCC.reducedA, UNIVRESOURCE.bisplit, label_split]

lemma isState_bisplit (A : Finset V) {ψ : VState V} (hψ : ‖ψ‖ = 1) :
    LOCC.IsState (UNIVRESOURCE.bisplit A ψ) := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hψ
  rw [LOCC.IsState, ← hψ]
  exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => Fin 2).symm _ _ fun _ => rfl

lemma cutState_posSemidef (A : Finset V) (ψ : VState V) : (cutState A ψ).PosSemidef := by
  rw [cutState_eq]
  exact LOCC.reducedA_posSemidef _

lemma cutState_isHermitian (A : Finset V) (ψ : VState V) : (cutState A ψ).IsHermitian :=
  (cutState_posSemidef A ψ).isHermitian

lemma trace_cutState (A : Finset V) {ψ : VState V} (hψ : ‖ψ‖ = 1) : (cutState A ψ).trace = 1 := by
  rw [cutState_eq]
  exact LOCC.trace_reducedA (isState_bisplit A hψ)

lemma cutEntropy_nonneg (A : Finset V) {ψ : VState V} (hψ : ‖ψ‖ = 1) : 0 ≤ cutEntropy A ψ :=
  entropy_nonneg (cutState_posSemidef A ψ) (trace_cutState A hψ)

/-- The trivial cut `(∅, V)` has entropy `0`. -/
lemma cutEntropy_empty {ψ : VState V} (hψ : ‖ψ‖ = 1) : cutEntropy ∅ ψ = 0 := by
  have : IsEmpty {a // a ∈ (∅ : Finset V)} := ⟨fun a => Finset.notMem_empty _ a.2⟩
  have : Unique (VQubits {a // a ∈ (∅ : Finset V)}) := Pi.uniqueOfIsEmpty _
  exact entropy_of_unique (cutState_isHermitian ∅ ψ) (trace_cutState ∅ hψ)

/-- **Eq. (14) across a cut**: `E_{A,B}(|ψ⟩) ≤ log₂ χ_{A,B}(|ψ⟩)` for a state. -/
lemma cutEntropy_le_logb_cutRank (A : Finset V) {ψ : VState V} (hψ : ‖ψ‖ = 1) :
    cutEntropy A ψ ≤ Real.logb 2 (cutRank A ψ) :=
  entropy_le_logb_rank (cutState_posSemidef A ψ) (trace_cutState A hψ)

end General

/-! ## Vectors placed along injective maps -/

section Extend

variable {ιA ιB κA κB : Type} [Fintype ιA] [Fintype ιB] [Fintype κA] [Fintype κB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq κA] [DecidableEq κB]

omit [DecidableEq ιB] [DecidableEq κB] in
/-- If `ψ′(f a, g b) = ψ(a, b)` and `ψ′` vanishes off `range f × range g`, with `f`, `g` injective, then
`S(ρ_{ψ′}) = S(ρ_ψ)`: `ρ_{ψ′}` is `ρ_ψ` placed along `f`, zero elsewhere. -/
lemma entropy_reducedA_extend {f : ιA → κA} {g : ιB → κB} (hf : Function.Injective f)
    (hg : Function.Injective g) (ψ : ιA × ιB → ℂ) (ψ' : κA × κB → ℂ) (h : ∀ a b, ψ' (f a, g b) = ψ (a, b))
    (h0 : ∀ k l, (k ∉ Set.range f ∨ l ∉ Set.range g) → ψ' (k, l) = 0) :
    entropy (LOCC.reducedA ψ') = entropy (LOCC.reducedA ψ) := by
  classical
  refine entropy_extend hf (LOCC.reducedA_isHermitian ψ) _ (fun a a' => ?_) (fun k k' hk => ?_)
  · simp only [LOCC.reducedA, Matrix.of_apply]
    symm
    refine Fintype.sum_of_injective g hg _ _ (fun l hl => ?_) (fun b => by rw [h, h])
    rw [h0 _ _ (Or.inr hl), zero_mul]
  · simp only [LOCC.reducedA, Matrix.of_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases hk with hk | hk
    · rw [h0 _ _ (Or.inl hk), zero_mul]
    · rw [h0 k' l (Or.inl hk), star_zero, mul_zero]

end Extend

/-! ## Qubits in `|0⟩` -/

section Pad

variable {n N : ℕ} (e : Fin n ↪ Fin N)

/-- A label of `{i // Q i}` (with `Q i ↔ P (e i)`) placed on `{a // P a}` along `e`, `0` off the image of `e`. -/
def lift (P : Fin N → Prop) (Q : Fin n → Prop) (hQ : ∀ i, Q i ↔ P (e i)) (s : {i // Q i} → Fin 2) :
    {a // P a} → Fin 2 :=
  fun a => if h : ∃ i, e i = a.1 then s ⟨h.choose, (hQ _).2 (by rw [h.choose_spec]; exact a.2)⟩ else 0

/-- A label of `Fin n` placed on `Fin N` along `e`, `0` off the image of `e`. -/
def liftAll (x : Qubits n) : Qubits N :=
  fun j => if h : ∃ i, e i = j then x h.choose else 0

lemma liftAll_e (x : Qubits n) (i : Fin n) : liftAll e x (e i) = x i := by
  have hex : ∃ j, e j = e i := ⟨i, rfl⟩
  simp only [liftAll, dite_eq_left hex]
  exact congrArg x (e.injective hex.choose_spec)

lemma liftAll_off (x : Qubits n) (j : Fin N) (hj : ∀ i, e i ≠ j) : liftAll e x j = 0 := by
  have hex : ¬ ∃ i, e i = j := fun ⟨i, hi⟩ => hj i hi
  simp only [liftAll, dite_eq_right hex]

lemma liftAll_comp (x : Qubits n) : liftAll e x ∘ e = x :=
  funext fun i => liftAll_e e x i

lemma liftAll_injective : Function.Injective (liftAll e) := fun x y h => by
  rw [← liftAll_comp e x, ← liftAll_comp e y, h]

variable {e}

lemma norm_pad (φ : State n) : ‖UNIVRESOURCE.pad e φ‖ = ‖φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  symm
  refine Fintype.sum_of_injective (liftAll e) (liftAll_injective e) _ _ (fun z hz => ?_) (fun x => ?_)
  · simp only [UNIVRESOURCE.pad, PiLp.toLp_apply]
    rw [ite_eq_right]
    · simp
    · intro hall
      exact hz ⟨z ∘ e, funext fun j => by
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          exact liftAll_e e _ i
        · push Not at hj
          rw [liftAll_off e _ j hj, hall j hj]⟩
  · simp only [UNIVRESOURCE.pad, PiLp.toLp_apply]
    rw [ite_eq_left (fun j hj => liftAll_off e x j hj), liftAll_comp]

lemma lift_e (P : Fin N → Prop) (Q : Fin n → Prop) (hQ : ∀ i, Q i ↔ P (e i)) (s : {i // Q i} → Fin 2)
    (i : Fin n) (hi : P (e i)) : lift e P Q hQ s ⟨e i, hi⟩ = s ⟨i, (hQ i).2 hi⟩ := by
  have hex : ∃ j, e j = e i := ⟨i, rfl⟩
  have hc : hex.choose = i := e.injective hex.choose_spec
  simp only [lift]
  split
  · rename_i h
    congr 1
    exact Subtype.ext (e.injective h.choose_spec)
  · exact absurd hex ‹_›

lemma lift_off (P : Fin N → Prop) (Q : Fin n → Prop) (hQ : ∀ i, Q i ↔ P (e i)) (s : {i // Q i} → Fin 2)
    (a : {a // P a}) (ha : ∀ i, e i ≠ a.1) : lift e P Q hQ s a = 0 := by
  simp only [lift]
  split
  · rename_i h
    exact absurd h.choose_spec (ha _)
  · rfl

lemma lift_injective (P : Fin N → Prop) (Q : Fin n → Prop) (hQ : ∀ i, Q i ↔ P (e i)) :
    Function.Injective (lift e P Q hQ) := fun s s' h => by
  funext i
  have := congrFun h ⟨e i.1, (hQ i.1).1 i.2⟩
  rwa [lift_e, lift_e] at this

lemma mem_range_lift (P : Fin N → Prop) (Q : Fin n → Prop) (hQ : ∀ i, Q i ↔ P (e i)) {k : {a // P a} → Fin 2}
    (hk : ∀ a : {a // P a}, (∀ i, e i ≠ a.1) → k a = 0) : k ∈ Set.range (lift e P Q hQ) := by
  refine ⟨fun i => k ⟨e i.1, (hQ i.1).1 i.2⟩, funext fun a => ?_⟩
  by_cases ha : ∃ i, e i = a.1
  · obtain ⟨i, hi⟩ := ha
    obtain ⟨a, ha'⟩ := a
    subst hi
    rw [lift_e]
  · push Not at ha
    rw [lift_off _ _ _ _ _ ha, hk a ha]

lemma exists_of_not_mem_range_lift (P : Fin N → Prop) (Q : Fin n → Prop) (hQ : ∀ i, Q i ↔ P (e i))
    {k : {a // P a} → Fin 2} (hk : k ∉ Set.range (lift e P Q hQ)) :
    ∃ a : {a // P a}, (∀ i, e i ≠ a.1) ∧ k a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hk (mem_range_lift P Q hQ hcon)

/-- **The cut entropy of `|φ⟩_A|0⟩_Ā`** (item UNIVRESOURCE's `pad`): across `(X, Xᶜ)` it is that of `|φ⟩` across
`(e⁻¹X, e⁻¹Xᶜ)`. -/
theorem cutEntropy_pad (X : Finset (Fin N)) (φ : State n) :
    cutEntropy X (UNIVRESOURCE.pad e φ) = cutEntropy (X.preimage e e.injective.injOn) φ := by
  set Y := X.preimage e e.injective.injOn
  have hY : ∀ i, i ∈ Y ↔ e i ∈ X := fun i => Finset.mem_preimage
  have hY' : ∀ i, i ∉ Y ↔ e i ∉ X := fun i => not_congr (hY i)
  unfold cutEntropy
  rw [cutState_eq, cutState_eq]
  refine entropy_reducedA_extend (lift_injective (· ∈ X) (· ∈ Y) hY)
    (lift_injective (· ∉ X) (· ∉ Y) hY') _ _ (fun s t => ?_) (fun k l hkl => ?_)
  · simp only [UNIVRESOURCE.bisplit, UNIVRESOURCE.pad, PiLp.toLp_apply]
    rw [ite_eq_left]
    · refine congrArg _ (funext fun i => ?_)
      by_cases hi : e i ∈ X
      · simp only [Function.comp_apply]
        rw [dite_eq_left hi, dite_eq_left ((hY i).2 hi), lift_e]
      · simp only [Function.comp_apply]
        rw [dite_eq_right hi, dite_eq_right (mt (hY i).1 hi), lift_e]
    · intro j hj
      by_cases hjX : j ∈ X
      · rw [dite_eq_left hjX, lift_off _ _ _ _ _ hj]
      · rw [dite_eq_right hjX, lift_off _ _ _ _ _ hj]
  · simp only [UNIVRESOURCE.bisplit, UNIVRESOURCE.pad, PiLp.toLp_apply]
    rw [ite_eq_right]
    intro hall
    rcases hkl with hk | hl
    · obtain ⟨a, ha, hka⟩ := exists_of_not_mem_range_lift _ _ hY hk
      have := hall a.1 ha
      rw [dite_eq_left a.2] at this
      exact hka this
    · obtain ⟨a, ha, hla⟩ := exists_of_not_mem_range_lift _ _ hY' hl
      have := hall a.1 ha
      rw [dite_eq_right a.2] at this
      exact hla this


end Pad

end

end QCertBench.ENTWIDTH
