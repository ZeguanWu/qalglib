import QCertBench.PATCOMPOSE.Statement
import QCertBench.PATTERNSEM.Steps
import QCertBench.PATTERNSEM.Valid
import QCertBench.PATTERNSEM.Run

/-!
# PATCOMPOSE: runs beside untouched qubits (proof)

DKP07 Theorem 1's proof, step 1): "preparation steps `p₂` in `𝒫₂` commute with all actions in `𝒫₁`
since they apply on disjoint sets of qubits". In item PATTERNSEM's model this is a statement about
runs on registers of live sets:

* `run_frame`: if the commands of a list never touch the qubits `F`, a run on `S ∪ F` from a state
  `v ⊗ (k · ψ)`-like vector, `w(z) = v(z|_S) · k`, is the run on `S` with the same factor `k`, entry
  by entry (`step_frame` for one command, from PATTERNSEM's coordinate formulas `step_N_apply`, …).
  With `F = ∅` and `k = 1` it transports a run along an equality of registers (`run_transport`).
* `run_preps`: a block of preparations of fresh qubits multiplies by `(1/√2)` per qubit.
* `run_append_apply`, `run_congr`: runs of concatenated lists, and runs that read the same outcomes.
-/

namespace QCertBench.PATCOMPOSE

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM

noncomputable section

variable {Q : Type*} [DecidableEq Q]

/-- The restriction of a basis label of the register of `T` to the subset `S`. -/
def res {S T : Finset Q} (h : S ⊆ T) (z : VQubits {a // a ∈ T}) : VQubits {a // a ∈ S} :=
  fun a => z ⟨a.1, h a.2⟩

/-! ## Live sets beside untouched qubits -/

lemma nextLive_union (c : Cmd Q) (S F : Finset Q) (hc : Disjoint c.qubits F) :
    nextLive c (S ∪ F) = nextLive c S ∪ F := by
  cases c with
  | N i => exact (Finset.insert_union i S F).symm
  | E i j h => rfl
  | M i p α s t =>
    have hi : i ∉ F := Finset.disjoint_singleton_left.1 hc
    ext a
    simp only [nextLive, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hai, ha | ha⟩
      · exact Or.inl ⟨hai, ha⟩
      · exact Or.inr ha
    · rintro (⟨hai, ha⟩ | ha)
      · exact ⟨hai, Or.inl ha⟩
      · exact ⟨fun h => hi (h ▸ ha), Or.inr ha⟩
  | X i s => rfl
  | Z i s => rfl

lemma disjoint_nextLive {c : Cmd Q} {S F : Finset Q} (hSF : Disjoint S F)
    (hc : Disjoint c.qubits F) : Disjoint (nextLive c S) F := by
  cases c with
  | N i => exact Finset.disjoint_insert_left.2 ⟨Finset.disjoint_singleton_left.1 hc, hSF⟩
  | E i j h => exact hSF
  | M i p α s t => exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hSF
  | X i s => exact hSF
  | Z i s => exact hSF

lemma liveAfter_union : ∀ (l : List (Cmd Q)) (S F : Finset Q), Disjoint S F →
    (∀ c ∈ l, Disjoint c.qubits F) → liveAfter l (S ∪ F) = liveAfter l S ∪ F
  | [], _, _, _, _ => rfl
  | c :: l, S, F, hSF, hl => by
    have hc := hl c List.mem_cons_self
    show liveAfter l (nextLive c (S ∪ F)) = liveAfter l (nextLive c S) ∪ F
    rw [nextLive_union c S F hc]
    exact liveAfter_union l _ F (disjoint_nextLive hSF hc) fun c' h => hl c' (List.mem_cons_of_mem _ h)

/-! ## One command beside untouched qubits -/

lemma step_frame (σ : Q → Fin 2) (c : Cmd Q) {S F T : Finset Q} (hT : T = S ∪ F)
    (hc : Disjoint c.qubits F) (hST : S ⊆ T) (hsub : nextLive c S ⊆ nextLive c T)
    (v : Reg S) (w : Reg T) (k : ℂ) (hw : ∀ z, w z = v (res hST z) * k)
    (z : VQubits {a // a ∈ nextLive c T}) :
    step σ c T w z = step σ c S v (res hsub z) * k := by
  have key : ∀ a ∈ c.qubits, a ∈ T → a ∈ S := fun a ha haT => by
    rw [hT, Finset.mem_union] at haT
    exact haT.resolve_right (Finset.disjoint_left.1 hc ha)
  cases c with
  | N i =>
    by_cases hi : i ∈ S
    · have h1 : step σ (.N i) T w = 0 := by
        simp only [step, hST hi, not_true_eq_false, ↓reduceDIte, LinearMap.zero_apply]
      have h2 : step σ (.N i) S v = 0 := by
        simp only [step, hi, not_true_eq_false, ↓reduceDIte, LinearMap.zero_apply]
      rw [h1, h2]
      simp
    · have hiT : i ∉ T := fun h => hi (key i (by simp [Cmd.qubits]) h)
      rw [step_N_apply σ hiT, step_N_apply σ hi, hw, mul_right_comm]
      rfl
  | E i j hij =>
    by_cases h : i ∈ S ∧ j ∈ S
    · rw [step_E_apply σ hij (hST h.1) (hST h.2), step_E_apply σ hij h.1 h.2, hw, ← mul_assoc]
      rfl
    · have hT' : ¬(i ∈ T ∧ j ∈ T) := fun h' =>
        h ⟨key i (by simp [Cmd.qubits]) h'.1, key j (by simp [Cmd.qubits]) h'.2⟩
      have h1 : step σ (.E i j hij) T w = 0 := by
        simp only [step, hT', ↓reduceDIte, LinearMap.zero_apply]
      have h2 : step σ (.E i j hij) S v = 0 := by
        simp only [step, h, ↓reduceDIte, LinearMap.zero_apply]
      rw [h1, h2]
      simp
  | M i p α s t =>
    by_cases hi : i ∈ S
    · rw [step_M_apply σ p α s t (hST hi), step_M_apply σ p α s t hi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hX : res hST (fun a : {a // a ∈ T} => if h : a.1 ∈ T.erase i then z ⟨a.1, h⟩ else b) =
          fun a : {a // a ∈ S} => if h : a.1 ∈ S.erase i then res hsub z ⟨a.1, h⟩ else b := by
        funext a
        by_cases ha : a.1 = i
        · have h1 : a.1 ∉ T.erase i := by simp [ha]
          have h2 : a.1 ∉ S.erase i := by simp [ha]
          simp only [res, dite_eq_right h1, dite_eq_right h2]
        · have h1 : a.1 ∈ T.erase i := Finset.mem_erase.2 ⟨ha, hST a.2⟩
          have h2 : a.1 ∈ S.erase i := Finset.mem_erase.2 ⟨ha, a.2⟩
          simp only [res, dite_eq_left h1, dite_eq_left h2]
      rw [hw, hX, mul_assoc]
    · have hiT : i ∉ T := fun h => hi (key i (by simp [Cmd.qubits]) h)
      have h1 : step σ (.M i p α s t) T w = 0 := by
        simp only [step, hiT, ↓reduceDIte, LinearMap.zero_apply]
      have h2 : step σ (.M i p α s t) S v = 0 := by
        simp only [step, hi, ↓reduceDIte, LinearMap.zero_apply]
      rw [h1, h2]
      simp
  | X i s =>
    by_cases hi : i ∈ S
    · have hX : res hST (Function.update z ⟨i, hST hi⟩ (z ⟨i, hST hi⟩ + s.eval σ)) =
          Function.update (res hsub z) ⟨i, hi⟩ (res hsub z ⟨i, hi⟩ + s.eval σ) := by
        funext a
        by_cases ha : a = ⟨i, hi⟩
        · subst ha
          simp only [res, Function.update_self]
        · have ha' : (⟨a.1, hST a.2⟩ : {x // x ∈ T}) ≠ ⟨i, hST hi⟩ := fun h =>
            ha (Subtype.ext (show a.1 = i from congrArg Subtype.val h))
          simp only [res, Function.update_of_ne ha', Function.update_of_ne ha]
      rw [step_X_apply σ s (hST hi), step_X_apply σ s hi, hw, hX]
    · have hiT : i ∉ T := fun h => hi (key i (by simp [Cmd.qubits]) h)
      have h1 : step σ (.X i s) T w = 0 := by
        simp only [step, hiT, ↓reduceDIte, LinearMap.zero_apply]
      have h2 : step σ (.X i s) S v = 0 := by
        simp only [step, hi, ↓reduceDIte, LinearMap.zero_apply]
      rw [h1, h2]
      simp
  | Z i s =>
    by_cases hi : i ∈ S
    · rw [step_Z_apply σ s (hST hi), step_Z_apply σ s hi, hw, ← mul_assoc]
      rfl
    · have hiT : i ∉ T := fun h => hi (key i (by simp [Cmd.qubits]) h)
      have h1 : step σ (.Z i s) T w = 0 := by
        simp only [step, hiT, ↓reduceDIte, LinearMap.zero_apply]
      have h2 : step σ (.Z i s) S v = 0 := by
        simp only [step, hi, ↓reduceDIte, LinearMap.zero_apply]
      rw [h1, h2]
      simp

/-! ## Runs beside untouched qubits -/

/-- **A run beside untouched qubits** (DKP07 p. 12, step 1)): if no command of `l` touches `F`, the
run on `S ∪ F` from `w(z) = v(z|_S) · k` is the run on `S` from `v`, times `k`. -/
theorem run_frame (σ : Q → Fin 2) : ∀ (l : List (Cmd Q)) (S F T : Finset Q), T = S ∪ F →
    Disjoint S F → (∀ c ∈ l, Disjoint c.qubits F) →
    ∀ (hsub : liveAfter l S ⊆ liveAfter l T) (v : Reg S) (w : Reg T) (k : ℂ) (hST : S ⊆ T),
      (∀ z, w z = v (res hST z) * k) →
        ∀ z, run σ l T w z = run σ l S v (res hsub z) * k
  | [], _, _, _, _, _, _, _, _, _, _, _, hw => fun z => hw z
  | c :: l, S, F, T, hT, hSF, hl, hsub, v, w, k, hST, hw => by
    intro z
    have hc := hl c List.mem_cons_self
    have hT' : nextLive c T = nextLive c S ∪ F := by
      rw [hT]
      exact nextLive_union c S F hc
    have hsub' : nextLive c S ⊆ nextLive c T := by
      rw [hT']
      exact Finset.subset_union_left
    rw [run_cons_apply, run_cons_apply]
    exact run_frame σ l (nextLive c S) F (nextLive c T) hT' (disjoint_nextLive hSF hc)
      (fun c' h => hl c' (List.mem_cons_of_mem _ h)) hsub (step σ c S v) (step σ c T w) k hsub'
      (step_frame σ c hT hc hST hsub' v w k hw) z

/-- **Transport along an equality of registers**: `run_frame` with no extra qubit. -/
theorem run_transport (σ : Q → Fin 2) (l : List (Cmd Q)) {S T : Finset Q} (h : T = S)
    (hST : S ⊆ T) (hsub : liveAfter l S ⊆ liveAfter l T) (v : Reg S) (w : Reg T)
    (hw : ∀ z, w z = v (res hST z)) (z : VQubits {a // a ∈ liveAfter l T}) :
    run σ l T w z = run σ l S v (res hsub z) := by
  have := run_frame σ l S ∅ T (by rw [h, Finset.union_empty]) (Finset.disjoint_empty_right S)
    (fun c _ => Finset.disjoint_empty_right _) hsub v w 1 hST (fun z => by rw [hw, mul_one]) z
  rwa [mul_one] at this

/-! ## Preparations, concatenation, and the outcomes a run reads -/

/-- **A block of preparations of fresh qubits**: each multiplies by `1/√2` (`|+⟩` in coordinates). -/
theorem run_preps (σ : Q → Fin 2) : ∀ (ns : List Q) (S : Finset Q), ns.Nodup → (∀ a ∈ ns, a ∉ S) →
    ∀ (hsub : S ⊆ liveAfter (ns.map Cmd.N) S) (v : Reg S) (z),
      run σ (ns.map Cmd.N) S v z = v (res hsub z) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ ns.length
  | [], S, _, _, hsub, v, z => by
    rw [List.length_nil, pow_zero, mul_one]
    rfl
  | a :: ns, S, hnd, hS, hsub, v, z => by
    have ha : a ∉ S := hS a List.mem_cons_self
    have hS' : ∀ b ∈ ns, b ∉ insert a S := fun b hb => by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => (List.nodup_cons.1 hnd).1 (h ▸ hb), hS b (List.mem_cons_of_mem _ hb)⟩
    have hsub' : insert a S ⊆ liveAfter (ns.map Cmd.N) (insert a S) := by
      rw [(fitsAll_map_N ns (insert a S) (List.nodup_cons.1 hnd).2 hS').2]
      exact Finset.subset_union_left
    show run σ (ns.map Cmd.N) (insert a S) (step σ (.N a) S v) z = _
    rw [run_preps σ ns (insert a S) (List.nodup_cons.1 hnd).2 hS' hsub', step_N_apply σ ha,
      List.length_cons, pow_succ, mul_assoc, mul_comm (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ ns.length)]
    rfl

/-- **The run of a concatenation in coordinates** (item PATTERNSEM's `run_append`). -/
lemma run_append_apply (σ : Q → Fin 2) (l₁ l₂ : List (Cmd Q)) (S : Finset Q) (v : Reg S)
    (h : liveAfter l₂ (liveAfter l₁ S) ⊆ liveAfter (l₁ ++ l₂) S)
    (z : VQubits {a // a ∈ liveAfter (l₁ ++ l₂) S}) :
    run σ (l₁ ++ l₂) S v z = run σ l₂ (liveAfter l₁ S) (run σ l₁ S v) (res h z) := by
  rw [run_append σ l₁ l₂ S v, castReg_apply (liveAfter_append l₁ l₂ S).symm]
  rfl

/-- **A run reads the outcomes only on the domains of its signals and at its measured qubits**
(item PATTERNSEM's `step_congr`, along the list). -/
lemma run_congr {σ σ' : Q → Fin 2} : ∀ (l : List (Cmd Q)) (S : Finset Q),
    (∀ c ∈ l, ∀ a ∈ c.dom, σ a = σ' a) → (∀ c ∈ l, ∀ i, c.measOf = some i → σ i = σ' i) →
    run σ l S = run σ' l S
  | [], _, _, _ => rfl
  | c :: l, S, hd, hm => by
    show run σ l (nextLive c S) ∘ₗ step σ c S = run σ' l (nextLive c S) ∘ₗ step σ' c S
    rw [run_congr l _ (fun c' h => hd c' (List.mem_cons_of_mem _ h))
        (fun c' h => hm c' (List.mem_cons_of_mem _ h)),
      step_congr c S (hd c List.mem_cons_self) (hm c List.mem_cons_self)]

/-- Preparations read no outcome. -/
lemma run_map_N (σ σ' : Q → Fin 2) (ns : List Q) (S : Finset Q) :
    run σ (ns.map Cmd.N) S = run σ' (ns.map Cmd.N) S :=
  run_congr _ S (fun c hc a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
      simp [Cmd.dom] at ha)
    fun c hc i hi => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
      simp [Cmd.measOf] at hi

end

end QCertBench.PATCOMPOSE
