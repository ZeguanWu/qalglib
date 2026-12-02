import QCertBench.VTAAPORT.Statement

/-!
# Basic linear algebra for the VTAA model

Inner products and squared norms on `State m W`, unitarity of stages,
gates and circuits, and elementary facts about `weight`.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-- Squared norm `‖v‖²`. -/
def nsq (v : State m W) : ℝ := ∑ i, Complex.normSq (v i)

lemma nsq_nonneg (v : State m W) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

/-- Inner product `⟨x, y⟩ = ∑ conj (x i) * y i`. -/
def ip (x y : State m W) : ℂ := star x ⬝ᵥ y

lemma ip_apply (x y : State m W) : ip x y = ∑ i, star (x i) * y i := rfl

lemma ip_self (v : State m W) : ip v v = (nsq v : ℂ) := by
  simp only [ip_apply, nsq, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def]

lemma ip_mulVec_unitary {M : Matrix (Idx m W) (Idx m W) ℂ}
    (hM : M ∈ unitaryGroup (Idx m W) ℂ) (x y : State m W) :
    ip (M *ᵥ x) (M *ᵥ y) = ip x y := by
  have h : Mᴴ * M = 1 := by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').1 hM
  unfold ip
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

lemma nsq_mulVec_unitary {M : Matrix (Idx m W) (Idx m W) ℂ}
    (hM : M ∈ unitaryGroup (Idx m W) ℂ) (v : State m W) :
    nsq (M *ᵥ v) = nsq v := by
  have := ip_mulVec_unitary hM v v
  rw [ip_self, ip_self] at this
  exact_mod_cast this

lemma nsq_ket0 : nsq (ket0 : State m W) = 1 := by
  unfold nsq ket0
  rw [Finset.sum_eq_single zeroIdx]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ### Unitarity of the stage operators -/

/-- Clock qubits `0, …, j-1` are all `0`. -/
abbrev ctrl (j : Fin m) (c : Fin m → Fin 2) : Prop := ∀ i : Fin m, i < j → c i = 0

/-- Two clock configurations agree away from qubit `j`. -/
abbrev agree (j : Fin m) (c c' : Fin m → Fin 2) : Prop := ∀ i : Fin m, i ≠ j → c i = c' i

/-- Replace the registers `C_j, F, W` of `s` by `a`. -/
def lift (j : Fin m) (s : Idx m W) (a : LocalIdx W) : Idx m W :=
  (Function.update s.1 j a.1, a.2)

lemma stageOp_apply (U : Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : Fin m) (r s : Idx m W) :
    stageOp U j r s =
      if ctrl j s.1 then (if agree j r.1 s.1 then U (r.1 j, r.2) (s.1 j, s.2) else 0)
      else if r = s then 1 else 0 := by
  unfold stageOp; rfl

lemma agree_symm {j : Fin m} {c c' : Fin m → Fin 2} (h : agree j c c') : agree j c' c :=
  fun i hi => (h i hi).symm

lemma agree_trans {j : Fin m} {c c' c'' : Fin m → Fin 2} (h : agree j c c')
    (h' : agree j c' c'') : agree j c c'' :=
  fun i hi => (h i hi).trans (h' i hi)

lemma ctrl_of_agree {j : Fin m} {c c' : Fin m → Fin 2} (h : agree j c c') (hc : ctrl j c') :
    ctrl j c := fun i hi => (h i (ne_of_lt hi)).trans (hc i hi)

lemma agree_lift (j : Fin m) (s : Idx m W) (a : LocalIdx W) : agree j (lift j s a).1 s.1 :=
  fun i hi => by simp [lift, Function.update_of_ne hi]

lemma lift_local {j : Fin m} {r s : Idx m W} (h : agree j r.1 s.1) :
    lift j s (r.1 j, r.2) = r := by
  refine Prod.ext ?_ rfl
  funext i
  show Function.update s.1 j (r.1 j) i = r.1 i
  by_cases hi : i = j
  · rw [hi, Function.update_self]
  · rw [Function.update_of_ne hi]; exact (h i hi).symm

lemma local_lift (j : Fin m) (s : Idx m W) (a : LocalIdx W) :
    ((lift j s a).1 j, (lift j s a).2) = a := by
  obtain ⟨a1, a2⟩ := a; simp [lift]

lemma sum_agree (j : Fin m) (s : Idx m W) (f : Idx m W → ℂ) :
    (∑ r, if agree j r.1 s.1 then f r else 0) = ∑ a : LocalIdx W, f (lift j s a) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun r => (r.1 j, r.2)) (fun a => lift j s a) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_univ _
  · intro a _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact agree_lift j s a
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact lift_local hr
  · intro a _; exact local_lift j s a
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [lift_local hr]

lemma eq_iff_local {j : Fin m} {s s' : Idx m W} (h : agree j s.1 s'.1) :
    s = s' ↔ ((s.1 j, s.2) : LocalIdx W) = (s'.1 j, s'.2) := by
  constructor
  · rintro rfl; rfl
  · intro hl
    calc s = lift j s' (s.1 j, s.2) := (lift_local h).symm
      _ = lift j s' (s'.1 j, s'.2) := by rw [hl]
      _ = s' := lift_local fun i _ => rfl

lemma sum_agree_local (j : Fin m) (s : Idx m W) (g : LocalIdx W → ℂ) :
    (∑ r : Idx m W, if agree j r.1 s.1 then g (r.1 j, r.2) else 0) = ∑ a, g a :=
  (sum_agree j s (fun r => g (r.1 j, r.2))).trans
    (Finset.sum_congr rfl fun a _ => by rw [local_lift])

theorem stageOp_mem_unitary {U : Matrix (LocalIdx W) (LocalIdx W) ℂ}
    (hU : U ∈ unitaryGroup (LocalIdx W) ℂ) (j : Fin m) :
    stageOp U j ∈ unitaryGroup (Idx m W) ℂ := by
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').1 hU
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext s s'
  simp only [mul_apply, conjTranspose_apply, stageOp_apply, one_apply]
  by_cases hs : ctrl j s.1 <;> by_cases hs' : ctrl j s'.1
  · simp only [ite_eq_left hs, ite_eq_left hs']
    by_cases hag : agree j s.1 s'.1
    · have key : ∀ r : Idx m W,
          star (if agree j r.1 s.1 then U (r.1 j, r.2) (s.1 j, s.2) else 0) *
            (if agree j r.1 s'.1 then U (r.1 j, r.2) (s'.1 j, s'.2) else 0) =
          if agree j r.1 s.1 then
            star (U (r.1 j, r.2) (s.1 j, s.2)) * U (r.1 j, r.2) (s'.1 j, s'.2) else 0 := by
        intro r
        by_cases hr : agree j r.1 s.1
        · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left (agree_trans hr hag)]
        · rw [ite_eq_right hr, ite_eq_right hr, star_zero, zero_mul]
      have hsum := congrFun (congrFun hUU (s.1 j, s.2)) (s'.1 j, s'.2)
      simp only [mul_apply, conjTranspose_apply, one_apply] at hsum
      refine (Finset.sum_congr rfl fun r _ => key r).trans
        ((sum_agree_local j s (fun a => star (U a (s.1 j, s.2)) * U a (s'.1 j, s'.2))).trans ?_)
      rw [hsum]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((eq_iff_local hag).2 h1) h2
      · exact absurd ((eq_iff_local hag).1 h2) h1
      · rfl
    · have hne : s ≠ s' := by rintro rfl; exact hag fun i _ => rfl
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : agree j r.1 s.1
      · rw [ite_eq_right (fun h => hag (agree_trans (agree_symm hr) h)), mul_zero]
      · rw [ite_eq_right hr, star_zero, zero_mul]
  · simp only [ite_eq_left hs, ite_eq_right hs']
    have hne : s ≠ s' := by rintro rfl; exact hs' hs
    rw [ite_eq_right hne, Finset.sum_eq_single s']
    · rw [ite_eq_right (fun h => hs' (ctrl_of_agree h hs)), star_zero, zero_mul]
    · intro b _ hb; rw [ite_eq_right hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ite_eq_right hs, ite_eq_left hs']
    have hne : s ≠ s' := by rintro rfl; exact hs hs'
    rw [ite_eq_right hne, Finset.sum_eq_single s]
    · rw [ite_eq_right (fun h => hs (ctrl_of_agree h hs')), mul_zero]
    · intro b _ hb; rw [ite_eq_right hb, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ite_eq_right hs, ite_eq_right hs']
    rw [Finset.sum_eq_single s]
    · by_cases h : s = s' <;> simp [h]
    · intro b _ hb; rw [ite_eq_right hb, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Gates and circuits are unitary -/

/-- Oracles given as plain matrices that are unitary. -/
def Unitaries (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) : Prop :=
  ∀ j, U j ∈ unitaryGroup (LocalIdx W) ℂ

lemma conjTranspose_mem_unitary {M : Matrix (Idx m W) (Idx m W) ℂ}
    (hM : M ∈ unitaryGroup (Idx m W) ℂ) : Mᴴ ∈ unitaryGroup (Idx m W) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
  have := (mem_unitaryGroup_iff).1 hM
  rwa [star_eq_conjTranspose] at this

lemma Gate.toMatrix_mem_unitary {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ}
    (hU : Unitaries U) (g : Gate m W) : g.toMatrix U ∈ unitaryGroup (Idx m W) ℂ := by
  cases g with
  | query j => exact stageOp_mem_unitary (hU j) j
  | queryInv j => exact conjTranspose_mem_unitary (stageOp_mem_unitary (hU j) j)
  | free V => exact V.2

lemma Circuit.toMatrix_mem_unitary {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ}
    (hU : Unitaries U) : ∀ c : Circuit m W, c.toMatrix U ∈ unitaryGroup (Idx m W) ℂ
  | [] => Submonoid.one_mem _
  | g :: c => Submonoid.mul_mem _ (Circuit.toMatrix_mem_unitary hU c) (g.toMatrix_mem_unitary hU)

lemma Circuit.toMatrix_nil (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) :
    Circuit.toMatrix U ([] : Circuit m W) = 1 := rfl

lemma Circuit.toMatrix_cons (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (g : Gate m W)
    (c : Circuit m W) : Circuit.toMatrix U (g :: c) = Circuit.toMatrix U c * g.toMatrix U := rfl

lemma Circuit.toMatrix_append (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) :
    ∀ c d : Circuit m W, Circuit.toMatrix U (c ++ d) = Circuit.toMatrix U d * Circuit.toMatrix U c
  | [], d => by simp [Circuit.toMatrix]
  | g :: c, d => by
    simp only [List.cons_append, Circuit.toMatrix_cons, Circuit.toMatrix_append U c d, Matrix.mul_assoc]

lemma Circuit.cost_nil (t : Fin m → ℕ) : Circuit.cost t ([] : Circuit m W) = 0 := rfl

lemma Circuit.cost_cons (t : Fin m → ℕ) (g : Gate m W) (c : Circuit m W) :
    Circuit.cost t (g :: c) = g.cost t + Circuit.cost t c := by
  simp [Circuit.cost]

lemma Circuit.cost_append (t : Fin m → ℕ) (c d : Circuit m W) :
    Circuit.cost t (c ++ d) = Circuit.cost t c + Circuit.cost t d := by
  simp [Circuit.cost]

/-- The state prepared by a circuit. -/
def Circuit.run (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (c : Circuit m W) :
    State m W := c.toMatrix U *ᵥ ket0

lemma Circuit.nsq_run {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (c : Circuit m W) : nsq (c.run U) = 1 := by
  rw [Circuit.run, nsq_mulVec_unitary (c.toMatrix_mem_unitary hU), nsq_ket0]

/-! ### Weights and coordinate projections -/

/-- Coordinate projection onto the labels in `S`. -/
def proj (S : Set (Idx m W)) (v : State m W) : State m W := fun i => if i ∈ S then v i else 0

lemma weight_eq_nsq_proj (S : Set (Idx m W)) (v : State m W) : weight S v = nsq (proj S v) := by
  unfold weight nsq proj
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma weight_nonneg (S : Set (Idx m W)) (v : State m W) : 0 ≤ weight S v := by
  rw [weight_eq_nsq_proj]; exact nsq_nonneg _

lemma weight_add_compl (S : Set (Idx m W)) (v : State m W) :
    weight S v + weight Sᶜ v = nsq v := by
  unfold weight nsq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h]

lemma weight_le_nsq (S : Set (Idx m W)) (v : State m W) : weight S v ≤ nsq v := by
  have := weight_add_compl S v
  have := weight_nonneg Sᶜ v
  linarith

lemma weight_univ (v : State m W) : weight Set.univ v = nsq v := by
  simp [weight, nsq]

lemma weight_mono {S T : Set (Idx m W)} (h : S ⊆ T) (v : State m W) : weight S v ≤ weight T v := by
  unfold weight
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hS : i ∈ S
  · simp [hS, h hS]
  · simp only [hS, ite_false]; split_ifs <;> simp [Complex.normSq_nonneg]

lemma weight_run_le_one {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (S : Set (Idx m W)) (c : Circuit m W) : weight S (c.run U) ≤ 1 := by
  have := weight_le_nsq S (c.run U)
  rwa [Circuit.nsq_run hU] at this

lemma proj_proj (S : Set (Idx m W)) (v : State m W) : proj S (proj S v) = proj S v := by
  funext i; unfold proj; split_ifs <;> rfl

lemma proj_add (S : Set (Idx m W)) (v : State m W) : proj S v + proj Sᶜ v = v := by
  funext i; unfold proj; by_cases h : i ∈ S <;> simp [h]

lemma proj_smul (S : Set (Idx m W)) (c : ℂ) (v : State m W) : proj S (c • v) = c • proj S v := by
  funext i; unfold proj; by_cases h : i ∈ S <;> simp [h]

lemma proj_inter (S T : Set (Idx m W)) (v : State m W) : proj S (proj T v) = proj (S ∩ T) v := by
  funext i; unfold proj; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

lemma ip_proj_left (S : Set (Idx m W)) (x y : State m W) : ip (proj S x) y = ip (proj S x) (proj S y) := by
  unfold ip proj
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma ip_proj_compl (S : Set (Idx m W)) (x y : State m W) : ip (proj S x) (proj Sᶜ y) = 0 := by
  unfold ip proj
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h]

end

end QCertBench.VTAAPORT
