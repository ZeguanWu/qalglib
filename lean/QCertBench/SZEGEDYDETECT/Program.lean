import QCertBench.SZEGEDYDETECT.Average
import QCertBench.AA.Basic
import QCertBench.CIRCUIT.Gates
import QCertBench.CIRCUIT.Measure
import QCertBench.BACKTRACK.Basic

/-!
# SZEGEDYDETECT: the run of FindMarked, its output probabilities and its walk steps

* `finalState`: Sze04 (11)–(14) for the program `findMarked` of the query model.
* `walkSteps`: the program calls the box `K` times, each controlled.
* `runProb_true`, `runProb_false`: the output probabilities of one run, in terms of
  `α = (u + ν^K u)/2` and `β = (u − ν^K u)/2`.
-/

namespace QCertBench.SZEGEDYDETECT

open scoped InnerProductSpace
open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.BACKTRACK (encode)

noncomputable section

universe u

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## The walk steps -/

theorem walkSteps : WalkSteps := by
  intro q K
  constructor
  · simp [Program.queries, Circuit.count, findMarked, hControl, ctrlStep, List.countP_append,
      List.countP_replicate]
  · simp [Program.calls, Circuit.count, findMarked, hControl, ctrlStep, List.countP_append,
      List.countP_replicate, BoxSym.call]

/-! ## The run -/

section Run

variable {q : ℕ}

lemma tensor_add_right (w : State 1) (v v' : State q) :
    tensor w (v + v') = tensor w v + tensor w v' := by
  ext z
  simp [tensor_apply, mul_add]

lemma tensor_sub_right (w : State 1) (v v' : State q) :
    tensor w (v - v') = tensor w v - tensor w v' := by
  ext z
  simp [tensor_apply, mul_sub]

lemma tensor_sub_left (w w' : State 1) (v : State q) :
    tensor (w - w') v = tensor w v - tensor w' v := by
  ext z
  simp [tensor_apply, sub_mul]

lemma act_hControl (U : Op q) (w : State 1) (v : State q) :
    act ((hControl q).eval (interp (fun _ : Unit => U))) (tensor w v) =
      tensor (act Gate.H.mat w) v := by
  show act (embed (Fin.castAddEmb q) Gate.H.mat) (tensor w v) = _
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, ContinuousLinearMap.one_apply]

lemma act_steps (U : Op q) (K : ℕ) (a : Fin 2) (v : State q) :
    act (Program.eval (fun _ : Unit => U) (List.replicate K (ctrlStep q) : DetectProgram q))
        (tensor (ket ![a]) v) = tensor (ket ![a]) (act ((U ^ (a : ℕ)) ^ K) v) := by
  induction K generalizing v with
  | zero => simp [Program.eval, act_one]
  | succ K ih =>
    rw [List.replicate_succ, AA.Program.eval_cons, act_mul, ContinuousLinearMap.mul_apply]
    have h1 : act ((ctrlStep q).eval (interp (fun _ : Unit => U))) (tensor (ket ![a]) v) =
        tensor (ket ![a]) (act (U ^ (a : ℕ)) v) := by
      show act (embed (Function.Embedding.refl _) (controlled U)) _ = _
      rw [embed_refl, act_controlled_tensor]
    rw [h1, ih, ← ContinuousLinearMap.mul_apply, ← act_mul, ← pow_succ]

lemma H_ket0 : act Gate.H.mat (ket ![0]) =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1]) := by
  rw [gate_actions.1 0]
  simp

lemma H_ket1 : act Gate.H.mat (ket ![1]) =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] - ket ![1]) := by
  rw [gate_actions.1 1]
  simp [sub_eq_add_neg]

lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma encode_sub (enc : X × X ↪ Qubits q) (v w : EuclideanSpace ℂ (X × X)) :
    encode enc (v - w) = encode enc v - encode enc w := by
  rw [sub_eq_add_neg, BACKTRACK.encode_add, ← neg_one_smul ℂ w, BACKTRACK.encode_smul]
  module

/-- **Sze04 (11)–(14).** -/
theorem finalState : FinalState.{u} := by
  intro X _ _ P G q enc U hU v K
  have hUK : ∀ k (x : EuclideanSpace ℂ (X × X)),
      act (U ^ k) (encode enc x) = encode enc ((nu P G ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; simp [act_one]
    | succ k ih =>
      intro x
      rw [pow_succ, act_mul, ContinuousLinearMap.mul_apply, hU.2, ih, pow_succ]
      rfl
  simp only [Program.run, findMarked, AA.Program.eval_append, AA.Program.eval_cons,
    AA.Program.eval_nil, one_mul, act_mul, ContinuousLinearMap.mul_apply]
  rw [act_hControl, H_ket0, tensor_smul_left, tensor_add_left, map_smul, map_add, act_steps,
    act_steps, map_smul, map_add, act_hControl, act_hControl]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_pow, act_one, ContinuousLinearMap.one_apply,
    Fin.val_one, pow_one]
  rw [hUK, H_ket0, H_ket1, tensor_smul_left, tensor_smul_left, tensor_add_left, tensor_sub_left,
    BACKTRACK.encode_smul, BACKTRACK.encode_smul, BACKTRACK.encode_add, encode_sub,
    tensor_smul_right, tensor_smul_right, tensor_add_right, tensor_sub_right]
  have hr2 := inv_sqrt2_sq
  linear_combination (norm := module) hr2 •
    (tensor (ket ![0]) (encode enc v) + tensor (ket ![1]) (encode enc v) +
      tensor (ket ![0]) (encode enc ((nu P G ^ K) v)) -
      tensor (ket ![1]) (encode enc ((nu P G ^ K) v)))

end Run

/-! ## The output probabilities -/

section Output

variable {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ}

lemma prob_refl {n : ℕ} (ψ : State n) (a : Qubits n) :
    prob (measProj (Function.Embedding.refl (Fin n))) ψ a = ‖ψ a‖ ^ 2 := by
  have hc : ∀ x : Qubits n, x ∘ ⇑(Function.Embedding.refl (Fin n)) = x := fun x => rfl
  rw [prob, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
  · rw [measProj_apply, hc, if_pos rfl]
  · intro x _ hx; rw [measProj_apply, hc, if_neg hx]; simp
  · simp

lemma encode_apply_enc (enc : X × X ↪ Qubits q) (α : EuclideanSpace ℂ (X × X)) (x : X × X) :
    encode enc α (enc x) = α x := by
  simp only [encode, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply, enc.injective.eq_iff]
  simp

lemma encode_apply_of_not_mem (enc : X × X ↪ Qubits q) (α : EuclideanSpace ℂ (X × X))
    {y : Qubits q} (hy : ∀ x, enc x ≠ y) : encode enc α y = 0 := by
  simp only [encode, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm (hy x)]

/-- A sum over the codes of a function of the encoded vector is a sum over `X × X`. -/
lemma sum_encode (enc : X × X ↪ Qubits q) (α : EuclideanSpace ℂ (X × X)) (g : Qubits q → ℝ) :
    ∑ y, g y * ‖encode enc α y‖ ^ 2 = ∑ x, g (enc x) * ‖α x‖ ^ 2 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map enc)), Finset.sum_map]
  · exact Finset.sum_congr rfl fun x _ => by rw [encode_apply_enc]
  · intro y _ hy
    have : ∀ x, enc x ≠ y := fun x hx => hy (Finset.mem_map.2 ⟨x, Finset.mem_univ _, hx⟩)
    rw [encode_apply_of_not_mem enc α this, norm_zero]
    ring

/-- A sum over the labels `|b⟩|y⟩` of `1 + q` qubits. -/
lemma sum_labels (F : Fin 2 → Qubits q → ℝ) :
    ∑ a : Qubits (1 + q), F (controlBit a) (walkLabel a) = ∑ y, F 0 y + ∑ y, F 1 y := by
  rw [← (Fin.appendEquiv 1 q).sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ (b : Qubits 1) (y : Qubits q),
      controlBit (Fin.appendEquiv 1 q (b, y)) = b 0 ∧ walkLabel (Fin.appendEquiv 1 q (b, y)) = y := by
    intro b y
    constructor
    · simp [controlBit, Fin.appendEquiv_apply]
    · funext k
      simp [walkLabel, Fin.appendEquiv_apply]
  simp_rw [h1]
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  simp

lemma tensor_apply_label (Eα Eβ : State q) (a : Qubits (1 + q)) :
    (tensor (ket ![0]) Eα + tensor (ket ![1]) Eβ) a =
      if controlBit a = 0 then Eα (walkLabel a) else Eβ (walkLabel a) := by
  rw [PiLp.add_apply, tensor_apply, tensor_apply, ket_apply, ket_apply]
  have h0 : ((fun i : Fin 1 => a (Fin.castAdd q i)) = ![0]) ↔ controlBit a = 0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; fin_cases i; exact h
  have h1 : ((fun i : Fin 1 => a (Fin.castAdd q i)) = ![1]) ↔ controlBit a = 1 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; fin_cases i; exact h
  simp only [h0, h1]
  by_cases hb : controlBit a = 0
  · have : ¬ controlBit a = 1 := by rw [hb]; decide
    simp [hb, this]
    rfl
  · have : controlBit a = 1 := by
      rcases Fin.exists_fin_two.1 ⟨controlBit a, rfl⟩ with h | h
      · exact absurd h hb
      · exact h
    simp [hb, this]
    rfl

/-- **One run's output probabilities**, with `α = (u + ν^K u)/2` and `β = (u − ν^K u)/2`:
output 1 has probability `‖β‖² + ∑_{x.1 ∈ G} |α_x|²`, output 0 has `∑_{x.1 ∉ G} |α_x|²`. -/
theorem runProb_eq {P : Matrix X X ℝ} {G : Finset X} (enc : X × X ↪ Qubits q) {U : Op q}
    (hU : IsWalkBox P G enc U) (v : EuclideanSpace ℂ (X × X)) (K : ℕ) :
    runProb K enc G U v true =
        ∑ x, ‖((1 / 2 : ℂ) • (v - (nu P G ^ K) v)) x‖ ^ 2 +
          ∑ x, (if x.1 ∈ G then 1 else 0) * ‖((1 / 2 : ℂ) • (v + (nu P G ^ K) v)) x‖ ^ 2 ∧
      runProb K enc G U v false =
        ∑ x, (if x.1 ∈ G then 0 else 1) * ‖((1 / 2 : ℂ) • (v + (nu P G ^ K) v)) x‖ ^ 2 := by
  set α := (1 / 2 : ℂ) • (v + (nu P G ^ K) v)
  set β := (1 / 2 : ℂ) • (v - (nu P G ^ K) v)
  have hrun := finalState X P G q enc U hU v K
  let F : Bool → Fin 2 → Qubits q → ℝ := fun o b y =>
    if decide (b = 1 ∨ ∃ x : X × X, enc x = y ∧ x.1 ∈ G) = o then
      ‖(if b = 0 then encode enc α y else encode enc β y)‖ ^ 2 else 0
  have hF : ∀ o, runProb K enc G U v o = ∑ a : Qubits (1 + q), F o (controlBit a) (walkLabel a) := by
    intro o
    rw [runProb, hrun]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [prob_refl, tensor_apply_label]
    rfl
  have hmem : ∀ x : X × X, (∃ x' : X × X, enc x' = enc x ∧ x'.1 ∈ G) ↔ x.1 ∈ G := fun x =>
    ⟨fun ⟨x', h1, h2⟩ => by rw [enc.injective h1] at h2; exact h2, fun h => ⟨x, rfl, h⟩⟩
  constructor
  · rw [hF, sum_labels (F true)]
    have e0 : ∑ y, F true 0 y = ∑ x, (if x.1 ∈ G then 1 else 0) * ‖α x‖ ^ 2 := by
      have h2 := sum_encode enc α (fun y => if ∃ x : X × X, enc x = y ∧ x.1 ∈ G then 1 else 0)
      simp only [hmem] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      show (if decide ((0 : Fin 2) = 1 ∨ ∃ x : X × X, enc x = y ∧ x.1 ∈ G) = true then
          ‖(if (0 : Fin 2) = 0 then encode enc α y else encode enc β y)‖ ^ 2 else 0) =
        (if ∃ x : X × X, enc x = y ∧ x.1 ∈ G then 1 else 0) * ‖encode enc α y‖ ^ 2
      rw [if_pos (rfl : (0 : Fin 2) = 0)]
      by_cases hE : ∃ x : X × X, enc x = y ∧ x.1 ∈ G
      · rw [if_pos (decide_eq_true (Or.inr hE)), if_pos hE]; ring
      · rw [if_neg (fun h => (of_decide_eq_true h).elim (by decide) hE), if_neg hE]; ring
    have e1 : ∑ y, F true 1 y = ∑ x, ‖β x‖ ^ 2 := by
      have := sum_encode enc β (fun _ => 1)
      simp only [one_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [F]
    rw [e0, e1, add_comm]
  · rw [hF, sum_labels (F false)]
    have e0 : ∑ y, F false 0 y = ∑ x, (if x.1 ∈ G then 0 else 1) * ‖α x‖ ^ 2 := by
      have h2 := sum_encode enc α (fun y => if ∃ x : X × X, enc x = y ∧ x.1 ∈ G then 0 else 1)
      simp only [hmem] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      show (if decide ((0 : Fin 2) = 1 ∨ ∃ x : X × X, enc x = y ∧ x.1 ∈ G) = false then
          ‖(if (0 : Fin 2) = 0 then encode enc α y else encode enc β y)‖ ^ 2 else 0) =
        (if ∃ x : X × X, enc x = y ∧ x.1 ∈ G then 0 else 1) * ‖encode enc α y‖ ^ 2
      rw [if_pos (rfl : (0 : Fin 2) = 0)]
      by_cases hE : ∃ x : X × X, enc x = y ∧ x.1 ∈ G
      · rw [if_neg (fun h => absurd (Or.inr hE) (of_decide_eq_false h)), if_pos hE]; ring
      · rw [if_pos (decide_eq_false (fun h => h.elim (by decide) hE)), if_neg hE]; ring
    have e1 : ∑ y, F false 1 y = 0 :=
      Finset.sum_eq_zero fun y _ => by simp [F]
    rw [e0, e1, add_zero]

end Output

end

end QCertBench.SZEGEDYDETECT
