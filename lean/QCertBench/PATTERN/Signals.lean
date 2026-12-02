import QCertBench.PATTERN.Statement

/-!
# PATTERN: signals (proof of `Signals`)

The value of a signal in normal form `const + ∑_{i ∈ dom} σ i` over `ℤ₂ = Fin 2`: the values of
Figure 1's `0`, `1`, `s_i`, `S + S` (the sum over a symmetric difference is the sum of the two sums,
because `x + x = 0` in `ℤ₂`), dependence on the domain only, the domain as the set of qubits the
value depends on (flipping `σ i` changes the value by `[i ∈ dom]`), and injectivity of `eval`.
-/

namespace QCertBench.PATTERN

open Finset

universe u

namespace Signal

variable {Q : Type u}

lemma fin2_add_self (x : Fin 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma fin2_add_one_ne (x : Fin 2) : x + 1 ≠ x := by
  fin_cases x <;> decide

lemma eval_zero (σ : Q → Fin 2) : (zero : Signal Q).eval σ = 0 := by
  simp [eval, zero]

lemma eval_one (σ : Q → Fin 2) : (one : Signal Q).eval σ = 1 := by
  simp [eval, one]

lemma eval_out (i : Q) (σ : Q → Fin 2) : (out i).eval σ = σ i := by
  simp [eval, out]

/-- Over `ℤ₂`, the sum over a symmetric difference is the sum of the two sums. -/
lemma sum_symmDiff [DecidableEq Q] (A B : Finset Q) (f : Q → Fin 2) :
    ∑ i ∈ symmDiff A B, f i = ∑ i ∈ A, f i + ∑ i ∈ B, f i := by
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h2 : ∑ i ∈ A ∪ B, f i = ∑ i ∈ symmDiff A B, f i + ∑ i ∈ A ∩ B, f i := by
    have hd : Disjoint (symmDiff A B) (A ∩ B) := disjoint_symmDiff_inf A B
    rw [← Finset.sum_union hd]
    congr 1
    exact (symmDiff_sup_inf (a := A) (b := B)).symm
  rw [← h1, h2, add_assoc, fin2_add_self, add_zero]

lemma eval_add [DecidableEq Q] (S T : Signal Q) (σ : Q → Fin 2) :
    (S + T).eval σ = S.eval σ + T.eval σ := by
  show (S.const + T.const) + ∑ i ∈ symmDiff S.dom T.dom, σ i = _
  rw [sum_symmDiff, eval, eval]
  abel

lemma eval_congr (S : Signal Q) {σ σ' : Q → Fin 2} (h : ∀ i ∈ S.dom, σ i = σ' i) :
    S.eval σ = S.eval σ' := by
  simp only [eval]
  rw [Finset.sum_congr rfl h]

/-- Flipping the outcome of `i` changes the value by `1` exactly when `i` is in the domain. -/
lemma eval_update [DecidableEq Q] (S : Signal Q) (σ : Q → Fin 2) (i : Q) :
    S.eval (Function.update σ i (σ i + 1)) = S.eval σ + if i ∈ S.dom then 1 else 0 := by
  simp only [eval]
  have h : ∀ j ∈ S.dom, Function.update σ i (σ i + 1) j = σ j + if j = i then 1 else 0 := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  abel

lemma mem_dom_iff [DecidableEq Q] (S : Signal Q) (i : Q) :
    i ∈ S.dom ↔ ∃ σ : Q → Fin 2, S.eval (Function.update σ i (σ i + 1)) ≠ S.eval σ := by
  constructor
  · intro hi
    refine ⟨fun _ => 0, ?_⟩
    rw [eval_update]
    simp [hi]
  · rintro ⟨σ, hσ⟩
    by_contra hi
    simp [eval_update, hi] at hσ

lemma eval_const (S : Signal Q) : S.eval (fun _ => 0) = S.const := by
  simp [eval]

lemma eval_single [DecidableEq Q] (S : Signal Q) (i : Q) :
    S.eval (fun j => if j = i then 1 else 0) = S.const + if i ∈ S.dom then 1 else 0 := by
  simp only [eval]
  rw [Finset.sum_ite_eq']

/-- A normal form is determined by its values. -/
lemma eval_injective [DecidableEq Q] (S T : Signal Q) (h : S.eval = T.eval) : S = T := by
  have hc : S.const = T.const := by
    rw [← eval_const S, ← eval_const T, h]
  have hd : S.dom = T.dom := by
    ext i
    have hi := congrFun h (fun j => if j = i then 1 else 0)
    rw [eval_single, eval_single, hc] at hi
    have hi' := add_left_cancel hi
    by_cases hS : i ∈ S.dom <;> by_cases hT : i ∈ T.dom <;> simp_all
  cases S
  cases T
  simp_all

end Signal

/-- **The claim `Signals`.** -/
theorem signals : Signals.{u} := by
  intro Q _
  exact ⟨fun σ => ⟨Signal.eval_zero σ, Signal.eval_one σ, fun i => Signal.eval_out i σ⟩,
    Signal.eval_add, fun S _ _ h => Signal.eval_congr S h, Signal.mem_dom_iff,
    Signal.eval_injective⟩

end QCertBench.PATTERN
