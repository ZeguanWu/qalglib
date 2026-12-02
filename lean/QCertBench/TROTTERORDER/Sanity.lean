import QCertBench.TROTTERORDER.Statement
import QCertBench.TROTTER.ExpPath
import QCertBench.TORDERED.Main

/-!
# TROTTERORDER: sanity checks

* `theorem9_hyps`: the hypotheses of Theorem 9 hold together for every operator `H` on every
  `ι`: `𝒮(t) = e^{tH}` and `𝒯 = ℰ = ℳ = 0` satisfy (36), all four smooth. So the statement is not
  vacuous for any `H` or `p`.
* `oneFactor`: for one stage with one summand and coefficient `1`, the product formula is exactly
  `e^{tH₁}`, and the definitions (32)–(34) give `𝒯 = ℰ = ℳ = 0`.
* `noStage`: for `Υ = 0` the product formula is `I`, and (32)–(33) give `𝒯 = ℰ = −H`.
-/

namespace QCertBench.TROTTERORDER.Sanity

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff
open QCertBench.TROTTER (productFormula IsOrder)
open QCertBench.TORDERED (texp)

/-- `e^{−sX} X e^{sX} = X`. -/
theorem exp_conj_self {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (s : ℝ) :
    NormedSpace.exp ((-s) • X) * X * NormedSpace.exp (s • X) = X := by
  have hc : Commute X (NormedSpace.exp (s • X)) :=
    ((Commute.refl X).smul_right s).exp_right
  rw [mul_assoc, hc.eq, ← mul_assoc, ← Matrix.exp_add_of_commute _ _
    (((Commute.refl X).smul_left (-s)).smul_right s), neg_smul, neg_add_cancel,
    NormedSpace.exp_zero, one_mul]

/-- **The hypotheses of Theorem 9 hold together** for every `H`: `𝒮(t) = e^{tH}`,
`𝒯 = ℰ = ℳ = 0`. -/
theorem theorem9_hyps (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    let S : ℝ → Matrix ι ι ℂ := fun t => NormedSpace.exp (t • H)
    let Z : ℝ → Matrix ι ι ℂ := 0
    ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ Z ∧
    (∀ t : ℝ, S t = NormedSpace.exp (t • H) +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • H) * S τ * Z τ) ∧
    (∀ t : ℝ, S t = texp (fun τ => H + Z τ) 0 t) ∧
    (∀ t : ℝ, S t = NormedSpace.exp (t • H) * (1 + Z t)) := by
  intro S Z
  refine ⟨TROTTER.contDiff_expPath H, contDiff_const, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp [S, Z]
  · have h := (TORDERED.statement ι).2.1 H 0 t
    have hf : (fun τ : ℝ => H + Z τ) = fun _ => H := by funext τ; simp [Z]
    rw [hf, h, sub_zero]
  · simp [S, Z]

/-- **One exact factor**: for `Υ = Γ = 1`, `a = 1`, `π = id`, the product formula is `e^{tH₁}`
and `𝒯 = ℰ = ℳ = 0`. -/
theorem oneFactor (ι : Type) [Fintype ι] [DecidableEq ι] (H₁ : Matrix ι ι ℂ) :
    let a : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    let π : Fin 1 → Equiv.Perm (Fin 1) := fun _ => 1
    let H : Fin 1 → Matrix ι ι ℂ := fun _ => H₁
    (∀ t : ℝ, productFormula a π H t = NormedSpace.exp (t • H₁)) ∧
    errT a π H = 0 ∧ errE a π H = 0 ∧ errM a π H = 0 := by
  intro a π H
  have hpairs : lexPairs 1 1 = [(0, 0)] := rfl
  have hfilt1 : ∀ p : Fin 1 × Fin 1,
      (([(0, 0)] : List (Fin 1 × Fin 1)).filter fun q => LexLt q p) = [] := by
    intro p
    have hp : p = (0, 0) := Subsingleton.elim _ _
    subst hp
    simp [LexLt]
  have hfilt2 : ∀ p : Fin 1 × Fin 1,
      (([(0, 0)] : List (Fin 1 × Fin 1)).filter fun q => LexLt p q) = [] := by
    intro p
    have hp : p = (0, 0) := Subsingleton.elim _ _
    subst hp
    simp [LexLt]
  have hsum : ∀ X : Matrix ι ι ℂ, (∑ _p : Fin 1 × Fin 1, X) = X := fun X => by simp
  have hE : errE a π H = 0 := by
    funext τ
    simp only [errE, hpairs, hfilt2, List.map_nil, List.reverse_nil, List.prod_nil, one_mul,
      mul_one, Fintype.sum_unique, generator, a, π, H, one_smul, hsum, sub_self, Pi.zero_apply]
  refine ⟨fun t => ?_, ?_, hE, ?_⟩
  · simp [productFormula, a, π, H]
  · funext τ
    simp only [errT, hpairs, hfilt1, List.map_nil, List.reverse_nil, List.prod_nil, one_mul,
      mul_one, Fintype.sum_unique, generator, a, π, H, one_smul, hsum, List.map_cons,
      List.reverse_cons, List.nil_append, List.prod_cons, factorExp, Pi.zero_apply]
    rw [exp_conj_self, sub_self]
  · funext t
    have hf : (fun τ : ℝ => NormedSpace.exp ((-τ) • ∑ γ, H γ) * errE a π H τ *
        NormedSpace.exp (τ • ∑ γ, H γ)) = fun _ => 0 := by
      funext τ; simp [hE]
    have h := (TORDERED.statement ι).2.1 (0 : Matrix ι ι ℂ) 0 t
    simp only [errM, hf, Pi.zero_apply]
    rw [h]
    simp

/-- **No stage**: for `Υ = 0` the product formula is `I`, and `𝒯 = ℰ = −H`. -/
theorem noStage (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (a : Fin 0 → Fin Γ → ℝ)
    (π : Fin 0 → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ) :
    (∀ t : ℝ, productFormula a π H t = 1) ∧
    errT a π H = (fun _ => -∑ γ, H γ) ∧ errE a π H = (fun _ => -∑ γ, H γ) := by
  have hpairs : lexPairs 0 Γ = [] := rfl
  refine ⟨fun t => by simp [productFormula], ?_, ?_⟩
  · funext τ; simp [errT, hpairs]
  · funext τ; simp [errE]

end QCertBench.TROTTERORDER.Sanity
