import QAlgLib.EXACTAMP.Statement
import QAlgLib.QSPREAL.Sanity

/-!
# EXACTAMP: sanity checks

The hypotheses of each claim hold together, over the whole parameter range of the source, and the
definitions mean what their docstrings say. These theorems are not part of the statement.

* Lemma A.1: `p₀ = x^Q` meets the hypotheses for every `Q` (`lemmaA1_hyps`).
* Lemma V.2: for every `0 < c ≤ 1`, the reflection `R(c)` on `ℂ²`, the isometry `z ↦ z e₀` and
  `V = 1` have clean block exactly `cV` (`lemmaV2_hyps`), so the hypotheses hold for every
  `0 ≤ δ < c/2`. Without amplification the conclusion fails there for `c < 1` (`exW_not_exact`).
* Lemma V.3: for every `M` there is an alternating sequence with `M` rotations (`lemmaV3_hyps`).
* `signalRot n a φ` multiplies `|x⟩|0^a⟩` by `e^{iφ}` and every other basis state by `e^{−iφ}`
  (`signalRot_eq`).
-/

namespace QAlgLib.EXACTAMP

open Polynomial Matrix QAlgLib.CIRCUIT
open QAlgLib.QSPCHAR (HasParity)
open scoped InnerProductSpace

noncomputable section

/-! ### Lemma A.1 -/

/-- Lemma A.1's hypotheses hold together for every `Q`: `p₀ = x^Q`. -/
theorem lemmaA1_hyps (Q : ℕ) :
    ∃ p₀ : ℝ[X], p₀.natDegree = Q ∧ HasParity p₀ (Q : ℤ) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p₀.eval x| ≤ 1 := by
  refine ⟨X ^ Q, natDegree_X_pow Q, ?_, fun x hx => ?_⟩
  · rcases Nat.even_or_odd Q with h | h
    · refine Or.inl ⟨by exact_mod_cast h, fun n hn => ?_⟩
      rw [coeff_X_pow, ite_eq_right]
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hn) h
    · refine Or.inr ⟨by exact_mod_cast h, fun n hn => ?_⟩
      rw [coeff_X_pow, ite_eq_right]
      rintro rfl
      exact (Nat.not_even_iff_odd.2 h) hn
  · rw [eval_pow, eval_X, abs_pow]
    exact pow_le_one₀ (abs_nonneg x) (abs_le.2 hx)

/-! ### Lemma V.2 -/

/-- The unit vector `e₀` of `ℂ²`. -/
def e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- The isometry `z ↦ z e₀`. -/
def exJ : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ContinuousLinearMap.toSpanSingleton ℂ e0

/-- GSLW's reflection `R(c)` as an operator on `ℂ²`. -/
def exW (c : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (QSPREAL.R c)

lemma exW_apply_zero (c : ℝ) : (exW c e0) 0 = (c : ℂ) := by
  simp [exW, e0, QSPREAL.R, Matrix.mulVec, dotProduct, PiLp.single_apply]

/-- Lemma V.2's hypotheses hold together for every `0 < c ≤ 1` and every `δ ≥ 0`, with `V = 1`. -/
theorem lemmaV2_hyps {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) :
    exW c ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      ContinuousLinearMap.adjoint exJ ∘L exJ = 1 ∧ (1 : ℂ →L[ℂ] ℂ) ∈ unitary (ℂ →L[ℂ] ℂ) ∧
      ∀ δ : ℝ, 0 ≤ δ →
        ‖ContinuousLinearMap.adjoint exJ ∘L exW c ∘L exJ - (c : ℂ) • (1 : ℂ →L[ℂ] ℂ)‖ ≤ δ := by
  have hc : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, h1⟩
  refine ⟨?_, ?_, one_mem _, fun δ hδ => ?_⟩
  · have hR : QSPREAL.R c ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Unitary.mem_iff, star_eq_conjTranspose, QSPREAL.R_conjTranspose]
      exact ⟨QSPREAL.R_mul_self hc, QSPREAL.R_mul_self hc⟩
    exact Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) hR
  · ext
    simp only [exJ, ContinuousLinearMap.adjoint_toSpanSingleton, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply, one_apply_eq_self]
    simp [e0]
  · have h : ContinuousLinearMap.adjoint exJ ∘L exW c ∘L exJ = (c : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
      ext
      have := exW_apply_zero c
      simp only [exJ, ContinuousLinearMap.adjoint_toSpanSingleton, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply,
        _root_.smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
      rw [← this, e0, EuclideanSpace.inner_single_left]
      simp
    rw [h, sub_self, norm_zero]
    exact hδ

/-- Without amplification the conclusion of Lemma V.2 at `δ = 0` fails in this example for `c < 1`:
`𝒲` itself does not implement `V`. -/
theorem exW_not_exact {c : ℝ} (h1 : c < 1) : exW c ∘L exJ ≠ exJ ∘L (1 : ℂ →L[ℂ] ℂ) := by
  intro h
  have h2 := congrArg (fun f : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) => (f 1) 0) h
  have h3 : (c : ℂ) = 1 := by
    have := exW_apply_zero c
    simp only [exJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, one_apply_eq_self] at h2
    rw [this] at h2
    simpa [e0] using h2
  exact h1.ne (by exact_mod_cast h3)

/-! ### Lemma V.3 -/

/-- `𝒲` and `𝒲†` exchanged. -/
def Letter.swap : Letter → Letter
  | .W => .Wdag
  | .Wdag => .W
  | .rot φ => .rot φ

/-- An alternating sequence with `M` rotations of angle `0`, whose first call is `x`. -/
def altWord : ℕ → Letter → List Letter
  | 0, _ => []
  | M + 1, x => .rot 0 :: x :: altWord M x.swap

/-- For every `M` there is an alternating sequence with `M` signal rotations. -/
theorem lemmaV3_hyps (M : ℕ) : ∃ w : List Letter, IsAlternating w ∧ (angles w).length = M := by
  have key : ∀ (M : ℕ) (x : Letter), x.isCall = true →
      (altWord M x).IsChain (fun x y => x.isCall ≠ y.isCall) ∧
      (x :: altWord M x.swap).IsChain (fun x y => x.isCall ≠ y.isCall) ∧
      (calls (altWord M x)).IsChain (· ≠ ·) ∧ (x :: calls (altWord M x.swap)).IsChain (· ≠ ·) ∧
      (angles (altWord M x)).length = M := by
    intro M
    induction M with
    | zero => intro x _; simp [altWord, calls, angles]
    | succ M ih =>
      intro x hx
      have hs : x.swap.isCall = true := by
        cases x <;> first | rfl | exact absurd hx Bool.false_ne_true
      have hne : x ≠ x.swap := by
        cases x <;> first | exact absurd hx Bool.false_ne_true | simp [Letter.swap]
      have hn : x.angle? = none := by
        cases x <;> first | rfl | exact absurd hx Bool.false_ne_true
      have hr : (Letter.rot 0).isCall = false := rfl
      have hc : ∀ y : Letter, y.isCall = true →
          calls (altWord (M + 1) y) = y :: calls (altWord M y.swap) := fun y hy => by
        rw [calls, altWord, List.filter_cons_of_neg (by simp [hr]), List.filter_cons_of_pos hy,
          calls]
      obtain ⟨-, h2, -, h4, -⟩ := ih x hx
      obtain ⟨-, h2', -, h4', h5⟩ := ih x.swap hs
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.2 ⟨by rw [hr, hx]; decide, h2⟩
      · refine List.isChain_cons_cons.2 ⟨by rw [hr, hx]; decide, ?_⟩
        exact List.isChain_cons_cons.2 ⟨by rw [hr, hs]; decide, h2'⟩
      · rw [hc x hx]
        exact h4
      · rw [hc x.swap hs]
        exact List.isChain_cons_cons.2 ⟨hne, h4'⟩
      · rw [angles, altWord,
          List.filterMap_cons_some (f := Letter.angle?) (a := .rot 0) (b := (0 : ℝ)) rfl,
          List.filterMap_cons_none hn, List.length_cons]
        exact congrArg (· + 1) h5
  obtain ⟨h1, -, h3, -, h5⟩ := key M .W rfl
  exact ⟨altWord M .W, ⟨h1, h3⟩, h5⟩

/-- **The signal rotation is the diagonal gate it should be**: it multiplies `|z⟩` by `e^{iφ}` if
the `a` signal ancillas of `z` are all zero, and by `e^{−iφ}` otherwise. -/
theorem signalRot_eq (n a : ℕ) (φ : ℝ) :
    signalRot n a φ = Matrix.diagonal fun z : Qubits (n + a) =>
      if ∀ j : Fin a, z (Fin.natAdd n j) = 0 then Complex.exp ((φ : ℂ) * Complex.I)
      else Complex.exp (-((φ : ℂ) * Complex.I)) := by
  have hP : EXACTUNIV.J n a * (EXACTUNIV.J n a)ᴴ = Matrix.diagonal fun z : Qubits (n + a) =>
      if ∀ j : Fin a, z (Fin.natAdd n j) = 0 then (1 : ℂ) else 0 := by
    ext z z'
    rw [mul_apply, diagonal_apply]
    simp only [EXACTUNIV.J, of_apply, conjTranspose_apply, apply_ite star, star_one, star_zero,
      EXACTUNIV.append_ext_iff]
    by_cases hz : ∀ j : Fin a, z (Fin.natAdd n j) = 0
    · by_cases hzz : z = z'
      · subst hzz
        simp [hz]
      · have : ∀ x : Qubits n, ¬ ((EXACTUNIV.dataOf z = x ∧ True) ∧
            (EXACTUNIV.dataOf z' = x ∧ ∀ j : Fin a, z' (Fin.natAdd n j) = 0)) := by
          rintro x ⟨⟨h1, -⟩, h2, h3⟩
          exact hzz (((EXACTUNIV.append_ext_iff z x).2 ⟨h1, hz⟩).trans
            ((EXACTUNIV.append_ext_iff z' x).2 ⟨h2, h3⟩).symm)
        rw [ite_eq_right hzz]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : EXACTUNIV.dataOf z = x
        · have h2 := this x
          simp only [h1, true_and, and_true] at h2
          simp [h2]
        · simp [h1]
    · simp [hz]
  have hD : ((φ : ℂ) * Complex.I) • ((2 : ℂ) • (EXACTUNIV.J n a * (EXACTUNIV.J n a)ᴴ) - 1) =
      Matrix.diagonal fun z : Qubits (n + a) =>
        if ∀ j : Fin a, z (Fin.natAdd n j) = 0 then (φ : ℂ) * Complex.I
        else -((φ : ℂ) * Complex.I) := by
    rw [hP, ← diagonal_one, ← diagonal_smul, diagonal_sub, ← diagonal_smul]
    congr 1
    funext z
    by_cases hz : ∀ j : Fin a, z (Fin.natAdd n j) = 0
    · simp only [Pi.smul_apply, ite_eq_left hz, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, ite_eq_right hz, smul_eq_mul]
      ring
  rw [signalRot, hD, Matrix.exp_diagonal]
  congr 1
  funext z
  rw [Pi.coe_exp]
  split_ifs <;> rw [← Complex.exp_eq_exp_ℂ]

end

end QAlgLib.EXACTAMP
