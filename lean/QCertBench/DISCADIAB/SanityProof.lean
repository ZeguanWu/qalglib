import QCertBench.DISCADIAB.Main
import QCertBench.DISCADIAB.Sanity

/-!
# DISCADIAB: sanity checks that use the proof

* `const_walk_exact`: for the constant walk of `Sanity.lean`, Theorem 15 forces `U = U^A` at every
  step, since its bound is `0` there (`bound15_const`).
* `two_bound`: for the nonconstant walk `W₂` (`T = 1`), Theorems 15 and 3 bound
  `‖U(1) − U^A(1)‖` by `bound15` and `bound3`.
-/

namespace QCertBench.DISCADIAB

open scoped Matrix.Norms.L2Operator

theorem const_walk_exact (T m : ℕ) (hT : 0 < T) (h1 : 1 ≤ m) (hm : m ≤ T) :
    evolution (fun _ => Z) m = adiabaticEvolution (fun _ => Z) (fun _ => {1}) m := by
  have h := theorem15 (ι := Fin 2) T _ _ _ _ _ (hyp15_const T hT) m h1 hm
  rw [bound15_const] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem two_bound :
    ‖evolution W₂ 1 - adiabaticEvolution W₂ (fun _ => {1}) 1‖ ≤
        bound15 1 (fun _ => 7 / 10) 0 (fun _ _ => Real.pi) 1 ∧
      ‖evolution W₂ 1 - adiabaticEvolution W₂ (fun _ => {1}) 1‖ ≤
        bound3 1 (fun _ => 7 / 10) 0 (fun _ => Real.pi) 1 :=
  ⟨theorem15 (ι := Fin 2) 1 _ _ _ _ _ hyp15_two 1 le_rfl le_rfl,
    theorem3 (ι := Fin 2) 1 _ _ _ _ _ hyp3_two 1 le_rfl⟩

end QCertBench.DISCADIAB
