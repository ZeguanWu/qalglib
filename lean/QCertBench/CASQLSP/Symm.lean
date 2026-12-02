import QCertBench.DISCADIAB.Main

/-!
# CASQLSP: the two symmetries of the walk (replacing CAS22 App. G)

For a walk `W = R U` with `R`, `U` Hermitian involutions, and a Hermitian involution `Z` that
commutes with `R` and anticommutes with `U`:
* `Z W Z = −W`, so `Z` exchanges the spectral projections onto the eigenvalues `i` and `−i`;
* `J = Z R` is a Hermitian involution with `J W J = −W†`, so `J` commutes with the spectral
  projection `P = cfc 1_{i} W` and with the ideal adiabatic evolution on the range of `P(0)`;
* products of an even number of walk steps commute with `Z`.

These give CAS22 App. G's two claims (no crossover between orthogonal eigenvectors, and no
relative phase between the `±i` eigenvectors, for an even number of steps) as exact identities.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Conjugation by a Hermitian involution -/

lemma mem_unitary_of_inv {Z : Matrix ι ι ℂ} (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) :
    Z ∈ unitary (Matrix ι ι ℂ) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, hZ]
  exact ⟨hZZ, hZZ⟩

lemma isStarNormal_conj {Z W : Matrix ι ι ℂ} (hZ : Zᴴ = Z) (hZZ : Z * Z = 1)
    (hW : IsStarNormal W) : IsStarNormal (Z * W * Z) := by
  rw [isStarNormal_iff] at *
  have hs : star (Z * W * Z) = Z * star W * Z := by
    rw [star_mul, star_mul, star_eq_conjTranspose Z, hZ, mul_assoc]
  rw [hs]
  have e1 : Z * star W * Z * (Z * W * Z) = Z * (star W * W) * Z := by
    simp only [mul_assoc]; rw [← mul_assoc Z Z, hZZ, one_mul]
  have e2 : Z * W * Z * (Z * star W * Z) = Z * (W * star W) * Z := by
    simp only [mul_assoc]; rw [← mul_assoc Z Z, hZZ, one_mul]
  unfold Commute SemiconjBy
  rw [e1, e2, hW.eq]

/-- **The functional calculus commutes with conjugation by a Hermitian involution.** -/
lemma cfc_conj_inv {Z W : Matrix ι ι ℂ} (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (hW : IsStarNormal W)
    (f : ℂ → ℂ) : cfc f (Z * W * Z) = Z * cfc f W * Z := by
  set u : unitary (Matrix ι ι ℂ) := ⟨Z, mem_unitary_of_inv hZ hZZ⟩ with hu
  have happ : ∀ x, Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u x = Z * x * Z := fun x => by
    rw [Unitary.conjStarAlgAut_apply, hu]
    show Z * x * star Z = Z * x * Z
    rw [star_eq_conjTranspose, hZ]
  have hc : Continuous (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) := by
    have : ⇑(Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) = fun x => Z * x * Z := funext happ
    rw [this]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hφa : IsStarNormal (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u W) := by
    rw [happ]; exact isStarNormal_conj hZ hZZ hW
  have h := StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) f W
    (continuousOn_spectrum W f) hc hW hφa
  rw [happ, happ] at h
  exact h.symm

/-! ## Spectral projections onto `±i` -/

/-- `P = cfc 1_{μ} W` is `DISCADIAB.eproj W μ`. -/
lemma specProj_singleton (W : Matrix ι ι ℂ) (μ : ℂ) : specProj {μ} W = eproj W μ := by
  simp only [specProj, eproj, Set.indicator_apply, Set.mem_singleton_iff]

lemma specProj_neg (W : Matrix ι ι ℂ) [hW : IsStarNormal W] (μ : ℂ) :
    specProj {μ} (-W) = specProj {-μ} W := by
  unfold specProj
  rw [← cfc_comp_neg (hf := ((Matrix.finite_spectrum W).image _).continuousOn _)]
  congr 1
  funext x
  simp only [Function.comp_apply, Set.indicator_apply, Set.mem_singleton_iff]
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination -h

lemma specProj_neg_star (W : Matrix ι ι ℂ) [hW : IsStarNormal W] :
    specProj {Complex.I} (-star W) = specProj {Complex.I} W := by
  unfold specProj
  have hcomp : cfc (fun z : ℂ => -star z) W = -star W := by
    rw [cfc_neg (fun z : ℂ => star z) W, cfc_star_id (R := ℂ) (a := W)]
  rw [← hcomp, ← cfc_comp' _ (fun z : ℂ => -star z) W (((Matrix.finite_spectrum W).image _).continuousOn _)
    (continuousOn_spectrum W _) hW]
  refine cfc_congr fun x _ => ?_
  simp only [Function.comp_apply, Set.indicator_apply, Set.mem_singleton_iff]
  congr 1
  apply propext
  constructor
  · intro h
    have h' : star x = -Complex.I := by linear_combination -h
    have := congrArg star h'
    simpa using this
  · intro h; subst h; simp

end

end QCertBench.CASQLSP
