import QCertBench.DMELOWER.Sanity
import QCertBench.HELSTROM.Discrimination
import QCertBench.DIAMOND.Output
import QCertBench.DIAMOND.Tensor
import QCertBench.QDRIFT.Basic
import QCertBench.QDRIFT.Channels
import QCertBench.CPTP.Sanity

/-!
# DMELOWER: channels for building procedures

Procedures are channels `L(A ⊗ A^{⊗n}) → L(A)` (reading R2). (32) and the upper half of Theorem 5
build new procedures from old ones; this module collects what that needs:
* composition (`isChannel_comp'`), `Φ ⊗ 1` (`isChannel_tensorId`), reindexing by an equivalence
  (`reindexMap`), appending or prepending a state (`appendMap`, `prependMap`), and the partial trace
  over the second factor (`traceRightMap`) are channels;
* channels do not increase the trace norm (`traceNorm_map_le`);
* `ρ^{⊗(a+b)}` splits as `ρ^{⊗a} ⊗ ρ^{⊗b}` (`tensorPower_append`), and `ρ^{⊗(n+1)}` as
  `ρ ⊗ ρ^{⊗n}` (`tensorPower_cons`);
* unitary conjugation by `e^{−iρt}` keeps states (`isDensity_conj`), and the trace distance obeys
  the triangle inequality (`traceDist_triangle`).
-/

namespace QCertBench.DMELOWER

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY QCertBench.DIAMOND
  QCertBench.HELSTROM QCertBench.QDRIFT
open scoped Kronecker ComplexOrder

noncomputable section

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W]
  [DecidableEq W]

/-- **The composition of channels is a channel.** -/
theorem isChannel_comp' {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} {Ψ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ}
    (hΦ : IsChannel.{0} Φ) (hΨ : IsChannel.{0} Ψ) : IsChannel.{0} (Ψ ∘ₗ Φ) := by
  refine ⟨fun Z _ P hP => ?_, fun M => ?_⟩
  · rw [tensorId_comp, LinearMap.comp_apply]
    exact hΨ.1 Z _ (hΦ.1 Z P hP)
  · rw [LinearMap.comp_apply, hΨ.2, hΦ.2]

/-- **`Φ ⊗ 1_{L(Z)}` is a channel** when `Φ` is: its Kraus operators are `A_c ⊗ 1`. -/
theorem isChannel_tensorId {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (hΦ : IsChannel.{0} Φ)
    (Z : Type) [Fintype Z] [DecidableEq Z] : IsChannel.{0} (tensorId Φ Z) := by
  have ht : (channelConditions.{0, 0, 0} Φ).TFAE := tfae_channel Φ
  obtain ⟨S, _, A, hs, hr⟩ := (ht.out 1 3).1 hΦ
  classical
  have hr' : IsKrausRep (tensorId Φ Z) (fun c => A c ⊗ₖ (1 : Matrix Z Z ℂ))
      (fun c => A c ⊗ₖ (1 : Matrix Z Z ℂ)) := fun P => by
    rw [isKrausRep_iff.1 hr, tensorId_krausMap_eq]
  have hs' : ∑ c, (A c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * (A c ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
    have h1 : ∑ c, (A c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * (A c ⊗ₖ (1 : Matrix Z Z ℂ)) =
        (∑ c, (A c)ᴴ * A c) ⊗ₖ (1 : Matrix Z Z ℂ) := by
      simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
      ext p q
      simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [h1, hs, one_kronecker_one]
  exact ⟨isCompletelyPositive_of_kraus hr', isTracePreserving_of_kraus hs' hr'⟩

/-- **Channels do not increase the trace norm** (DIAMOND's bound with a one-dimensional reference). -/
theorem traceNorm_map_le {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (hΦ : IsChannel.{0} Φ)
    (M : Matrix X X ℂ) : traceNorm (Φ M) ≤ traceNorm M := by
  have h := traceNorm_tensorId_channel_le hΦ Unit (M ⊗ₖ (1 : Matrix Unit Unit ℂ))
  rwa [tensorId_kronecker, traceNorm_kronecker_one, traceNorm_kronecker_one] at h

/-- The trace distance of two outputs of a channel is at most that of the inputs. -/
theorem traceDist_map_le {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (hΦ : IsChannel.{0} Φ)
    (M N : Matrix X X ℂ) : traceDist (Φ M) (Φ N) ≤ traceDist M N := by
  rw [traceDist, traceDist, ← map_sub]
  linarith [traceNorm_map_le hΦ (M - N)]

/-- **The triangle inequality** for the trace distance. -/
theorem traceDist_triangle (M N K : Matrix X X ℂ) :
    traceDist M K ≤ traceDist M N + traceDist N K := by
  rw [traceDist, traceDist, traceDist, show M - K = (M - N) + (N - K) by abel]
  linarith [traceNorm_add_le (M - N) (N - K)]

theorem traceDist_comm (M N : Matrix X X ℂ) : traceDist M N = traceDist N M := by
  rw [traceDist, traceDist, traceNorm_sub_comm]

/-! ## Reindexing -/

/-- The permutation matrix of `e : X ≃ Y`. -/
def permK (e : X ≃ Y) : Matrix Y X ℂ := Matrix.of fun y x => if x = e.symm y then 1 else 0

/-- **Reindexing by `e`**, as a Kraus map with the single operator `permK e`. -/
def reindexMap (e : X ≃ Y) : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ :=
  krausMap (fun _ : Unit => permK e) (fun _ => permK e)

theorem reindexMap_apply (e : X ≃ Y) (M : Matrix X X ℂ) : reindexMap e M = reindex e e M := by
  show ∑ _c : Unit, permK e * M * (permK e)ᴴ = _
  rw [Fintype.sum_unique]
  ext y y'
  show ∑ x', (∑ x, permK e y x * M x x') * (permK e)ᴴ x' y' = _
  simp [permK, conjTranspose_apply, apply_ite (star : ℂ → ℂ), ite_mul, mul_ite,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_mul]

theorem isChannel_reindexMap (e : X ≃ Y) : IsChannel.{0} (reindexMap e) := by
  have hs : ∑ _c : Unit, (permK e)ᴴ * permK e = 1 := by
    rw [Fintype.sum_unique]
    ext x x'
    show ∑ y, (permK e)ᴴ x y * permK e y x' = (1 : Matrix X X ℂ) x x'
    simp only [permK, conjTranspose_apply, of_apply, one_apply]
    simp [apply_ite (star : ℂ → ℂ), ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Equiv.eq_symm_apply, eq_comm]
  exact ⟨isCompletelyPositive_of_kraus (isKrausRep_iff.2 rfl),
    isTracePreserving_of_kraus hs (isKrausRep_iff.2 rfl)⟩

/-! ## Appending and prepending a state -/

/-- **Appending a state** `ω` in a new last register: `M ↦ M ⊗ ω`. -/
def appendMap (ω : Matrix W W ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix (X × W) (X × W) ℂ where
  toFun M := M ⊗ₖ ω
  map_add' M N := Matrix.add_kronecker M N ω
  map_smul' c M := Matrix.smul_kronecker c M ω

/-- **Prepending a state** `ω` in a new first register: `M ↦ ω ⊗ M`. -/
def prependMap (ω : Matrix W W ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix (W × X) (W × X) ℂ where
  toFun M := ω ⊗ₖ M
  map_add' M N := Matrix.kronecker_add ω M N
  map_smul' c M := Matrix.kronecker_smul c ω M

theorem isChannel_appendMap {ω : Matrix W W ℂ} (hω : IsDensity ω) :
    IsChannel.{0} (appendMap (X := X) ω) := by
  refine ⟨fun Z _ P hP => ?_, fun M => ?_⟩
  · have h : tensorId (appendMap (X := X) ω) Z P =
        (P ⊗ₖ ω).submatrix (fun p : (X × W) × Z => ((p.1.1, p.2), p.1.2))
          (fun p : (X × W) × Z => ((p.1.1, p.2), p.1.2)) := by
      ext ⟨⟨x, w⟩, z⟩ ⟨⟨x', w'⟩, z'⟩
      rfl
    rw [h]
    exact (hP.kronecker hω.1).submatrix _
  · show trace (M ⊗ₖ ω) = trace M
    rw [trace_kronecker, hω.2, mul_one]

theorem isChannel_prependMap {ω : Matrix W W ℂ} (hω : IsDensity ω) :
    IsChannel.{0} (prependMap (X := X) ω) := by
  refine ⟨fun Z _ P hP => ?_, fun M => ?_⟩
  · have h : tensorId (prependMap (X := X) ω) Z P =
        (ω ⊗ₖ P).submatrix (fun p : (W × X) × Z => (p.1.1, (p.1.2, p.2)))
          (fun p : (W × X) × Z => (p.1.1, (p.1.2, p.2))) := by
      ext ⟨⟨w, x⟩, z⟩ ⟨⟨w', x'⟩, z'⟩
      rfl
    rw [h]
    exact (hω.1.kronecker hP).submatrix _
  · show trace (ω ⊗ₖ M) = trace M
    rw [trace_kronecker, hω.2, one_mul]

/-! ## The partial trace -/

/-- The Kraus operators `𝟙 ⊗ ⟨z|` of the partial trace over `Z`. -/
def trK (z : W) : Matrix X (X × W) ℂ := Matrix.of fun x p => if p.1 = x ∧ p.2 = z then 1 else 0

/-- **The partial trace over the second factor**, as a Kraus map. -/
def traceRightMap : Matrix (X × W) (X × W) ℂ →ₗ[ℂ] Matrix X X ℂ :=
  krausMap (fun z : W => trK z) (fun z => trK z)

theorem traceRightMap_apply (N : Matrix (X × W) (X × W) ℂ) :
    traceRightMap N = traceRight N := by
  show ∑ z : W, trK z * N * (trK z)ᴴ = _
  ext x x'
  rw [Matrix.sum_apply]
  simp only [traceRight, of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  show ∑ p', (∑ p, trK z x p * N p p') * (trK z)ᴴ p' x' = _
  simp [trK, conjTranspose_apply, apply_ite (star : ℂ → ℂ), ite_mul, mul_ite, Finset.sum_mul,
    Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem isChannel_traceRightMap : IsChannel.{0} (traceRightMap (X := X) (W := W)) := by
  have hs : ∑ z : W, ((trK (X := X) z)ᴴ * trK z : Matrix (X × W) (X × W) ℂ) = 1 := by
    refine Matrix.ext fun p q => ?_
    rw [Matrix.sum_apply]
    have e : ∀ z : W, ((trK (X := X) z)ᴴ * trK z : Matrix (X × W) (X × W) ℂ) p q =
        if p = q ∧ p.2 = z then 1 else 0 := fun z => by
      show ∑ y, star (trK z y p) * trK z y q = _
      rcases p with ⟨x, w⟩
      rcases q with ⟨x', w'⟩
      simp only [trK, of_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      by_cases hx : x = x'
      · subst hx
        by_cases hw : w = w'
        · subst hw
          by_cases hz : w = z <;> simp [hz]
        · by_cases hz : w = z
          · subst hz
            simp [hw, Ne.symm hw]
          · simp [hz]
      · simp [hx, Ne.symm hx]
    simp only [e]
    by_cases hpq : p = q
    · subst hpq
      simp [Finset.sum_ite_eq, one_apply_eq]
    · simp [hpq, one_apply]
  exact ⟨isCompletelyPositive_of_kraus (isKrausRep_iff.2 rfl),
    isTracePreserving_of_kraus hs (isKrausRep_iff.2 rfl)⟩

/-! ## Tensor powers -/

variable {A : Type} [Fintype A] [DecidableEq A]

omit [Fintype A] in
/-- `ρ^{⊗(a+b)} = ρ^{⊗a} ⊗ ρ^{⊗b}`, entry by entry, with `Fin.append`. -/
theorem tensorPower_append (ρ : Matrix A A ℂ) {a b : ℕ} (u u' : Fin a → A) (v v' : Fin b → A) :
    tensorPower ρ (a + b) (Fin.append u v) (Fin.append u' v') =
      tensorPower ρ a u u' * tensorPower ρ b v v' := by
  rw [tensorPower_apply, tensorPower_apply, tensorPower_apply, Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

omit [Fintype A] in
/-- `ρ^{⊗(n+1)} = ρ ⊗ ρ^{⊗n}`, entry by entry, with `Fin.cons`. -/
theorem tensorPower_cons (ρ : Matrix A A ℂ) {n : ℕ} (a a' : A) (u u' : Fin n → A) :
    tensorPower ρ (n + 1) (Fin.cons a u) (Fin.cons a' u') = ρ a a' * tensorPower ρ n u u' := by
  rw [tensorPower_apply, tensorPower_apply, Fin.prod_univ_succ]
  simp

/-- `e^{−iρt}σe^{iρt}` is a state when `ρ` and `σ` are. -/
theorem isDensity_conj {ρ σ : Matrix A A ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) (t : ℝ) :
    IsDensity (expI ρ (-t) * σ * expI ρ t) := by
  have h := (isChannel_conjMap (expI_unitary hρ.1.isHermitian (-t))).isDensity hσ
  rwa [conjMap_apply, expI_conjTranspose hρ.1.isHermitian, neg_neg] at h

end

end QCertBench.DMELOWER
