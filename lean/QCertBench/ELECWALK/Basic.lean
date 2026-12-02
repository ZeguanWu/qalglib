import QCertBench.ELECWALK.Statement
import QCertBench.EFFGAP.Eigen
import QCertBench.AA.Basic

/-!
# ELECWALK: basic facts about the definitions

The encoding is a linear isometry; `Π_A`, `Π_B` are orthogonal projectors; the walk step keeps inner
products; any isometry of a register is `act U` for a unitary matrix `U`.
-/

namespace QCertBench.ELECWALK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE QCertBench.JORDANROT
open QCertBench.MARKOV Matrix

universe u

noncomputable section

variable {V : Type u} [Fintype V] {w : V → V → ℝ} {σ : V → ℝ} {partA : Finset V}

/-! ## Registers -/

/-- Any isometry of a register is the action of a unitary matrix. -/
theorem exists_unitary_of_isometry {n : ℕ} (E : State n →ₗᵢ[ℂ] State n) :
    ∃ U ∈ unitaryGroup (Qubits n) ℂ, ∀ v, act U v = E v := by
  obtain ⟨U, hU⟩ : ∃ U : Op n, act U = E.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)).surjective _
  refine ⟨U, ?_, fun v => by rw [hU]; rfl⟩
  have hE : star (act U) * act U = 1 := by
    rw [hU]
    ext1 x
    refine ext_inner_right ℂ fun y => ?_
    change ⟪ContinuousLinearMap.adjoint E.toContinuousLinearMap (E x), y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact E.inner_map_map x y
  rw [star_act, ← act_mul, ← act_one] at hE
  have hinj : Function.Injective (act (n := n)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)).injective
  exact Matrix.mem_unitaryGroup_iff'.2 (hinj hE)

/-! ## The encoding -/


variable {q : ℕ} (enc : Site w σ partA ↪ Qubits q)

lemma encode_apply (v : WalkSpace w σ partA) (x : Site w σ partA) : encode enc v (enc x) = v x := by
  have h : encode enc v (enc x) = ∑ y, v y * ket (enc y) (enc x) := by
    simp [encode, Finset.sum_apply]
  rw [h, Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hy
    simp [ket_apply, enc.injective.ne hy.symm]
  · simp

lemma orthonormal_ket : Orthonormal ℂ (fun x : Site w σ partA => (ket (enc x) : State q)) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Qubits q)).comp _ enc.injective

lemma inner_encode (u v : WalkSpace w σ partA) : ⟪encode enc u, encode enc v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [encode, encode, (orthonormal_ket enc).inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [RCLike.inner_apply, mul_comm]

lemma encode_add (u v : WalkSpace w σ partA) : encode enc (u + v) = encode enc u + encode enc v := by
  simp only [encode, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

lemma encode_smul (c : ℂ) (v : WalkSpace w σ partA) : encode enc (c • v) = c • encode enc v := by
  simp only [encode, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- `encode` as a linear isometry. -/
def encodeL : WalkSpace w σ partA →ₗᵢ[ℂ] State q :=
  LinearMap.isometryOfInner
    { toFun := encode enc
      map_add' := encode_add enc
      map_smul' := encode_smul enc }
    (inner_encode enc)

@[simp] lemma encodeL_apply (v : WalkSpace w σ partA) : encodeL enc v = encode enc v := rfl

lemma norm_encode (v : WalkSpace w σ partA) : ‖encode enc v‖ = ‖v‖ :=
  (encodeL enc).norm_map v

/-! ## The reflections -/

variable (w σ partA)

lemma projOff_isStarProjection (s : ℝ) (T : Set V) :
    IsStarProjection (projOff w σ partA s T) :=
  isStarProjection_starProjection

lemma walkStep_inner (s : ℝ) (M : Finset V) (x y : WalkSpace w σ partA) :
    ⟪walkStep w σ partA s M x, walkStep w σ partA s M y⟫_ℂ = ⟪x, y⟫_ℂ :=
  EFFGAP.reflProd_inner (projOff_isStarProjection w σ partA s _)
    (projOff_isStarProjection w σ partA s _) x y

/-- The walk step as a linear isometry. -/
def walkL (s : ℝ) (M : Finset V) : WalkSpace w σ partA →ₗᵢ[ℂ] WalkSpace w σ partA :=
  LinearMap.isometryOfInner (walkStep w σ partA s M).toLinearMap (walkStep_inner w σ partA s M)

variable {w σ partA}

/-! ## The flag -/

lemma eq_append {q : ℕ} (z : Qubits (1 + q)) :
    z = Fin.append ![z (Fin.castAdd q 0)] fun i => z (Fin.natAdd 1 i) := by
  funext a
  induction a using Fin.addCases with
  | left a =>
    rw [Fin.append_left, Subsingleton.elim a 0]
    rfl
  | right a => rw [Fin.append_right]

/-- The flag `0` part: measuring the flag and seeing `0` leaves `|0⟩ ⊗ notMarked ξ`. -/
theorem measProj_flag_zero {q : ℕ} (ξ : State (1 + q)) :
    measProj (Fin.castAddEmb q) ![0] ξ = tensor (ket ![0]) (notMarked ξ) := by
  ext z
  rw [measProj_apply, tensor_apply, ket_apply]
  have hcomp : z ∘ Fin.castAddEmb q = fun i : Fin 1 => z (Fin.castAdd q i) := rfl
  by_cases h : z (Fin.castAdd q 0) = 0
  · have h1 : (fun i : Fin 1 => z (Fin.castAdd q i)) = ![0] := by
      funext i
      rw [Subsingleton.elim i 0, h]
      rfl
    rw [hcomp, if_pos h1, if_pos h1, one_mul]
    show ξ z = ξ (Fin.append ![0] _)
    conv_lhs => rw [eq_append z, h]
  · have h1 : (fun i : Fin 1 => z (Fin.castAdd q i)) ≠ ![0] := fun h' =>
      h (by simpa using congrFun h' 0)
    rw [hcomp, if_neg h1, if_neg h1, zero_mul]

end

end QCertBench.ELECWALK
