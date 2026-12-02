import QCertBench.SK.Statement
import QCertBench.HYBRID.Basic

/-!
# SK: basic facts about sequences, `SU(d)` and the operator norm

Unitaries have norm at most `1` (item HYBRID's `norm_le_one_of_mem_unitaryGroup`), multiplying by a
unitary does not increase the norm, sequences from an instruction set have operators in `SU(d)`, the
inverse sequence is a sequence from `𝒢` with the adjoint operator, and `lookup` returns a closest
sequence.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

theorem opDist_comm (A B : Mat d) : opDist A B = opDist B A := by
  unfold opDist; rw [norm_sub_rev]

theorem opDist_nonneg (A B : Mat d) : 0 ≤ opDist A B := norm_nonneg _

theorem norm_le_one_of_unitary {U : Mat d} (h : U ∈ unitaryGroup (Fin d) ℂ) : ‖U‖ ≤ 1 :=
  HYBRID.norm_le_one_of_mem_unitaryGroup h

theorem conjTranspose_mem_unitary {U : Mat d} (h : U ∈ unitaryGroup (Fin d) ℂ) :
    Uᴴ ∈ unitaryGroup (Fin d) ℂ := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem h

theorem norm_conjTranspose_le_one {U : Mat d} (h : U ∈ unitaryGroup (Fin d) ℂ) : ‖Uᴴ‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose]; exact norm_le_one_of_unitary h

theorem mul_conjTranspose_self {U : Mat d} (h : U ∈ unitaryGroup (Fin d) ℂ) : U * Uᴴ = 1 := by
  rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 h

theorem conjTranspose_mul_self {U : Mat d} (h : U ∈ unitaryGroup (Fin d) ℂ) : Uᴴ * U = 1 := by
  rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 h

theorem norm_mul_unitary_le (A : Mat d) {U : Mat d} (h : U ∈ unitaryGroup (Fin d) ℂ) :
    ‖A * U‖ ≤ ‖A‖ :=
  (norm_mul_le A U).trans (mul_le_of_le_one_right (norm_nonneg A) (norm_le_one_of_unitary h))

theorem norm_unitary_mul_le (A : Mat d) {U : Mat d} (h : U ∈ unitaryGroup (Fin d) ℂ) :
    ‖U * A‖ ≤ ‖A‖ :=
  (norm_mul_le U A).trans (mul_le_of_le_one_left (norm_nonneg A) (norm_le_one_of_unitary h))

theorem unitary_of_SU {U : Mat d} (h : U ∈ SU d) : U ∈ unitaryGroup (Fin d) ℂ :=
  (mem_specialUnitaryGroup_iff.1 h).1

theorem conjTranspose_mem_SU {U : Mat d} (h : U ∈ SU d) : Uᴴ ∈ SU d := by
  obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 h
  refine mem_specialUnitaryGroup_iff.2 ⟨conjTranspose_mem_unitary hu, ?_⟩
  rw [det_conjTranspose, hdet, star_one]

theorem seqOp_nil' : seqOp ([] : List (Mat d)) = 1 := by simp [seqOp]

theorem seqOp_append' (S T : List (Mat d)) : seqOp (S ++ T) = seqOp S * seqOp T := by
  simp [seqOp, List.prod_append]

theorem seqOp_seqInv' (S : List (Mat d)) : seqOp (seqInv S) = (seqOp S)ᴴ := by
  induction S with
  | nil => simp [seqOp, seqInv]
  | cons g S ih =>
    simp only [seqOp, seqInv, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, conjTranspose_mul] at ih ⊢
    rw [ih]

theorem length_seqInv (S : List (Mat d)) : (seqInv S).length = S.length := by
  simp [seqInv]

theorem isSeq_append {𝒢 : Finset (Mat d)} {S T : List (Mat d)} (hS : IsSeq 𝒢 S) (hT : IsSeq 𝒢 T) :
    IsSeq 𝒢 (S ++ T) := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [hS g h, hT g h]

theorem isSeq_seqInv {𝒢 : Finset (Mat d)} (h𝒢 : ∀ g ∈ 𝒢, gᴴ ∈ 𝒢) {S : List (Mat d)}
    (hS : IsSeq 𝒢 S) : IsSeq 𝒢 (seqInv S) := by
  intro g hg
  simp only [seqInv, List.mem_reverse, List.mem_map] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  exact h𝒢 x (hS x hx)

theorem seqOp_mem_SU {𝒢 : Finset (Mat d)} (h𝒢 : ∀ g ∈ 𝒢, g ∈ SU d) {S : List (Mat d)}
    (hS : IsSeq 𝒢 S) : seqOp S ∈ SU d :=
  Submonoid.list_prod_mem _ fun g hg => h𝒢 g (hS g hg)

/-- `lookup 𝒢 l₀ U` is a sequence from `𝒢` of length at most `l₀`, and no such sequence is
closer to `U`. -/
theorem lookup_spec (𝒢 : Finset (Mat d)) (l₀ : ℕ) (U : Mat d) :
    IsSeq 𝒢 (lookup 𝒢 l₀ U) ∧ (lookup 𝒢 l₀ U).length ≤ l₀ ∧
      ∀ S, IsSeq 𝒢 S → S.length ≤ l₀ →
        opDist U (seqOp (lookup 𝒢 l₀ U)) ≤ opDist U (seqOp S) := by
  unfold lookup
  generalize_proofs h
  obtain ⟨hmem, hmin⟩ := h.choose_spec
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
    exact x.2
  · simpa using hmem
  · intro S hS hl
    lift S to List 𝒢 using hS
    exact hmin S (by simpa using hl)

/-- `d(I, U U'†) = d(U', U)`-type bound: `‖1 − U U'†‖ ≤ ‖U − U'‖` for a unitary `U'`. -/
theorem norm_one_sub_mul_conjTranspose_le (U : Mat d) {U' : Mat d}
    (h : U' ∈ unitaryGroup (Fin d) ℂ) : ‖1 - U * U'ᴴ‖ ≤ ‖U - U'‖ := by
  have : 1 - U * U'ᴴ = (U' - U) * U'ᴴ := by
    rw [sub_mul, mul_conjTranspose_self h]
  rw [this, norm_sub_rev U U']
  exact norm_mul_unitary_le _ (conjTranspose_mem_unitary h)

end

end QCertBench.SK
