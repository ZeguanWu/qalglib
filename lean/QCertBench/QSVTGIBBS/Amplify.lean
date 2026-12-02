import QCertBench.QSVTGIBBS.Statement
import QCertBench.FPAA.Main

/-!
# QSVTGIBBS: amplitude amplification keeps the good direction (claim `Amplify`)

Each of BHMT's iterates `Q = −(I + (e^{iϕ₀} − 1)|ψ⟩⟨ψ|)(I + (e^{iϕ} − 1)P_K)` maps the span of `ψ` and
`P_K ψ` into itself, so FPAA's `seqQ` does, and `P_K` maps that span onto the multiples of `P_K ψ`. Item
FPAA's program leaves `(seqQ ψ) ⊗ |0⟩` (`programClaim_proof`), and its `QueryBound` gives `L` and the
success probability.
-/

namespace QCertBench.QSVTGIBBS

open QCertBench.CIRCUIT QCertBench.FPAA QCertBench.PHASEREFL
open scoped InnerProductSpace

noncomputable section

section Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E)

/-- The span of `ψ` and its good part. -/
def plane : Submodule ℂ E :=
  Submodule.span ℂ {ψ, ROT2.good K ψ}

lemma good_good : ROT2.good K (ROT2.good K ψ) = ROT2.good K ψ := by
  unfold ROT2.good
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem K ψ)

lemma mem_plane_iff {v : E} : v ∈ plane K ψ ↔ ∃ a b : ℂ, a • ψ + b • ROT2.good K ψ = v := by
  rw [plane, Submodule.mem_span_pair]

lemma good_of_mem_plane {v : E} (hv : v ∈ plane K ψ) : ∃ c : ℂ, ROT2.good K v = c • ROT2.good K ψ := by
  obtain ⟨a, b, rfl⟩ := (mem_plane_iff K ψ).1 hv
  refine ⟨a + b, ?_⟩
  unfold ROT2.good
  rw [map_add, map_smul, map_smul]
  change a • ROT2.good K ψ + b • ROT2.good K (ROT2.good K ψ) = _
  rw [good_good, add_smul]
  rfl

lemma phaseIter_mem_plane (φ₀ φ : ℝ) {v : E} (hv : v ∈ plane K ψ) :
    phaseIter K ψ φ₀ φ v ∈ plane K ψ := by
  have hψ : ψ ∈ plane K ψ := Submodule.subset_span (by simp)
  have hg : ROT2.good K ψ ∈ plane K ψ := Submodule.subset_span (by simp)
  obtain ⟨c, hc⟩ := good_of_mem_plane K ψ hv
  have h1 : phaseSub K φ v ∈ plane K ψ := by
    rw [phaseSub, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply]
    refine Submodule.add_mem _ hv (Submodule.smul_mem _ _ ?_)
    change ROT2.good K v ∈ _
    rw [hc]
    exact Submodule.smul_mem _ _ hg
  rw [phaseIter, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply]
  refine Submodule.neg_mem _ ?_
  rw [phaseState, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply]
  refine Submodule.add_mem _ h1 (Submodule.smul_mem _ _ ?_)
  rw [ContinuousLinearMap.smulRight_apply]
  exact Submodule.smul_mem _ _ hψ

lemma seqQ_mem_plane (l : ℕ) (δ : ℝ) : seqQ K ψ l δ ψ ∈ plane K ψ := by
  have hψ : ψ ∈ plane K ψ := Submodule.subset_span (by simp)
  have key : ∀ k : ℕ, ∀ v ∈ plane K ψ,
      descProd (fun j => phaseIter K ψ (-alpha l δ j) (beta l δ j)) k v ∈ plane K ψ := by
    intro k
    induction k with
    | zero => intro v hv; exact hv
    | succ k ih =>
      intro v hv
      rw [descProd, ContinuousLinearMap.mul_apply]
      exact phaseIter_mem_plane K ψ _ _ (ih v hv)
  exact key l ψ hψ

/-- The good part of `seqQ ψ` is a multiple of the good part of `ψ`. -/
lemma good_seqQ (l : ℕ) (δ : ℝ) : ∃ c : ℂ, ROT2.good K (seqQ K ψ l δ ψ) = c • ROT2.good K ψ :=
  good_of_mem_plane K ψ (seqQ_mem_plane K ψ l δ)

end Plane

lemma tensor_left_inj {n : ℕ} {φ φ' : State n}
    (h : tensor φ (ket (0 : Qubits 1)) = tensor φ' (ket (0 : Qubits 1))) : φ = φ' := by
  ext z
  have hz := congrArg (fun v : State (n + 1) => v (Fin.append z (0 : Qubits 1))) h
  simp only [tensor_apply, Fin.append_left, Fin.append_right, ket_apply] at hz
  simp only [if_true, mul_one] at hz
  exact hz

/-- **The claim `Amplify`.** -/
theorem amplify : Amplify := by
  obtain ⟨C, hC⟩ := queryBound_proof
  refine ⟨C, fun n w δ hw hw1 hδ hδ1 => ?_⟩
  obtain ⟨l, hl, hU, hrest⟩ := hC n w δ hw hw1 hδ hδ1
  obtain ⟨-, hA, hAinv, -, hrun⟩ := programClaim_proof n l δ
  refine ⟨l, hl, hU, hA, hAinv, fun A O K hA' hO hlam => ?_⟩
  obtain ⟨φ, hφ, hsucc⟩ := hrest A O K hA' hO hlam
  obtain ⟨hrun', -⟩ := hrun A O K hA' hO
  have hφeq : φ = seqQ K (act A (ket 0)) l δ (act A (ket 0)) :=
    tensor_left_inj (hφ.symm.trans hrun')
  obtain ⟨c, hc⟩ := good_seqQ K (act A (ket 0)) l δ
  exact ⟨φ, c, hφ, hsucc, by rw [hφeq]; exact hc⟩

end

end QCertBench.QSVTGIBBS
