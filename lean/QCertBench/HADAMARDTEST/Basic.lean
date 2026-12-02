import QCertBench.HADAMARDTEST.Statement
import QCertBench.KICKBACK.Claims
import QCertBench.CIRCUIT.Measure

/-!
# HADAMARDTEST: lemmas on the control qubit, inner products and unitaries

* a one-qubit gate on the control qubit of `v ⊗ u` acts on `v` (`act_onControl`);
* controlled-`U` on `(α|0⟩ + β|1⟩) ⊗ ψ` (`act_controlled_superpos`), from CIRCUIT's
  `act_controlled_tensor`;
* the outcome probabilities of the control qubit of `v ⊗ u` (`controlProb_tensor`) and of the
  two-branch states of the Hadamard tests (`controlProb_branches`);
* unitaries keep norms (`norm_act_unitary`); `⟨a ⊗ b, c ⊗ d⟩ = ⟨a, c⟩⟨b, d⟩` (`inner_tensor`).

`Sanity.lean` uses the first lemmas too; they were written there before the freeze and moved here
unchanged, so that the root import of both modules does not declare them twice.
-/

namespace QCertBench.HADAMARDTEST

open QCertBench.CIRCUIT QCertBench.KICKBACK Matrix
open scoped Kronecker InnerProductSpace ComplexConjugate

noncomputable section

variable {k : ℕ}

/-! ## Measuring the control qubit of a product state -/

lemma act_proj' {m : ℕ} (a : Qubits m) (φ : State m) : act (proj a) φ = φ a • ket a := by
  ext x
  rw [act_apply, PiLp.smul_apply, ket_apply]
  simp only [proj, single_apply]
  by_cases h : x = a
  · subst h
    simp
  · rw [ite_eq_right h, smul_zero]
    exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm h]

/-- A one-qubit gate on the control qubit of `v ⊗ u`. -/
lemma act_onControl (g : Gate 1) (v : State 1) (u : State k) :
    act (onControl g) (tensor v u) = tensor (act g.mat v) u := by
  rw [onControl, embed_castAddEmb, act_reindex_kronecker, act_one]
  rfl

/-- The outcome probabilities of the control qubit of `v ⊗ u`. -/
lemma controlProb_tensor (v : State 1) (u : State k) (a : Fin 2) :
    controlProb (tensor v u) a = ‖v ![a]‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [controlProb, prob, measProj_eq, embed_castAddEmb, act_reindex_kronecker, act_one,
    one_apply_eq_self, act_proj', tensor_smul_left, norm_smul, norm_tensor, norm_ket,
    one_mul, mul_pow]

lemma inner_eigen {u : State k} (hu : ‖u‖ = 1) (c : ℂ) : ⟪u, c • u⟫_ℂ = c := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  simp

lemma smul_one_mem_unitaryGroup {c : ℂ} (hc : ‖c‖ = 1) :
    c • (1 : Op k) ∈ unitaryGroup (Qubits k) ℂ := by
  rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul]
  rw [show c * star c = 1 by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp, one_smul]

/-! ## Unitaries keep norms -/

lemma norm_act_unitary {U : Op k} (hU : U ∈ unitaryGroup (Qubits k) ℂ) (φ : State k) :
    ‖act U φ‖ = ‖φ‖ := by
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  have h : ⟪act U φ, act U φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_act, ← act_mul_apply, hUU, act_one, one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-! ## Inner products of product states -/

lemma inner_tensor {m n : ℕ} (a c : State m) (b d : State n) :
    ⟪tensor a b, tensor c d⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m n).symm _ _ fun z => ?_
  rw [tensor_apply, tensor_apply, Fin.appendEquiv_symm_apply]
  simp only [RCLike.inner_apply, map_mul]
  ring

/-! ## The steps of the tests -/

/-- Controlled-`U` on `(α|0⟩ + β|1⟩) ⊗ ψ` (CIRCUIT's `|a⟩|v⟩ ↦ |a⟩U^a|v⟩`, by linearity). -/
lemma act_controlled_superpos (U : Op k) (α β : ℂ) (ψ : State k) :
    act (controlled U) (tensor (α • ket ![0] + β • ket ![1]) ψ) =
      α • tensor (ket ![0]) ψ + β • tensor (ket ![1]) (act U ψ) := by
  rw [tensor_add_left, tensor_smul_left, tensor_smul_left, map_add, map_smul, map_smul,
    act_controlled_tensor, act_controlled_tensor]
  simp [act_one]

/-- The control qubit of the two-branch state `½|0⟩(ψ + cv) + ½|1⟩(ψ - cv)` is `0` with
probability `½(1 + Re(c⟨ψ, v⟩))`, when `ψ`, `v` and `c` have norm 1. -/
lemma controlProb_branches (ψ v : State k) (c : ℂ) (hc : ‖c‖ = 1) (hψ : ‖ψ‖ = 1)
    (hv : ‖v‖ = 1) :
    controlProb ((1 / 2 : ℂ) • tensor (ket ![0]) (ψ + c • v) +
        (1 / 2 : ℂ) • tensor (ket ![1]) (ψ - c • v)) 0 = (1 + (c * ⟪ψ, v⟫_ℂ).re) / 2 := by
  have h10 : (![1] : Qubits 1) ≠ ![0] := vec1_zero_ne_one.symm
  rw [controlProb, prob, map_add, map_smul, map_smul, measProj_tensor_ket, measProj_tensor_ket,
    ite_eq_left rfl, ite_eq_right h10, smul_zero, add_zero, norm_smul, norm_tensor, norm_ket,
    one_mul, mul_pow, norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hc, hψ, hv, RCLike.re_to_complex]
  norm_num
  ring

end

end QCertBench.HADAMARDTEST
