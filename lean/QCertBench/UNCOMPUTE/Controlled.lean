import QCertBench.UNCOMPUTE.Basic

/-!
# UNCOMPUTE: uncomputation around a controlled use

The program applies `U ⊗ I`, the use `CV`, and `U† ⊗ I` (`run_useProgram`). If `U s = |z⟩ ⊗ γ`,
then `(U ⊗ I)(s ⊗ τ) = |z⟩ ⊗ γ ⊗ τ`, the use turns this into `|z⟩ ⊗ γ ⊗ V_z τ = (U s) ⊗ V_z τ`,
and `U† ⊗ I` returns `s ⊗ V_z τ`: the argument of Lin Lin (1.79), with the copy replaced by
the controlled operation (Lin Lin Figures 4.1–4.2; HHL p. 2).
-/

namespace QCertBench.UNCOMPUTE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.ARITH QCertBench.AA Matrix

noncomputable section

variable {r w t : ℕ}

lemma run_useProgram (U : Op (r + w)) (CV : Op (r + w + t)) (φ : State (r + w + t)) :
    (useProgram r w t).run (useBoxes r w t U CV) φ =
      act (embed (Fin.castAddEmb t) Uᴴ) (act CV (act (embed (Fin.castAddEmb t) U) φ)) := by
  rw [Program.run_eq, useProgram]
  simp only [Program.eval_cons, Program.eval_nil, one_mul]
  rw [act_mul_apply, act_mul_apply]
  show act (embed (Fin.castAddEmb t) Uᴴ)
      (act (embed (Function.Embedding.refl _) CV) (act (embed (Fin.castAddEmb t) U) φ)) = _
  rw [embed_refl]

/-- **Uncomputation around a controlled use** (Lin Lin Figures 4.1–4.2; HHL p. 2). -/
theorem uncompute_controlled : UncomputeControlled := by
  intro r w t
  refine ⟨rfl, rfl, rfl, rfl, fun U CV V hU _ hCV => ?_⟩
  have hone : ∀ (s : State (r + w)) (z : Qubits r) (γ : State w), act U s = tensor (ket z) γ →
      ∀ τ : State t,
        (useProgram r w t).run (useBoxes r w t U CV) (tensor s τ) = tensor s (act (V z) τ) := by
    intro s z γ hs τ
    rw [run_useProgram, act_embed_castAdd_tensor, hs, hCV, ← hs, act_embed_castAdd_tensor,
      act_conjTranspose_act hU]
  refine ⟨hone, fun J _ β s z γ hs τ => ?_⟩
  rw [tensor_sum_left, Program.run_eq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensor_smul_left, map_smul]
  exact congrArg (β j • ·) (hone (s j) (z j) (γ j) (hs j) τ)

end

end QCertBench.UNCOMPUTE
