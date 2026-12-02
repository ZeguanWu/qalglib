import QCertBench.SSOORACLE.SelY

/-!
# SSOORACLE: diagonal factors of the select

Diagonal operators on basis states (`act_diagonal_ket`), their block forms (`blk_diagonal`), `uR` of a
diagonal operator (`act_uR_diag`), and `e^{iπP}` on basis states of `R₁R₂q₃q₄` (`act_ePi_Pl`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron)

noncomputable section

variable {n : ℕ}

lemma act_diagonal_ket {N : ℕ} (d : Qubits N → ℂ) (x : Qubits N) :
    act (Matrix.diagonal d) (ket x) = d x • ket x := by
  ext y
  rw [act_ket]
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp [h]

lemma blk_diagonal (d : Qubits (Dr n) → ℂ) {f : Fin 2 → Qubits 5 → Op (sys n)}
    (h : ∀ (q : Fin 2) (l : Qubits 5) (z : Qubits (sys n)),
      act (f q l) (ket z) = d (Fin.append ![q] (Fin.append l z)) • ket z) :
    Blk (Matrix.diagonal d) f := by
  apply Blk.of_ket
  intro q l z
  rw [tensor_ket, tensor_ket, act_diagonal_ket, h, tensor_smul_right, tensor_smul_right, tensor_ket,
    tensor_ket]

lemma act_uR_diag (X : Op (Rg n)) (s : Qubits (Rg n) → ℂ) (hX : ∀ r, act X (ket r) = s r • ket r)
    (z : Qubits (sys n)) : act (uR X) (ket z) = s (z ∘ rgEmb n) • ket z := by
  rw [← embed_rgEmb]
  exact AA.act_embed_ket_of_diag (rgEmb n) s hX z

lemma act_ePi_Pl (r1 : Qubits (1 + n)) (rl : Qubits (SSOLCU.L n)) :
    act (SSOLCU.ePi (SSOLCU.Pl n)) (ket (Fin.append r1 rl)) =
      (if rl = 0 then -1 else 1 : ℂ) • ket (Fin.append r1 rl) := by
  rw [SSOLCU.expPiProj _ _ SSOLCU.Pl_mul_self, MCGATE.act_sub', act_smul, act_one,
    _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, SSOLCU.Pl, SSOLCU.P, ← tensor_ket,
    LTQLSP.act_kron, act_one_apply, act_proj_ket]
  split_ifs with h
  · rw [tensor_ket]
    module
  · rw [show tensor (ket r1) (0 : State (SSOLCU.L n)) = 0 by ext z; simp [tensor_apply],
      smul_zero, sub_zero, one_smul]


/-- A permutation of the basis of `Dr n` that keeps control and label, in block form. -/
lemma blk_perm (σ : Qubits (Dr n) → Qubits (Dr n)) {f : Fin 2 → Qubits 5 → Op (sys n)}
    (τ : Fin 2 → Qubits 5 → Qubits (sys n) → Qubits (sys n))
    (hσ : ∀ q l z, σ (Fin.append ![q] (Fin.append l z)) = Fin.append ![q] (Fin.append l (τ q l z)))
    (hf : ∀ q l z, act (f q l) (ket z) = ket (τ q l z)) : Blk (EXACTUNIV.perm σ) f := by
  apply Blk.of_ket
  intro q l z
  rw [tensor_ket, tensor_ket, MCGATE.act_perm_ket, hσ, hf, tensor_ket, tensor_ket]


end

end QCertBench.SSOORACLE
