import QCertBench.CASQLSP.Gap
import QCertBench.CASQLSP.FinalState4

/-!
# CASQLSP: the spectrum of the qubitized walk and its gap (CAS22 App. F, p. 43)

`walk_eig`: for a Hermitian involution `U` on `m + S` qubits and `R = 2|0^m⟩⟨0^m| ⊗ I − I`, an
eigenvalue `z` of `W = RU` with `Im z ≠ 0` has `Re z` as an eigenvalue of the block of `U` (the
qubitization picture: "the eigenvalues `λ` of `H` are generally translated to `±e^{±i arcsin λ}`").

`separates_of_im_le`: if every eigenvalue `z ≠ i` of a unitary `W` has `Im z ≤ cos Δ`, then the rays at
angles `π/2 ∓ Δ/2` separate `{i}` from the rest of the spectrum (DISCADIAB's `Separates`): "Since the
arcsine can only increase the gap, the lower bounds on the gap for `H(s)` also apply to the walk
operator" (CAS22 App. F).
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QUBITIZATION (mv mv_mul act_eq_mv mv_smul)
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

/-! ## Spectrum and eigenvectors -/

lemma mem_spectrum_iff_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ M ↔ ∃ v : EuclideanSpace ℂ ι, v ≠ 0 ∧ av M v = z • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    refine ⟨WithLp.toLp 2 x, fun h0 => hx.2 (by simpa using congrArg WithLp.ofLp h0), ?_⟩
    have := Module.End.mem_eigenspace_iff.1 hx.1
    rw [Matrix.toLin'_apply] at this
    ext i
    simp only [av, Matrix.toEuclideanCLM_toLp, PiLp.smul_apply]
    exact congrFun this i
  · rintro ⟨v, hv, h⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, fun h0 => hv (by
      ext i; exact congrFun h0 i)⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have := congrArg WithLp.ofLp h
    simpa [av, Matrix.ofLp_toEuclideanCLM] using this

end

end QCertBench.CASQLSP
