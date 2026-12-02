import QCertBench.INTPICSIM.Interaction
import QCertBench.INTPICSIM.Round
import QCertBench.INTPICSIM.Rounds
import QCertBench.DYSONSIM.Main

/-!
# INTPICSIM: Lemma 6

The round program is item DYSONSIM's program at error `ε/L` for `H_I` on `[0, τ]`, `τ = t/L`, chosen from the
public data, followed by `e^{−iAτ}` (`roundProg`). For given `A`, `B` and oracles, DYSONSIM's `theorem3`
gives `‖W_seg − 𝒯[e^{−i∫₀^τ H_I}]‖ ≤ ε/L`, so the round's block is within `ε/L` of `e^{−iAτ}𝒯[⋯]`
(`‖e^{−iAτ}‖ = 1`). LW18 (12)–(13) for contractions give `ε` after `L` rounds, and item INTPIC's `Eq19`
identifies `(e^{−iAτ}𝒯[⋯])^L` with `e^{−i(A+B)t}`.
-/

namespace QCertBench.INTPICSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open QCertBench.INTPIC (interactionH interactionU schr)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **LW18 Lemma 6.** -/
theorem lemma6 : Lemma6 := by
  intro a s M L αA αB t ε hM hL hαB ht hτ hε
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hεL : 0 < ε / L := by positivity
  have hτ0 : 0 ≤ t / L := by positivity
  have hτ2 : t / L ≤ 1 / (2 * αB) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨P, hPcalls, hPq, hP⟩ := DYSONSIM.theorem3 a s M αB (t / L) (ε / L) hM hαB hτ0 hτ2 hεL
  refine ⟨roundProg P, fun i c => ?_, ?_, ?_⟩
  · refine (calls_roundProg P i c).trans ?_
    cases i <;> cases c <;> simp [hPcalls, roundCalls, DYSONSIM.simCalls, segOrder]
  · refine (queries_roundProg P).trans ?_
    rw [hPq]
    rfl
  · intro A B OH OA hA hB hAn hBn hMl hH hOA
    have hsim := hP (interactionH A B) OH (fun x _ => isHermitian_interactionH hA hB x)
      (regular_interactionH A B hτ0) (by rw [maxNorm_interactionH hA hB hτ0]; exact hBn)
      (mBound_of_le hA hB hτ0 hε hL hAn hBn hMl) hH (interactionU A B)
      (isEvolutionOn_interactionU A B (t / L))
    obtain ⟨hPu, hPn, -⟩ := hsim
    have hSA := INTPIC.schr_mem_unitary hA (t / L)
    have hQu : (roundProg P).eval (boxes OH OA) ∈ unitaryGroup (Qubits _) ℂ := by
      rw [eval_roundProg, hOA]
      exact Submonoid.mul_mem _ (embed_mem_unitaryGroup _ hSA) hPu
    -- one round is within `ε/L` of `e^{−iAτ}𝒯[⋯]`
    have hround : ‖block ((roundProg P).eval (boxes OH OA)) -
        schr A (t / L) * interactionU A B (t / L)‖ ≤ ε / L := by
      rw [block_roundProg, hOA, ← Matrix.mul_sub, DISCADIAB.norm_unitary_mul hSA]
      exact hPn
    -- the target of a round is the unitary `e^{−i(A+B)τ}`
    have hstep : schr A (t / L) * interactionU A B (t / L) = schr (A + B) (t / L) :=
      (INTPIC.eq18_all A B (t / L)).symm
    have hVu := INTPIC.schr_mem_unitary (hA.add hB) (t / L)
    have hpow := norm_pow_sub_pow_le (Y := schr A (t / L) * interactionU A B (t / L))
      (norm_block_le_one hQu)
      (by rw [hstep]; exact DISCADIAB.norm_unitary_le hVu) L
    have h19 := ((INTPIC.statement (Qubits s)).2.2.2.2 A B hA hB t L ht hL)
    refine simulatesInRounds_of_norm hQu (INTPIC.schr_mem_unitary (hA.add hB) t) ?_
    rw [h19.1, h19.2]
    calc ‖block ((roundProg P).eval (boxes OH OA)) ^ L -
          (schr A (t / L) * interactionU A B (t / L)) ^ L‖
        ≤ L * ‖block ((roundProg P).eval (boxes OH OA)) -
            schr A (t / L) * interactionU A B (t / L)‖ := hpow
      _ ≤ L * (ε / L) := mul_le_mul_of_nonneg_left hround hLR.le
      _ = ε := by field_simp

end

end QCertBench.INTPICSIM
