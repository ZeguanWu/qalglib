import QCertBench.QSP.Block
import QCertBench.QSP.Spectral

/-!
# QSP: main theorem

`statement : Statement`: `Transduction` (`transduction`, in `Circuit`), `Spectral` (`spectral`, in
`Spectral`), `Cost` (`cost`, in `Circuit`) and `Theorem2` (`theorem2`, below), which joins
`core` (in `Core`) to the program (`evalAt_program`, in `Circuit`) and postselection (`Block`).
-/

namespace QCertBench.QSP

open QCertBench.CIRCUIT

/-- **Low–Chuang Theorem 2**, with the phases existing rather than "efficiently computed". -/
theorem theorem2 : Theorem2 := by
  intro N hN _ a c ε
  obtain ⟨φ, hφ⟩ := core hN a c ε
  refine ⟨φ, fun h ht happ => ?_⟩
  have h0 : h 0 = 0 := by
    have := ht.1 0
    rw [neg_zero] at this
    linarith
  obtain ⟨herr, hsucc⟩ := hφ h (by simp [h0]) happ
  have hε : 0 ≤ ε := (norm_nonneg _).trans (happ 0)
  refine ⟨herr, hsucc, fun k W u θ _ hdec => ?_⟩
  have hV := hatV_eq (u := u) θ φ
  refine ⟨evalAt_program hN hdec φ, ?_, fun ψ hψ => ?_⟩
  · rw [hV, plusBlock_diagSum]
  · have hblock : plusBlock (hatV u θ φ) =
        ∑ l, plusEntry (qspSeq φ (θ l)) • SVD.outer (u l) (u l) := by
      rw [hV, plusBlock_diagSum]
    have hm : measProj (ancWire k) ![0] (preMeasure (hatV u θ φ) ψ) =
        tensor (ket ![0]) (act (plusBlock (hatV u θ φ)) ψ) := by
      rw [hV]
      exact measProj_preMeasure u _ ψ
    refine ⟨hm, ?_, ?_⟩
    · rw [prob, hm, norm_tensor, norm_ket, one_mul, hblock]
      exact le_norm_sq_act_diag u hψ fun l => hsucc (θ l)
    · have hdiff : plusBlock (hatV u θ φ) - vIdeal u θ h =
          ∑ l, (plusEntry (qspSeq φ (θ l)) - Complex.exp (Complex.I * (h (θ l) : ℂ))) •
            SVD.outer (u l) (u l) := by
        rw [hblock, vIdeal, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => (sub_smul _ _ _).symm
      rw [hdiff]
      exact norm_act_diag_le u hψ (by positivity) fun l => herr (θ l)

/-- The statement of item `QSP`. -/
theorem statement : Statement :=
  ⟨transduction, spectral, cost, theorem2⟩

end QCertBench.QSP
