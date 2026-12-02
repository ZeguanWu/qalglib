import QCertBench.CKSCHEB.Sanity

/-!
# CKSCHEB: (73)

CKS p. 18: with `U_T|0^t⟩|ψ⟩ = T|ψ⟩`, (72) `WⁿT|ψ⟩ = T𝒯_n(H)|ψ⟩ + |⊥_ψ⟩` (item WALKCHEB's `Eq72`) gives
`U_T†WⁿU_T|0^t⟩|ψ⟩ = |0^t⟩𝒯_n(H)|ψ⟩ + U_T†|⊥_ψ⟩`, and `U_T†|⊥_ψ⟩` has no `|0^t⟩` part: its overlap with
`|0^t⟩|y⟩` is `⟨T|y⟩, ⊥_ψ⟩ = 0`. The unitarity is `Sanity.walkBlock_mem_unitaryGroup`.
-/

namespace QCertBench.CKSCHEB

open QCertBench.CIRCUIT QCertBench.LCUNONUNIT Matrix
open QCertBench.QUBITIZATION (mv mv_apply mv_mul inner_mv act_eq_mv)
open scoped InnerProductSpace

noncomputable section

variable {s t : ℕ}

lemma embedState_add (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (a b : WALKCHEB.WalkSpace (Qubits s)) :
    embedState e (a + b) = embedState e a + embedState e b := by
  ext z
  simp [embedState]

lemma embedState_smul (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (c : ℂ)
    (a : WALKCHEB.WalkSpace (Qubits s)) : embedState e (c • a) = c • embedState e a := by
  ext z
  simp [embedState]

/-- `M` read through `e` acts as `M`. -/
lemma act_embedOp (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s))
    (M : Matrix (WALKCHEB.WalkIdx (Qubits s)) (WALKCHEB.WalkIdx (Qubits s)) ℂ) (v : WALKCHEB.WalkSpace (Qubits s)) :
    act (embedOp e M) (embedState e v) = embedState e (mv M v) := by
  rw [act_eq_mv]
  ext z
  simp only [mv_apply, embedOp, embedState, submatrix_apply, PiLp.toLp_apply]
  exact Equiv.sum_comp e (fun w => M (e z) w * v w)

/-- `e` keeps inner products. -/
lemma inner_embedState (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (a b : WALKCHEB.WalkSpace (Qubits s)) :
    ⟪embedState e a, embedState e b⟫_ℂ = ⟪a, b⟫_ℂ := by
  simp only [embedState, PiLp.inner_apply]
  exact Equiv.sum_comp e (fun w => ⟪a w, b w⟫_ℂ)

/-- **CKS (73).** -/
theorem eq73 : Eq73 := by
  intro s t e d A ν r h UT hUT hTI n hn
  refine ⟨Sanity.walkBlock_mem_unitaryGroup e h hUT n, fun φ => ?_⟩
  obtain ⟨χ, hχ, horth⟩ := WALKCHEB.statement.2.2.2.2.2.1 (Qubits s) d A ν r h n hn φ
  set T := WALKCHEB.isoT d A ν r
  set Hn := Polynomial.aeval (WALKCHEB.hamH d A) (Polynomial.Chebyshev.T ℂ (n : ℤ))
  have hUU : UTᴴ * UT = 1 := by
    have h1 := hUT
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h1
    exact h1
  have hback : ∀ ψ : State s, mv UTᴴ (embedState e (mv T ψ)) = tensor (ket 0) ψ := by
    intro ψ
    rw [← hTI ψ, act_eq_mv, ← mv_mul, hUU, Sanity.mv_one]
  refine ⟨mv UTᴴ (embedState e χ), ?_, ?_⟩
  · have h1 : act (walkBlock e UT d A ν r n) (tensor (ket 0) φ) =
        mv UTᴴ (mv (embedOp e (WALKCHEB.walkOp d A ν r ^ n)) (act UT (tensor (ket 0) φ))) := by
      rw [act_eq_mv, act_eq_mv, walkBlock, mv_mul, mv_mul]
    have h2 : mv (embedOp e (WALKCHEB.walkOp d A ν r ^ n)) (embedState e (mv T φ)) =
        embedState e (mv (WALKCHEB.walkOp d A ν r ^ n) (mv T φ)) := by
      rw [← act_eq_mv, act_embedOp]
    rw [h1, hTI φ, h2, hχ, embedState_add, Sanity.mv_add, hback, act_eq_mv]
  · ext z
    rw [measProj_apply]
    split_ifs with hz
    · have hz0 : (fun i => z (Fin.castAdd s i)) = (0 : Qubits t) := by
        funext i
        exact congrFun hz i
      have hk : ket z = tensor (ket 0) (ket (fun j => z (Fin.natAdd t j))) := by
        rw [QUBITIZATION.ket_eq_tensor, hz0]
      have hzero : ⟪ket z, mv UTᴴ (embedState e χ)⟫_ℂ = 0 := by
        rw [hk, ← inner_mv, ← act_eq_mv, hTI, inner_embedState]
        exact horth _
      rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul] at hzero
      simp [hzero]
    · simp
