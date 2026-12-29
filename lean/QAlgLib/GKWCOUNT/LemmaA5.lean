import QAlgLib.GKWCOUNT.Trim

/-!
# GKWCOUNT, part 1: Lemma A.5 (GKW24 p. 35, proof §A.1 pp. 36–37)

The assembly of the proof: the normal form (100), (101), and the trimming (102)–(108) of `Trim.lean`.
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open QAlgLib.DENSITY (kron)

noncomputable section

/-! ## Lemma A.5 -/

/-- **GKW24 Lemma A.5** (p. 35; proof pp. 36–37). -/
theorem lemmaA5 : LemmaA5 := by
  intro n m ι φ ψ C' hC' _hφ hψ h
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_mem _, fun i => (IsEmpty.false i).elim⟩
  -- (100): the normal form of `Stab({|ψ_λ⟩})`
  obtain ⟨r, Cψ, -, hZ, hmask⟩ := normal_form hψ i₀
  have hη : ∀ i, ‖act (cliffordOp Cψ) (ψ i)‖ = 1 := fun i => by
    rw [show cliffordOp Cψ = ((uC Cψ : UOp n) : Op n) from rfl, uOp_act_norm, hψ]
  -- (101): `C'' = (C_ψ ⊗ I_m) C'`
  obtain ⟨Lψ, hLψ, hLψc⟩ : ∃ L : UOp (n + m), (L : Op (n + m)) = kron ((uC Cψ : UOp n) : Op n) (1 : Op m) ∧
      L ∈ cliffordGroup (n + m) :=
    ⟨⟨kron ((uC Cψ : UOp n) : Op n) (1 : Op m), kron_mem_unitaryGroup (uC Cψ).2 (one_mem _)⟩, rfl,
      kron_clifford_one (q := m) (uC_mem Cψ)⟩
  have h'' : ∀ i, tensor (act (cliffordOp Cψ) (ψ i)) (ketZero m) =
      act ((Lψ * C' : UOp (n + m)) : Op (n + m)) (tensor (φ i) (ketZero m)) := by
    intro i
    rw [coe_uMul, act_mul_apply, ← h i, hLψ, coe_uC, act_kron, act_one_apply]
  -- (102)–(108)
  obtain ⟨C₀, hC₀, hC₀φ⟩ := trim (ξ := φ) (η := fun i => act (cliffordOp Cψ) (ψ i)) i₀ hη hZ hmask m
    (Lψ * C') (mul_mem hLψc hC') h''
  -- `C = C_ψ† C̃`
  refine ⟨(uC Cψ)⁻¹ * C₀, mul_mem (inv_mem (uC_mem Cψ)) hC₀, fun i => ?_⟩
  rw [coe_uMul, act_mul_apply, ← hC₀φ i, ← coe_uC Cψ, act_inv_act]

end

end QAlgLib.GKWCOUNT
