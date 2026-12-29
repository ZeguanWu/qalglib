import QAlgLib.CTMODEL.Compose

/-!
# CTMODEL: counting ancillas (proof)

* `ancillaCount_claim` (issue USYN-10): one program on `n + m` wires that implements `U` to error
  `ε` is the same as Tan25's two stages, a unitary `V` on `n + m₁` qubits that implements `U` to
  error `ε` and has an exact implementation with `m₂` further clean ancillas, `m₁ + m₂ = m`.
  Forward: `m₁ = m`, `m₂ = 0`, `V` the program's operator. Backward: the exact program, with its
  wires regrouped from `(n + m₁) + m₂` to `n + (m₁ + m₂)`.
-/

namespace QAlgLib.CTMODEL

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

/-! ## No ancilla -/

lemma append_nil {k : ℕ} (x : Qubits k) : Fin.append x (0 : Qubits 0) = x := by
  rw [Fin.append_right_nil _ _ rfl]
  rfl

lemma J_zero (k : ℕ) : J k 0 = (1 : Op k) := by
  ext z x
  rw [J_apply, append_nil, Matrix.one_apply]

lemma exactImpl_self {k : ℕ} (C : Program (k + 0)) : ExactImpl C (progOp C) := by
  rw [ExactImpl, MCGATE.cleanImpl_iff_J]
  show progOp C * J k 0 = J k 0 * progOp C
  rw [J_zero, Matrix.mul_one, Matrix.one_mul]

/-! ## Regrouping wires -/

/-- Products of reindexed rectangular matrices (Mathlib's `submatrix_mul_equiv`). -/
lemma reindex_mul_reindex' {l m o l' m' o' : Type*} [Fintype m] [Fintype m'] (e₁ : l ≃ l')
    (e₂ : m ≃ m') (e₃ : o ≃ o') (M : Matrix l m ℂ) (N : Matrix m o ℂ) :
    reindex e₁ e₂ M * reindex e₂ e₃ N = reindex e₁ e₃ (M * N) := by
  simp only [reindex_apply]
  exact submatrix_mul_equiv M N _ _ _

/-- Reindexing the rows is norm-contractive. -/
lemma norm_reindex_left_le {a b c : ℕ} (eQ : Qubits a ≃ Qubits b)
    (Y : Matrix (Qubits a) (Qubits c) ℂ) : ‖reindex eQ (Equiv.refl _) Y‖ ≤ ‖Y‖ := by
  set Q : Matrix (Qubits b) (Qubits a) ℂ := reindex eQ (Equiv.refl _) (1 : Op a) with hQdef
  have hQY : reindex eQ (Equiv.refl _) Y = Q * Y := by
    have := reindex_mul_reindex' eQ (Equiv.refl (Qubits a)) (Equiv.refl (Qubits c)) (1 : Op a) Y
    rw [reindex_refl_refl, Matrix.one_mul] at this
    rw [hQdef, this]
  have hQ : Qᴴ * Q = 1 := by
    rw [hQdef, conjTranspose_reindex, conjTranspose_one, reindex_mul_reindex', Matrix.one_mul,
      reindex_refl_refl]
  have hn : ‖Q‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self Q
    rw [hQ, CStarRing.norm_one] at h
    nlinarith [norm_nonneg Q]
  rw [hQY]
  calc ‖Q * Y‖ ≤ ‖Q‖ * ‖Y‖ := l2_opNorm_mul _ _
    _ ≤ 1 * ‖Y‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = ‖Y‖ := one_mul _

/-- `|x⟩|0^{m₁+m₂}⟩` regrouped is `(|x⟩|0^{m₁}⟩)|0^{m₂}⟩`. -/
lemma append_zero_assoc {n m₁ m₂ : ℕ} (x : Qubits n) :
    (Fin.append x (0 : Qubits (m₁ + m₂))) ∘ (finCongr (Nat.add_assoc n m₁ m₂)) =
      Fin.append (Fin.append x (0 : Qubits m₁)) (0 : Qubits m₂) := by
  funext i
  simp only [Function.comp_apply, MCGATE.append_apply_val, finCongr_apply, Fin.val_cast,
    Pi.zero_apply]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | omega

theorem ancillaCount_claim : AncillaCount := by
  intro n U ε ℓ m
  constructor
  · rintro ⟨C, hC, hCi⟩
    exact ⟨m, 0, rfl, progOp C, progOp_mem_unitaryGroup C, hCi, C, hC, exactImpl_self C⟩
  · rintro ⟨m₁, m₂, rfl, V, _, hVi, C, hC, hCi⟩
    set e := finCongr (Nat.add_assoc n m₁ m₂)
    refine ⟨Circuit.mapWires e.toEmbedding C, by rw [tCount_mapWires, hC], ?_⟩
    rw [progOp_mapWires, implementsWithin_iff_norm]
    rw [implementsWithin_iff_norm] at hVi
    have hK : progOp C * J (n + m₁) m₂ = J (n + m₁) m₂ * V :=
      (MCGATE.cleanImpl_iff_J ctMat C V).1 hCi
    set eQ : Qubits (n + m₁ + m₂) ≃ Qubits (n + (m₁ + m₂)) := e.arrowCongr (Equiv.refl (Fin 2))
    have hE : embed e.toEmbedding (progOp C) = reindex eQ eQ (progOp C) := by
      ext z y
      rw [MCGATE.embed_finCongr_apply, reindex_apply, submatrix_apply]
      rfl
    have hJ : J n (m₁ + m₂) = reindex eQ (Equiv.refl _) (J (n + m₁) m₂ * J n m₁) := by
      ext z x
      simp only [reindex_apply, submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
      rw [MCGATE.mul_J_apply, J_apply, J_apply]
      have hiff : eQ.symm z = Fin.append (Fin.append x 0) 0 ↔ z = Fin.append x 0 := by
        rw [← append_zero_assoc x]
        exact e.surjective.injective_comp_right.eq_iff
      by_cases hz : z = Fin.append x 0
      · rw [if_pos hz, if_pos (hiff.2 hz)]
      · rw [if_neg hz, if_neg (mt hiff.1 hz)]
    have hsub : ∀ A B : Matrix (Qubits (n + m₁ + m₂)) (Qubits n) ℂ,
        reindex eQ (Equiv.refl _) (A - B) =
          reindex eQ (Equiv.refl _) A - reindex eQ (Equiv.refl _) B := by
      intro A B
      ext z x
      rfl
    have hmulR : ∀ X : Matrix (Qubits (n + m₁ + m₂)) (Qubits n) ℂ,
        reindex eQ (Equiv.refl _) X * U = reindex eQ (Equiv.refl _) (X * U) := by
      intro X
      have := reindex_mul_reindex' eQ (Equiv.refl (Qubits n)) (Equiv.refl (Qubits n)) X U
      rwa [reindex_refl_refl] at this
    have key : embed e.toEmbedding (progOp C) * J n (m₁ + m₂) - J n (m₁ + m₂) * U =
        reindex eQ (Equiv.refl _) (J (n + m₁) m₂ * (V * J n m₁ - J n m₁ * U)) := by
      rw [hE, hJ, reindex_mul_reindex', hmulR, ← hsub, ← Matrix.mul_assoc, hK]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
    rw [key]
    calc ‖reindex eQ (Equiv.refl _) (J (n + m₁) m₂ * (V * J n m₁ - J n m₁ * U))‖
        ≤ ‖J (n + m₁) m₂ * (V * J n m₁ - J n m₁ * U)‖ := norm_reindex_left_le _ _
      _ ≤ ‖J (n + m₁) m₂‖ * ‖V * J n m₁ - J n m₁ * U‖ := l2_opNorm_mul _ _
      _ ≤ 1 * ε := mul_le_mul (norm_J_le _ _) hVi (norm_nonneg _) zero_le_one
      _ = ε := one_mul _

end

end QAlgLib.CTMODEL
