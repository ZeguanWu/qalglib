import QAlgLib.LIUSELECT.Approx3

/-!
# LIUSELECT, part 3: the four queries of Lemma 7 to error `η` (proof)

Liu26 p. 17 ("Compilation"): `U_K = F_S Π SELECT F_S`. The Hadamard layers are Clifford. `Π` is
compiled exactly by two Boolean lookups of `q` (Lemma 1, item BOOLORCL) around a swap, as in
part 2. `SELECT` is a uniformly controlled unitary on `log₂(Dm)` address qubits and `1 + log₂ b`
target qubits, compiled by Lemma 2 (Tan's Lemma 4.3, item TANUCU) to error `η`. For the singly
controlled query (p. 19: "condition both `SELECT` and `Π` on the control qubit, leaving the two
Hadamard layers unconditional") the control joins the addresses of the lookup and of Lemma 2.

* `epsApprox_mul`: two programs one after the other (item CTMODEL's composition rule).
* `controlled_uK3`: the controlled query as the four factors.
* `epsApprox_layer`, `epsApprox_ctrlPerm`, `epsApprox_ctrlSelect`: the factors.
* `epsApprox_ctrl_uK`: the controlled query to error `η`.
* `four_queries`: from a program for the controlled query, programs for `U_K`, `U_K†` and the
  controlled `U_K†`, with the same T-count and error and one more ancilla (the adjoint program, and
  the control set to `|1⟩` on a clean ancilla, `Approx3`).
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **Two programs one after the other** (item CTMODEL's composition, Liu26 p. 3): the errors and
the T-counts add, on the same ancillas. -/
theorem epsApprox_mul {n m : ℕ} {U₁ U₂ : Op n} {ε₁ ε₂ : ℝ} {ℓ₁ ℓ₂ : ℕ}
    (hU₁ : U₁ ∈ unitaryGroup (Qubits n) ℂ) (h₁ : EpsApprox U₁ ε₁ ℓ₁ m)
    (h₂ : EpsApprox U₂ ε₂ ℓ₂ m) : EpsApprox (U₂ * U₁) (ε₁ + ε₂) (ℓ₁ + ℓ₂) m := by
  obtain ⟨C₁, hT₁, hC₁⟩ := h₁
  obtain ⟨C₂, hT₂, hC₂⟩ := h₂
  refine ⟨C₁ ++ C₂, by rw [tCount_append, hT₁, hT₂], ?_⟩
  rw [progOp_append]
  exact implementsWithin_mul (norm_le_one_of_unitary (progOp_mem_unitaryGroup C₂))
    (norm_le_one_of_unitary hU₁) hC₁ hC₂

section Query

variable {σ β τ : ℕ}

/-- **The controlled query as four factors** (Liu26 p. 19: the Hadamard layers unconditional). -/
lemma controlled_uK3 (V : Qubits σ → Qubits β → Op (1 + τ))
    (q : Qubits σ × Qubits β → Qubits σ × Qubits β) :
    controlled (uK V q) =
      embed (Fin.natAddEmb 1) (layerS σ β τ) *
        (controlled (permSB τ q) *
          (controlled (selectOp V) * embed (Fin.natAddEmb 1) (layerS σ β τ))) := by
  rw [uK, mul_assoc (layerS σ β τ) (permSB τ q), QUBSIM.controlled_conj (layerS_mul_self σ β τ),
    ← controlled_mul]
  simp only [mul_assoc]

/-- The Hadamard layer is Clifford: exact with no `T` letter. -/
lemma epsApprox_layer (σ β τ M : ℕ) :
    EpsApprox (embed (Fin.natAddEmb 1) (layerS σ β τ)) 0 0 M := by
  have h := (relabel_claim.2.2 _ (1 + ((σ + 1) + (β + τ))) M M (Fin.natAddEmb 1) _ 0 0 le_rfl).1
    (epsApprox_clifford (layerProg σ β τ) (tCount_layerProg σ β τ) M)
  rwa [progOp_layerProg] at h

/-- **The controlled `Π` exactly** (Liu26 pp. 17 and 19): the lookup of the address map with the
control as an address bit, the swap, the lookup again (part 2's `maps_perm9`), with the lookup's
work qubits as ancillas; T-count twice the lookup's. -/
theorem epsApprox_ctrlPerm {q : Qubits σ × Qubits β → Qubits σ × Qubits β}
    (hq : ∀ p, q (q p) = p) {AP : Type} [Fintype AP] {ℓP : ℕ}
    (hLP : ∀ (f : Qubits (1 + (σ + β)) → Qubits (1 + (σ + β))) (N : ℕ)
      (w : Fin (1 + (σ + β)) ⊕ Fin (1 + (σ + β)) ⊕ AP → Fin N), Function.Injective w →
      ∃ C : Program N, tCount C = ℓP ∧ ∀ y : Qubits N, (∀ a, y (w (.inr (.inr a))) = 0) →
        Maps C y (y + ∑ j, (Pi.single (w (.inr (.inl j))) (f (fun i => y (w (.inl i))) j) :
          Qubits N)))
    {M : ℕ} (hM : Fintype.card (Wk9 σ β AP Empty) + 1 ≤ M) :
    EpsApprox (controlled (permSB τ q)) 0 (2 * ℓP) M := by
  obtain ⟨LP, hLPt, hLPm⟩ := hLP (piX q) _
    (wP9 (σ := σ) (β := β) (τ := τ) (B := 0) (wc := 0) (AP := AP) (AF := Empty)) wP9_inj
  have hmaps := fun z => maps_perm9 (σ := σ) (β := β) (τ := τ) (B := 0) (wc := 0) (AP := AP)
    (AF := Empty) (piX q) (piX_invol hq) LP (fun Y hY => hLPm Y hY) z 0
  have h1 := epsApprox_permOp9 (π := permPi (τ := τ) (piX q)) hmaps
  rw [tCount_perm9, hLPt] at h1
  have h2 := (relabel_claim.2.2 _ _ _ M (eqC σ β τ).toEmbedding _ 0 (2 * ℓP) (by omega)).1 h1
  rwa [← relOp_eq_embed, relOp_perm] at h2

/-- **The controlled `SELECT` to error `η`** (Liu26 Lemma 2 = Tan's Lemma 4.3, with the control as
an address bit): the uniformly controlled unitary with `1 + log₂(Dm)` control qubits and
`1 + log₂ b` target qubits, `V_{u,J}` at control `1` and the identity at control `0`. -/
theorem epsApprox_ctrlSelect {C₀ : ℝ}
    (hC₀ : ∀ c k : ℕ, 1 ≤ c → 1 ≤ k → ∀ V : Qubits c → Op k,
      (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ ℓ M : ℕ, TanApprox (RECURSIVECSD.ucOp V) ε ℓ 1 M ∧
          (ℓ : ℝ) ≤ C₀ * TANUCU.ucuBound (c + k) k ε ∧ (M : ℝ) ≤ C₀ * TANUCU.ucuBound (c + k) k ε)
    {V : Qubits σ → Qubits β → Op (1 + τ)} (hV : ∀ u J, V u J ∈ unitaryGroup (Qubits (1 + τ)) ℂ)
    {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ ℓ M : ℕ, (ℓ : ℝ) ≤ C₀ * TANUCU.ucuBound ((1 + (σ + β)) + (1 + τ)) (1 + τ) η ∧
      (M : ℝ) ≤ C₀ * TANUCU.ucuBound ((1 + (σ + β)) + (1 + τ)) (1 + τ) η ∧
      ∀ M' : ℕ, 1 + M ≤ M' → EpsApprox (controlled (selectOp V)) η ℓ M' := by
  obtain ⟨ℓ, M, hA, hℓ, hM⟩ := hC₀ (1 + (σ + β)) (1 + τ) (by omega) (by omega)
    (fun x => if ctlOf x = 1 then V (uOf x) (jOf x) else 1)
    (fun x => by
      split_ifs
      · exact hV _ _
      · exact one_mem _) η h0 h1
  refine ⟨ℓ, M, hℓ, hM, fun M' hM' => ?_⟩
  have hE := (ancillaCount_claim _ _ _ _ _).2 ⟨1, M, rfl, hA⟩
  rw [← selOp_eq_ucOp] at hE
  have h2 := (relabel_claim.2.2 _ _ _ M' (eqC σ β τ).toEmbedding _ η ℓ hM').1 hE
  rwa [← relOp_eq_embed,
    relOp_selOp V (fun x => if ctlOf x = 1 then V (uOf x) (jOf x) else 1)
      (fun c u J => by simp)] at h2

/-- **The controlled query to error `η`**: the four factors on the same ancillas. -/
theorem epsApprox_ctrl_uK {V : Qubits σ → Qubits β → Op (1 + τ)}
    {q : Qubits σ × Qubits β → Qubits σ × Qubits β}
    (hV : ∀ u J, V u J ∈ unitaryGroup (Qubits (1 + τ)) ℂ) (hq : ∀ p, q (q p) = p)
    {η : ℝ} {ℓP ℓS M : ℕ} (hP : EpsApprox (controlled (permSB τ q)) 0 ℓP M)
    (hS : EpsApprox (controlled (selectOp V)) η ℓS M) :
    EpsApprox (controlled (uK V q)) η (ℓS + ℓP) M := by
  have hLu : embed (Fin.natAddEmb 1) (layerS σ β τ) ∈
      unitaryGroup (Qubits (1 + ((σ + 1) + (β + τ)))) ℂ :=
    embed_mem_unitaryGroup _ (layerS_mem σ β τ)
  have hSu := controlled_mem_unitaryGroup (selectOp_mem hV)
  have hPu := controlled_mem_unitaryGroup (permSB_mem (τ := τ) hq)
  have h1 := epsApprox_mul hLu (epsApprox_layer σ β τ M) hS
  have h2 := epsApprox_mul (mul_mem hSu hLu) h1 hP
  have h3 := epsApprox_mul (mul_mem hPu (mul_mem hSu hLu)) h2 (epsApprox_layer σ β τ M)
  have e1 : (0 : ℝ) + η + 0 + 0 = η := by ring
  have e2 : 0 + ℓS + ℓP + 0 = ℓS + ℓP := by omega
  rw [e1, e2] at h3
  rw [controlled_uK3]
  exact h3

end Query

/-- **The four queries from the controlled one**: `U` (the control set to `|1⟩`), `U†` (the same
for the adjoint program), `controlled U` and `controlled U†` (the adjoint program), each with the
same T-count and error and one more ancilla. -/
theorem four_queries {N m : ℕ} {U : Op N} {ε : ℝ} {ℓ : ℕ} (hU : U ∈ unitaryGroup (Qubits N) ℂ)
    (h : EpsApprox (controlled U) ε ℓ m) :
    EpsApprox U ε ℓ (1 + m) ∧ EpsApprox Uᴴ ε ℓ (1 + m) ∧ EpsApprox (controlled U) ε ℓ (1 + m) ∧
      EpsApprox (controlled Uᴴ) ε ℓ (1 + m) := by
  have hUa : Uᴴ ∈ unitaryGroup (Qubits N) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have hadj : EpsApprox (controlled Uᴴ) ε ℓ m := by
    have h' := epsApprox_adj (controlled_mem_unitaryGroup hU) h
    rwa [controlled_conjTranspose] at h'
  exact ⟨epsApprox_uncontrol hU h, epsApprox_uncontrol hUa hadj,
    epsApprox_more (Nat.le_add_left m 1) h, epsApprox_more (Nat.le_add_left m 1) hadj⟩

end

end QAlgLib.LIUSELECT
