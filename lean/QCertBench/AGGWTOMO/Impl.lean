import QCertBench.AGGWTOMO.Cor9d

/-!
# AGGWTOMO: the block-encoding of Proposition 22 as a program calling `U`

Proposition 22's block-encoding is `Ŵ = reOp ζ W₆` (Lemma 3's combination of `W₆` and `W₆†`) with
`W₆ = (I₁ ⊗ V†)(SWAP ⊗ I)(I₁ ⊗ U')`, `U' = I₁ ⊗ U` (Lemma 6). Corollary 9's program calls `Ŵ`
controlled, so `U` must be called with two controls. Here:
* `sel2 X Y = |0⟩⟨0| ⊗ X + |1⟩⟨1| ⊗ Y` and its algebra;
* `what_factor`: `Ŵ = G₃ A₁ G₂ A₀ G₁` with fixed unitaries `Gᵢ` and the conditional layers
  `A₀ = Π₁ + Π₀Ṽ_U`, `A₁ = Π₀ + Π₁Ṽ_{U†}` (`U` on the state wires when the index qubit is `0`,
  `U†` when it is `1`);
* `tkt`: with one more ancilla `e` (last wire), `T_b K T_b` acts on `|u⟩|0⟩` as the conditional
  layer: `T_b` flips `e` when the index qubit is `b`, and `K` is one call of controlled `U` with
  control `e`.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ## `sel2` -/

section Sel2

variable {n : ℕ}

/-- `|0⟩⟨0| ⊗ X + |1⟩⟨1| ⊗ Y`: LCUEXACT's `select` of two operators on one index qubit. -/
def sel2 (X Y : Op n) : Op (1 + n) :=
  LCUEXACT.select 1 ![X, Y]

lemma sel2_eq (X Y : Op n) :
    sel2 X Y = reindex (Fin.appendEquiv 1 n) (Fin.appendEquiv 1 n)
      (proj ![0] ⊗ₖ X + proj ![1] ⊗ₖ Y) := by
  have h0 : LCUEXACT.selOp ![X, Y] (![0] : Qubits 1) = X := by
    rw [LCUEXACT.selOp, dif_pos (by rw [toNat_vec1]; decide)]
    show ![X, Y] _ = ![X, Y] 0
    congr 1
  have h1 : LCUEXACT.selOp ![X, Y] (![1] : Qubits 1) = Y := by
    rw [LCUEXACT.selOp, dif_pos (by rw [toNat_vec1]; decide)]
    show ![X, Y] _ = ![X, Y] 1
    congr 1
  rw [sel2, LCUEXACT.select, ← qubit1Equiv.sum_comp, Fin.sum_univ_two, qubit1Equiv_apply,
    qubit1Equiv_apply, h0, h1]

lemma sel2_mul (A B C D : Op n) : sel2 A B * sel2 C D = sel2 (A * C) (B * D) := by
  rw [sel2_eq, sel2_eq, sel2_eq, reindex_mul_reindex, add_mul, mul_add, mul_add,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    proj_mul_self, proj_mul_self, proj_mul_proj_of_ne vec1_zero_ne_one,
    proj_mul_proj_of_ne vec1_zero_ne_one.symm, zero_kronecker, zero_kronecker, add_zero, zero_add]

lemma sel2_add (A B C D : Op n) : sel2 A B + sel2 C D = sel2 (A + C) (B + D) := by
  rw [sel2_eq, sel2_eq, sel2_eq]
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.add_apply, kroneckerMap_apply]
  ring

lemma sel2_one : sel2 (1 : Op n) 1 = 1 := by
  rw [sel2_eq, ← Matrix.add_kronecker, proj_zero_add_proj_one, one_kronecker_one, reindex_apply,
    submatrix_one_equiv]

lemma sel2_same (X : Op n) : sel2 X X = embed (Fin.natAddEmb 1) X := by
  rw [sel2_eq, ← Matrix.add_kronecker, proj_zero_add_proj_one, embed_natAddEmb]

lemma sel2_mem {X Y : Op n} (hX : X ∈ unitaryGroup (Qubits n) ℂ)
    (hY : Y ∈ unitaryGroup (Qubits n) ℂ) : sel2 X Y ∈ unitaryGroup (Qubits (1 + n)) ℂ := by
  refine LCUEXACT.select_mem_unitaryGroup fun i => ?_
  fin_cases i
  · exact hX
  · exact hY

end Sel2

/-! ## The factors of `Ŵ` -/

section Factor

variable {m s : ℕ}

lemma ctrlLast_const {k : ℕ} (X : Op k) :
    ctrlLast (fun _ : Qubits s => X) = embed (Fin.castAddEmb s) X := by
  rw [ctrlLast_eq, embed_castAddEmb]
  congr 1
  rw [← sum_proj (m := s)]
  ext i j
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- `I₁ ⊗ U` on the flag qubit and the `m` state qubits (Proposition 22's `U' = I ⊗ U`). -/
def flagU (U : Op m) : Op (1 + m) :=
  embed (Fin.natAddEmb 1) U

/-- The state wires inside Lemma 6's register `(1 + (1 + m)) + s`: wires `2, …, m + 1`. -/
def idx6 (m s : ℕ) : Fin m ↪ Fin ((1 + (1 + m)) + s) :=
  (Fin.natAddEmb 1).trans ((Fin.castAddEmb s).trans (tailWires m s))

/-- Lemma 6's operator for Proposition 22: `U_x = I₁ ⊗ U`, `V_x = FV x`. -/
def W6 (U : Op m) (FV : Qubits s → Op (1 + m)) : Op ((1 + (1 + m)) + s) :=
  lemma6Op (fun _ => flagU U) FV

/-- The fixed part `(I₁ ⊗ V†)(SWAP ⊗ I)` of `W₆`. -/
def F6 (FV : Qubits s → Op (1 + m)) : Op ((1 + (1 + m)) + s) :=
  embed (tailWires m s) (ctrlLast FV)ᴴ * embed (swapWires m s) swapMat

lemma W6_eq (U : Op m) (FV : Qubits s → Op (1 + m)) :
    W6 U FV = F6 FV * embed (idx6 m s) U := by
  rw [W6, lemma6Op, F6, ctrlLast_const, flagU, embed_embed, embed_embed]
  rfl

/-- **Proposition 22's block-encoding** `Ŵ = reOp ζ W₆`. -/
def What (ζ : ℂ) (U : Op m) (FV : Qubits s → Op (1 + m)) : Op (1 + (1 + (1 + m)) + s) :=
  reOp ζ (W6 U FV)

/-- The wires of `1 + (a + s)` qubits as the wires of `1 + a + s` qubits. -/
abbrev assocW (m s : ℕ) : Fin (1 + ((1 + (1 + m)) + s)) ↪ Fin (1 + (1 + (1 + m)) + s) :=
  BELINCOMB.assocWires 1 (1 + (1 + m)) s

/-- The index qubit is `b`: `Π₀` and `Π₁`. -/
def piZero (m s : ℕ) : Op (1 + (1 + (1 + m)) + s) :=
  embed (assocW m s) (sel2 1 0)

def piOne (m s : ℕ) : Op (1 + (1 + (1 + m)) + s) :=
  embed (assocW m s) (sel2 0 1)

/-- `V` on the state wires of `Ŵ`'s register. -/
def vTil (V : Op m) : Op (1 + (1 + (1 + m)) + s) :=
  embed (assocW m s) (sel2 (embed (idx6 m s) V) (embed (idx6 m s) V))

lemma what_factor (ζ : ℂ) (U : Op m) (FV : Qubits s → Op (1 + m)) :
    What ζ U FV =
      embed (BELINCOMB.indexWires 1 (1 + (1 + m)) s) (pairL ζ)ᴴ *
        (piZero m s + piOne m s * vTil Uᴴ) *
        embed (assocW m s) (sel2 (F6 FV) (F6 FV)ᴴ) *
        (piOne m s + piZero m s * vTil U) *
        embed (BELINCOMB.indexWires 1 (1 + (1 + m)) s) pairR := by
  have h0 : piZero m s + piOne m s * vTil (s := s) Uᴴ = embed (assocW m s) (sel2 1 (embed (idx6 m s) U)ᴴ) := by
    rw [piZero, piOne, vTil, ← embed_mul, ← embed_add, sel2_mul, sel2_add, embed_conjTranspose]
    simp
  have h1 : piOne m s + piZero m s * vTil (s := s) U = embed (assocW m s) (sel2 (embed (idx6 m s) U) 1) := by
    rw [piZero, piOne, vTil, ← embed_mul, ← embed_add, sel2_mul, sel2_add]
    simp
  rw [h0, h1, What, reOp, BELINCOMB.encOp]
  have hsel : LCUEXACT.select 1 ![W6 U FV, (W6 U FV)ᴴ] =
      sel2 1 (embed (idx6 m s) U)ᴴ * sel2 (F6 FV) (F6 FV)ᴴ * sel2 (embed (idx6 m s) U) 1 := by
    rw [sel2_mul, sel2_mul, W6_eq, conjTranspose_mul]
    simp [sel2]
  rw [hsel, embed_mul, embed_mul]
  simp only [Matrix.mul_assoc]

lemma piZero_add_piOne : piZero m s + piOne m s = 1 := by
  rw [piZero, piOne, ← embed_add, sel2_add]
  simp [sel2_one, embed_one]

lemma piZero_mul_self : piZero m s * piZero m s = piZero m s := by
  rw [piZero, ← embed_mul, sel2_mul]
  simp

lemma piOne_mul_self : piOne m s * piOne m s = piOne m s := by
  rw [piOne, ← embed_mul, sel2_mul]
  simp

lemma vTil_comm_piZero (V : Op m) : piZero m s * vTil V = vTil V * piZero m s := by
  rw [piZero, vTil, ← embed_mul, ← embed_mul, sel2_mul, sel2_mul]
  simp

lemma vTil_comm_piOne (V : Op m) : piOne m s * vTil V = vTil V * piOne m s := by
  rw [piOne, vTil, ← embed_mul, ← embed_mul, sel2_mul, sel2_mul]
  simp

end Factor

end

end QCertBench.AGGWTOMO
