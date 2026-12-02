import QCertBench.SSOORACLE.Blk
import QCertBench.SSOLCU.Eq48

/-!
# SSOORACLE: the select as a product of factors (operator algebra)

With `U_x = C_x Y` and `U_y = (S⊗T) C_y Y (S⊗T)`, `W = U_x†U_yS = Y† C_x† (S⊗T) C_y Y T` (`W_eq`), and
the block `if q = 1 then V_l else 1` of `controlled (select)` is the product of twelve factor blocks
(`target_eq`), each either a fixed operator or one applied when `q = 1` (and some label bits).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron)

noncomputable section

variable {n : ℕ}

lemma unassoc_mul' {a b c : ℕ} (M N : Op (a + (b + c))) :
    SSOLCU.unassoc (M * N) = SSOLCU.unassoc M * SSOLCU.unassoc N := by
  simp only [SSOLCU.unassoc, Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv M N _ _ _).symm

lemma unassoc_one' {a b c : ℕ} : SSOLCU.unassoc (1 : Op (a + (b + c))) = 1 := by
  simp [SSOLCU.unassoc]

/-- An operator on `R₁R₂q₃q₄`, on the system `a₁R₁R₂q₃q₄`. -/
def uR (B : Op (Rg n)) : Op (sys n) := SSOLCU.unassoc (DENSITY.kron (1 : Op 1) B)

/-- An operator on `a₁`, on the system. -/
def aop (M : Matrix (Fin 2) (Fin 2) ℂ) : Op (sys n) :=
  SSOLCU.unassoc (DENSITY.kron (op1 M) (1 : Op (Rg n)))

lemma uR_mul (B B' : Op (Rg n)) : uR (B * B') = uR B * uR B' := by
  rw [uR, uR, uR, ← unassoc_mul', DENSITY.kron_mul_kron, one_mul]

lemma uR_one : uR (1 : Op (Rg n)) = 1 := by
  rw [uR, DENSITY.kron_one_one, unassoc_one']

/-! ## The pieces of `V_l` -/

def Eb (b : Fin 2) : Op (Rg n) := if b = 1 then SSOLCU.ePi (SSOLCU.Pl n) else 1
def Gb (Ub : Op (1 + n)) (b : Fin 2) : Op (Rg n) := if b = 1 then SSOLCU.liftR (SSOLCU.G Ub) else 1
def Lfo (Ub : Op (1 + n)) (l : Qubits 5) : Op (Rg n) := if l 0 = 1 then Gb Ub (l 4) else 1
def Rfo (Ub : Op (1 + n)) (l : Qubits 5) : Op (Rg n) := if l 0 = 0 then Gb Ub (l 4) else 1
def sgn (l : Qubits 5) : ℂ :=
  (-1 : ℂ) ^ ((if l 0 = 0 ∧ l 1 = 1 then 1 else 0) + (l 2 : ℕ) + (l 3 : ℕ))
def Za (l : Qubits 5) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat * (if l 1 = 1 then PAULI.pauliZMat else 1)

lemma Vterm_unassoc (Ux Uy : Op (Rg n)) (Ub : Op (1 + n)) (l : Qubits 5) :
    SSOLCU.unassoc (SSOLCU.Vterm Ux Uy Ub l) =
      sgn l • (aop (Za l) * uR (Lfo Ub l * Eb (l 2) * SSOLCU.W Ux Uy * Eb (l 3) * Rfo Ub l)) := by
  unfold SSOLCU.Vterm
  rw [SSOLCU.unassoc_smul]
  congr 1
  rw [aop, uR, ← unassoc_mul', DENSITY.kron_mul_kron, mul_one, one_mul]
  rfl

/-! ## `W` -/

lemma S_eq_perm : SSOLCU.S n = EXACTUNIV.perm SSOLCU.swapLab := rfl

lemma S_mul_S : SSOLCU.S n * SSOLCU.S n = 1 := by
  rw [S_eq_perm, MCGATE.perm_mul_perm, ← MCGATE.perm_id]
  congr 1
  funext y
  obtain ⟨a, b, c, rfl⟩ := split3 y
  rw [Function.comp_apply, swapLab_append, swapLab_append]

lemma S_mul_T : SSOLCU.S n * tSwap n = tSwap n * SSOLCU.S n := by
  rw [S_eq_perm, tSwap, MCGATE.perm_mul_perm, MCGATE.perm_mul_perm]
  congr 1
  funext y
  obtain ⟨a, b, c, rfl⟩ := split3 y
  rw [Function.comp_apply, Function.comp_apply, swapQ_append, swapLab_append, swapLab_append,
    swapQ_append]

lemma W_eq (cx cy Y : Op (Rg n)) :
    SSOLCU.W (cx * Y) (stOp n * (cy * (Y * stOp n))) = Yᴴ * cxᴴ * stOp n * cy * Y * tSwap n := by
  have hST : stOp n * SSOLCU.S n = tSwap n := by
    rw [stOp, mul_assoc, ← S_mul_T, ← mul_assoc, S_mul_S, one_mul]
  rw [SSOLCU.W, conjTranspose_mul]
  simp only [mul_assoc]
  rw [hST]

/-! ## The factors -/

/-- **The block of `controlled (select)` as a product of twelve factor blocks.** -/
theorem target_eq (cx cy Y : Op (Rg n)) (Ub : Op (1 + n)) (hY : star Y * Y = 1) (q : Fin 2)
    (l : Qubits 5) :
    (if q = 1 then SSOLCU.unassoc (SSOLCU.Vterm (cx * Y) (stOp n * (cy * (Y * stOp n))) Ub l)
      else 1) =
      (if q = 1 then sgn l • (1 : Op (sys n)) else 1) * ((if q = 1 then aop (Za l) else 1) *
        ((if q = 1 then uR (Lfo Ub l) else 1) * ((if q = 1 then uR (Eb (l 2)) else 1) *
          (uR Yᴴ * ((if q = 1 then uR cxᴴ else 1) * ((if q = 1 then uR (stOp n) else 1) *
            ((if q = 1 then uR cy else 1) * (uR Y * ((if q = 1 then uR (tSwap n) else 1) *
              ((if q = 1 then uR (Eb (l 3)) else 1) * (if q = 1 then uR (Rfo Ub l) else 1))))))))))) := by
  rcases EXACTUNIV.fin2_cases q with rfl | rfl
  · simp only [show ¬((0 : Fin 2) = 1) by decide, ite_false, one_mul, mul_one]
    rw [← uR_mul, ← star_eq_conjTranspose, hY, uR_one]
  · simp only [ite_true]
    rw [Vterm_unassoc, W_eq]
    simp only [uR_mul, smul_mul_assoc, one_mul, mul_assoc]

end

end QCertBench.SSOORACLE
