import QCertBench.ODETAYLORLS.System
import QCertBench.ODETAYLORLS.Taylor

/-!
# ODETAYLORLS: Lemma 2, the columns of `C_{m,k,p}(λ)⁻¹`

BCOW17's proof (pp. 5–7): solve `C_{m,k,p}(λ)x = |l⟩` explicitly. For `l = a(k+1)+b < m(k+1)` (Case 1):
`x` vanishes before `l` (Eqs. (35)–(36)), `x_{a,j} = b!λ^{j−b}/j!` (Eq. (37)), `x_{a+1,0} = T_{b,k}(λ)`
(Eq. (38)), `x_{i,j} = (λ^j/j!) x_{i,0}` and `x_{i+1,0} = T_k(λ)x_{i,0}` (Eqs. (39)–(41)), and
`x_{m,j} = x_{m,0}` (Eq. (42)); for `l = m(k+1)+b` (Case 2): `x_{m,j} = 1` for `j ≥ b` and `0` before
(Eqs. (52)–(54)). The bounds (43)–(55) follow from Lemmas 10–11 and `(1 + 1/2m)^m ≤ √e`.

The scalar system is the case `N = 1` of `cMat` (`cScalar_inv_apply`); its rows are those of module
`System` with `M = (λ)`.
-/

namespace QCertBench.ODETAYLORLS

open Matrix Finset
open scoped Nat

noncomputable section

/-- The `1 × 1` matrix `(z)`. -/
abbrev M1 (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => z

/-- The column `l` of `C_{m,k,p}(λ)⁻¹`, as a vector of the system with `N = 1`. -/
def col (m k p : ℕ) (z : ℂ) (l : Fin (dim m k p)) : Fin (dim m k p) × Fin 1 → ℂ :=
  (cMat m k p (M1 z))⁻¹ *ᵥ Pi.single (l, 0) 1

lemma cMat_mul_inv {N m k p : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    cMat m k p M * (cMat m k p M)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (nonsingular N m k p M))

lemma cMat_col (m k p : ℕ) (z : ℂ) (l : Fin (dim m k p)) :
    cMat m k p (M1 z) *ᵥ col m k p z l = Pi.single (l, 0) 1 := by
  rw [col, mulVec_mulVec, cMat_mul_inv, one_mulVec]

lemma cScalar_eq (m k p : ℕ) (z : ℂ) :
    cScalar m k p z = Matrix.reindex (Equiv.prodUnique (Fin (dim m k p)) (Fin 1))
      (Equiv.prodUnique (Fin (dim m k p)) (Fin 1)) (cMat m k p (M1 z)) := by
  ext n l
  simp [cScalar, cMat, Matrix.reindex_apply, Equiv.prodUnique]

lemma cScalar_inv_apply (m k p : ℕ) (z : ℂ) (n l : Fin (dim m k p)) :
    (cScalar m k p z)⁻¹ n l = col m k p z l (n, 0) := by
  rw [cScalar_eq, Matrix.inv_reindex, col]
  simp [Matrix.reindex_apply, Equiv.prodUnique, mulVec, dotProduct, Pi.single_apply]

/-! ## The scalar rows -/

section Rows

variable (m k p : ℕ) (z : ℂ) (l : Fin (dim m k p))

/-- The entries of the column, by position. -/
def X (n : ℕ) : ℂ := bv (col m k p z l) n 0

/-- The right-hand side `|l⟩`, by position. -/
def r (n : ℕ) : ℂ := if n = (l : ℕ) then 1 else 0

lemma single_pos (n : ℕ) (hn : n < dim m k p) :
    (Pi.single (l, (0 : Fin 1)) (1 : ℂ) : Fin (dim m k p) × Fin 1 → ℂ) (⟨n, hn⟩, 0) = r m k p l n := by
  rw [Pi.single_apply, r]
  congr 1
  apply propext
  constructor
  · intro h; rw [Prod.mk.injEq] at h; exact congrArg Fin.val h.1
  · intro h; rw [Prod.mk.injEq]; exact ⟨Fin.ext h, rfl⟩

lemma M1_mulVec (c : ℂ) (w : Fin 1 → ℂ) : ((c • M1 z) *ᵥ w) 0 = c * z * w 0 := by
  simp [mulVec, dotProduct, mul_assoc]

lemma dim_pos : 0 < dim m k p := by unfold dim; omega

lemma srow_zero : X m k p z l 0 = r m k p l 0 := by
  have h := congrFun (cMat_col m k p z l) (⟨0, dim_pos m k p⟩, 0)
  rw [row_zero, single_pos] at h
  exact h

lemma srow_taylor {i j : ℕ} (hi : i < m) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    X m k p z l (i * (k + 1) + j) =
      r m k p l (i * (k + 1) + j) + z / j * X m k p z l (i * (k + 1) + j - 1) := by
  have hl : i * (k + 1) + j < dim m k p := by
    have := taylor_lt_mk hi hjk; unfold dim; omega
  have h := congrFun (cMat_col m k p z l) (⟨i * (k + 1) + j, hl⟩, 0)
  rw [row_taylor m k p (M1 z) _ hi hj1 hjk hl, single_pos, M1_mulVec] at h
  unfold X
  rw [← h]
  ring

lemma srow_step {i : ℕ} (hi : i < m) :
    X m k p z l ((i + 1) * (k + 1)) =
      r m k p l ((i + 1) * (k + 1)) + ∑ j ∈ range (k + 1), X m k p z l (i * (k + 1) + j) := by
  have hl : (i + 1) * (k + 1) < dim m k p := by
    have : (i + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hi
    unfold dim; omega
  have h := congrFun (cMat_col m k p z l) (⟨(i + 1) * (k + 1), hl⟩, 0)
  rw [row_step m k p (M1 z) _ hi hl, single_pos] at h
  unfold X
  rw [← h]
  ring

lemma srow_idle {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    X m k p z l (m * (k + 1) + j) =
      r m k p l (m * (k + 1) + j) + X m k p z l (m * (k + 1) + j - 1) := by
  have hl : m * (k + 1) + j < dim m k p := by unfold dim; omega
  have h := congrFun (cMat_col m k p z l) (⟨m * (k + 1) + j, hl⟩, 0)
  rw [row_idle m k p (M1 z) _ hj1 hjp hl, single_pos] at h
  unfold X
  rw [← h]
  ring

/-- The column vanishes before the position `l` (Eqs. (35)–(36), (52)–(53)). -/
lemma X_below {n : ℕ} (hn : n < (l : ℕ)) : X m k p z l n = 0 := by
  have h := blocks_zero_below m k p (M1 z) (col m k p z l) l (fun n' a hn' => by
    rw [cMat_col, Pi.single_apply, ite_eq_right]
    intro he
    rw [Prod.mk.injEq] at he
    exact absurd (congrArg Fin.val he.1) (ne_of_lt hn')) n hn
  unfold X
  rw [h]
  rfl

lemma r_ne {n : ℕ} (h : n ≠ (l : ℕ)) : r m k p l n = 0 := by
  rw [r, ite_eq_right h]

lemma r_eq : r m k p l l = 1 := by
  rw [r, ite_eq_left rfl]

lemma X_ge_dim {n : ℕ} (hn : dim m k p ≤ n) : X m k p z l n = 0 := by
  unfold X; rw [bv_of_le _ hn]; rfl

end Rows

/-! ## Sums over the positions -/

lemma sum_range_mul_succ {β : Type*} [AddCommMonoid β] (f : ℕ → β) (m k : ℕ) :
    ∑ n ∈ range (m * (k + 1)), f n = ∑ i ∈ range m, ∑ j ∈ range (k + 1), f (i * (k + 1) + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * (k + 1) = m * (k + 1) + (k + 1) by ring, Finset.sum_range_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]

/-- A sum over the positions `0, …, d`: the blocks of the `m` steps, then the idle block. -/
lemma sum_positions {β : Type*} [AddCommMonoid β] (f : ℕ → β) (m k p : ℕ) :
    ∑ n ∈ range (dim m k p), f n =
      ∑ i ∈ range m, ∑ j ∈ range (k + 1), f (i * (k + 1) + j) +
        ∑ j ∈ range (p + 1), f (m * (k + 1) + j) := by
  rw [show dim m k p = m * (k + 1) + (p + 1) by unfold dim; ring, Finset.sum_range_add,
    sum_range_mul_succ]

end

end QCertBench.ODETAYLORLS
