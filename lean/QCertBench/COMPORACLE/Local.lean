import QCertBench.COMPORACLE.Decomp

/-!
# COMPORACLE: local properties and one register (proofs)

The estimate behind Theorems 5.17, 5.23 and 5.26 of `CFHL20`: for a property `L` that, given the other
registers, asks the entry at register `a` to lie in a set `V` of at most `m` values of `𝒴`, the map
`L · cO_{a,χ} · (I − L)` has norm at most `√(10 m / M)` (`frob_reg`). The proof bounds the operator by
its Frobenius norm on each block of databases that agree outside `a`, and uses (8).
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

section Local

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- The norm of a vector on the databases. -/
def nrm (f : (X → Option Y) → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (X → Option Y))‖

lemma nrm_sq (f : (X → Option Y) → ℂ) : nrm f ^ 2 = ∑ D, ‖f D‖ ^ 2 :=
  norm_sq_eq_sum _

lemma nrm_nonneg (f : (X → Option Y) → ℂ) : 0 ≤ nrm f :=
  norm_nonneg _

lemma nrm_add_le (f g : (X → Option Y) → ℂ) : nrm (f + g) ≤ nrm f + nrm g := by
  unfold nrm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma nrm_le_of_sq_le {f : (X → Option Y) → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ D, ‖f D‖ ^ 2 ≤ c ^ 2) : nrm f ≤ c := by
  rw [← nrm_sq] at h
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _) hc two_ne_zero).1 h

/-- The projection on the databases with `P`. -/
def rst (P : (X → Option Y) → Prop) [DecidablePred P] (f : (X → Option Y) → ℂ) :
    (X → Option Y) → ℂ :=
  fun D => if P D then f D else 0

lemma nrm_rst_le (P : (X → Option Y) → Prop) [DecidablePred P] (f : (X → Option Y) → ℂ) :
    nrm (rst P f) ≤ nrm f := by
  apply nrm_le_of_sq_le (nrm_nonneg _)
  rw [nrm_sq]
  refine Finset.sum_le_sum fun D _ => ?_
  unfold rst
  split_ifs
  · rfl
  · simp

/-- A unitary keeps the norm. -/
lemma nrm_mulVec_unitary {U : Matrix (X → Option Y) (X → Option Y) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (X → Option Y) ℂ) (f : (X → Option Y) → ℂ) :
    nrm (U *ᵥ f) = nrm f := by
  have h : opAct U (WithLp.toLp 2 f) = WithLp.toLp 2 (U *ᵥ f) := opAct_eq U _
  unfold nrm
  rw [← h, norm_opAct hU]

/-! ## Unitarity of the blocks -/

lemma tensorOp_mem_unitaryGroup {R : X → Matrix (Option Y) (Option Y) ℂ}
    (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Option Y) ℂ) :
    tensorOp R ∈ Matrix.unitaryGroup (X → Option Y) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorOp_conjTranspose,
    tensorOp_mul]
  have : (fun x => R x * (R x)ᴴ) = fun _ => (1 : Matrix (Option Y) (Option Y) ℂ) := by
    funext x
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 (hR x)
  rw [this, tensorOp_one]

lemma diagonal_shiftDiag_mem (ψ : AddChar Y ℂ) :
    Matrix.diagonal (shiftDiag ψ) ∈ Matrix.unitaryGroup (Option Y) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one
  exact char_mul_conj ψ _

lemma cOreg_mem (ψ : AddChar Y ℂ) : cOreg ψ ∈ Matrix.unitaryGroup (Option Y) ℂ := by
  rw [cOreg_eq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ compReg_mem_unitaryGroup
    (diagonal_shiftDiag_mem ψ)) compReg_mem_unitaryGroup

/-! ## Double counting over one register -/

/-- The involution `(D, r) ↦ (D[a ↦ r], D(a))`. -/
def swapAt (a : X) : ((X → Option Y) × Option Y) ≃ ((X → Option Y) × Option Y) where
  toFun p := (Function.update p.1 a p.2, p.1 a)
  invFun p := (Function.update p.1 a p.2, p.1 a)
  left_inv p := by
    obtain ⟨D, r⟩ := p
    simp
  right_inv p := by
    obtain ⟨D, r⟩ := p
    simp

/-- `∑_{D'} ∑_r φ(D', D'[a ↦ r]) = ∑_D ∑_u φ(D[a ↦ u], D)`: both count the pairs that agree off `a`. -/
lemma sum_update_swap (a : X) (φ : (X → Option Y) → (X → Option Y) → ℝ) :
    ∑ D', ∑ r, φ D' (Function.update D' a r) = ∑ D, ∑ u, φ (Function.update D a u) D := by
  rw [← Fintype.sum_prod_type' (f := fun D' r => φ D' (Function.update D' a r)),
    ← Fintype.sum_prod_type' (f := fun D u => φ (Function.update D a u) D)]
  rw [← (swapAt a).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨D, r⟩ := p
  simp [swapAt]

/-! ## The Frobenius estimate for one register -/

/-- The local property "the entry at `a` is one of the values `V D`", where `V D` depends only on the
other registers. -/
def LV (a : X) (V : (X → Option Y) → Finset Y) (D : X → Option Y) : Prop :=
  ∃ y ∈ V D, D a = some y

instance (a : X) (V : (X → Option Y) → Finset Y) : DecidablePred (LV a V) := by
  unfold LV
  infer_instance

lemma LV_update {a : X} {V : (X → Option Y) → Finset Y}
    (hV : ∀ D u, V (Function.update D a u) = V D) (D : X → Option Y) (u : Option Y) :
    LV a V (Function.update D a u) ↔ ∃ y ∈ V D, u = some y := by
  simp [LV, hV]

/-- **The single-register estimate** (`CFHL20`, proofs of Theorems 5.17 and 5.26): the operator
`L · cO_{a,χ} · (I − L)` is bounded by the square root of the largest
`∑_{u ∈ V} ∑_{r ∉ V} |⟨u|cO_{a,χ}|r⟩|²` (its Frobenius norm on a block), here at most `c`. -/
lemma frob_reg (a : X) (B : Matrix (Option Y) (Option Y) ℂ) (V : (X → Option Y) → Finset Y)
    (hV : ∀ D u, V (Function.update D a u) = V D) (c : ℝ) (hc : 0 ≤ c)
    (hB : ∀ D, ∑ u : Option Y, ∑ r : Option Y,
      (if (∃ y ∈ V D, u = some y) ∧ ¬ (∃ y ∈ V D, r = some y) then ‖B u r‖ ^ 2 else 0) ≤ c)
    (g : (X → Option Y) → ℂ) :
    nrm (rst (LV a V) (regOp a B *ᵥ rst (fun D => ¬ LV a V D) g)) ≤ Real.sqrt c * nrm g := by
  apply nrm_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hc, nrm_sq]
  -- the entries
  have hentry : ∀ D', ‖rst (LV a V) (regOp a B *ᵥ rst (fun D => ¬ LV a V D) g) D'‖ ^ 2 ≤
      (if LV a V D' then ∑ r, (if ¬ LV a V (Function.update D' a r) then ‖B (D' a) r‖ ^ 2 else 0)
        else 0) * ∑ r, ‖g (Function.update D' a r)‖ ^ 2 := by
    intro D'
    unfold rst
    split_ifs with hL
    · rw [regOp_mulVec]
      have hcs : ‖∑ r, B (D' a) r * (if ¬ LV a V (Function.update D' a r) then
            g (Function.update D' a r) else 0)‖ ≤
          ∑ r, (if ¬ LV a V (Function.update D' a r) then ‖B (D' a) r‖ else 0) *
            ‖g (Function.update D' a r)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul]
        split_ifs <;> simp
      calc ‖∑ r, B (D' a) r * (if ¬ LV a V (Function.update D' a r) then
              g (Function.update D' a r) else 0)‖ ^ 2
          ≤ (∑ r, (if ¬ LV a V (Function.update D' a r) then ‖B (D' a) r‖ else 0) *
              ‖g (Function.update D' a r)‖) ^ 2 := by
            gcongr
          _ ≤ (∑ r, (if ¬ LV a V (Function.update D' a r) then ‖B (D' a) r‖ else 0) ^ 2) *
              ∑ r, ‖g (Function.update D' a r)‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> simp
    · simp
  calc ∑ D', ‖rst (LV a V) (regOp a B *ᵥ rst (fun D => ¬ LV a V D) g) D'‖ ^ 2
      ≤ ∑ D', (if LV a V D' then ∑ r, (if ¬ LV a V (Function.update D' a r) then
            ‖B (D' a) r‖ ^ 2 else 0) else 0) * ∑ r, ‖g (Function.update D' a r)‖ ^ 2 :=
        Finset.sum_le_sum fun D' _ => hentry D'
    _ = ∑ D', ∑ r, (if LV a V D' then ∑ r', (if ¬ LV a V (Function.update D' a r') then
            ‖B (D' a) r'‖ ^ 2 else 0) else 0) * ‖g (Function.update D' a r)‖ ^ 2 := by
        simp only [Finset.mul_sum]
    _ = ∑ D, ∑ u, (if LV a V (Function.update D a u) then
            ∑ r', (if ¬ LV a V (Function.update (Function.update D a u) a r') then
              ‖B ((Function.update D a u) a) r'‖ ^ 2 else 0) else 0) * ‖g D‖ ^ 2 := by
        rw [sum_update_swap a (fun D' D => (if LV a V D' then ∑ r', (if ¬ LV a V
          (Function.update D' a r') then ‖B (D' a) r'‖ ^ 2 else 0) else 0) * ‖g D‖ ^ 2)]
    _ ≤ ∑ D, c * ‖g D‖ ^ 2 := by
        refine Finset.sum_le_sum fun D _ => ?_
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine le_trans (le_of_eq ?_) (hB D)
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [LV_update hV, Function.update_idem, Function.update_self]
        split_ifs with h1
        · refine Finset.sum_congr rfl fun r _ => ?_
          simp only [h1, true_and]
        · simp [h1]
    _ = c * ∑ D, ‖g D‖ ^ 2 := by rw [Finset.mul_sum]

end Local

end

end QCertBench.COMPORACLE
