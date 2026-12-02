import QCertBench.COMPORACLE.Tensor

/-!
# COMPORACLE: the compressed query in the computational basis (proofs)

The entries of `cO = Comp ∘ O ∘ Comp†` (`cO_apply`): writing the indicator `[y' = y + D(x)]` of the
query through the characters of `𝒴` (`ind_eq_chars`) separates the response registers, in the
Fourier basis, from the database, on which a `k`-parallel query with characters `ŷ` acts as
`Tm x ŷ = ⊗_x cO_{x, χ_x}`, where `χ_x = ∑_{i : xᵢ = x} ŷᵢ` merges the characters of repeated points
(`CFHL20` §4.3–4.4: `cO_{xŷ}cO_{xŷ'} = cO_{x,ŷ+ŷ'}`).
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

section Query

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {k : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The response `D(x)` a query adds, with `⊥` adding `0`. -/
def resp (xs : Fin k → X) (D : X → Option Y) : Fin k → Y :=
  fun i => (D (xs i)).getD 0

/-- The character `χ_x = ∑_{i : xᵢ = x} ŷᵢ` that a `k`-parallel query with points `xs` and
characters `yh` applies at register `x` (the trivial character `0̂` if `x` is not queried). -/
def chi (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (x : X) : AddChar Y ℂ :=
  ∑ i ∈ univ.filter (fun i => xs i = x), yh i

/-- The block `⊗_x cO_{x,χ_x}` of `cO` for the points `xs` and the characters `yh`. -/
def Tm (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) : Matrix (X → Option Y) (X → Option Y) ℂ :=
  tensorOp fun x => cOreg (chi xs yh x)

/-- The amplitude `∏ᵢ ŷᵢ(y'ᵢ)* ŷᵢ(yᵢ)` that links the response registers to the characters. -/
def amp (yh : Fin k → AddChar Y ℂ) (ys' ys : Fin k → Y) : ℂ :=
  ∏ i, conj (yh i (ys' i)) * yh i (ys i)

lemma chi_of_not_mem (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) {x : X}
    (hx : ∀ i, xs i ≠ x) : chi xs yh x = 0 := by
  rw [chi, Finset.filter_false_of_mem (fun i _ => hx i), Finset.sum_empty]

lemma oracleQuery_apply (p' p : Work X Y k Z × (X → Option Y)) :
    oracleQuery k Z p' p =
      if p'.2 = p.2 ∧ p'.1 = (p.1.1, p.1.2.1 + resp p.1.1 p.2, p.1.2.2) then 1 else 0 := by
  simp only [oracleQuery, Matrix.of_apply, resp]
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · rintro ⟨h2, h1⟩; exact Prod.ext h1 h2

/-- The indicator `[a = b]` on `𝒴^k` through characters:
`[a = b] = M^{-k} ∑_ŷ ∏ᵢ ŷᵢ(aᵢ)* ŷᵢ(bᵢ)`. -/
lemma ind_eq_chars (a b : Fin k → Y) :
    (if a = b then (1 : ℂ) else 0) =
      mi Y ^ k * ∑ yh : Fin k → AddChar Y ℂ, ∏ i, conj (yh i (a i)) * yh i (b i) := by
  rw [← Fintype.prod_sum (fun i (ψ : AddChar Y ℂ) => conj (ψ (a i)) * ψ (b i))]
  have e : ∀ S : Fin k → ℂ, mi Y ^ k * ∏ i, S i = ∏ i, mi Y * S i := by
    intro S
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e]
  simp only [sum_chars_conj_mul]
  have : ∀ i : Fin k, mi Y * (if a i = b i then (Fintype.card Y : ℂ) else 0) =
      if a i = b i then 1 else 0 := by
    intro i
    split_ifs
    · rw [mul_comm]; exact card_mul_mi
    · simp
  simp only [this, Finset.prod_boole, Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h i => congrFun h i, fun h => funext h⟩

lemma prod_resp (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (D : X → Option Y) :
    ∏ i, yh i (resp xs D i) = ∏ x, shiftDiag (chi xs yh x) (D x) := by
  simp only [shiftDiag, chi, AddChar.sum_apply]
  rw [← Finset.prod_fiberwise (s := Finset.univ) (g := xs) (fun i => yh i (resp xs D i))]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_filter] at hi
  simp only [resp, hi.2]

lemma tensorOp_diagonal (f : X → Option Y → ℂ) :
    (tensorOp fun x => Matrix.diagonal (f x) : Matrix (X → Option Y) (X → Option Y) ℂ) =
      Matrix.diagonal fun D => ∏ x, f x (D x) := by
  ext D' D
  simp only [tensorOp_apply, Matrix.diagonal_apply]
  by_cases h : D' = D
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ : ∃ x, D' x ≠ D x := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

lemma Tm_eq (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) :
    (Tm xs yh : Matrix (X → Option Y) (X → Option Y) ℂ) =
      comp * Matrix.diagonal (fun D => ∏ x, shiftDiag (chi xs yh x) (D x)) * comp := by
  rw [← tensorOp_diagonal, comp_eq, tensorOp_mul, tensorOp_mul, Tm]
  simp only [cOreg_eq]

lemma Tm_apply (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (D' D : X → Option Y) :
    Tm xs yh D' D = ∑ D1, (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D' D1 *
      (∏ x, shiftDiag (chi xs yh x) (D1 x)) * (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D1 D := by
  rw [Tm_eq, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

lemma compOn_apply (p' p : Work X Y k Z × (X → Option Y)) :
    compOn k Z p' p = (if p'.1 = p.1 then 1 else 0) * comp p'.2 p.2 := by
  simp only [compOn, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma compOn_conjTranspose : (compOn k Z : Matrix (Work X Y k Z × (X → Option Y)) _ ℂ)ᴴ =
    compOn k Z := by
  rw [compOn, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, comp_conjTranspose]

lemma mul_compOn_apply (A : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ)
    (p' : Work X Y k Z × (X → Option Y)) (w : Work X Y k Z) (D : X → Option Y) :
    (A * compOn k Z : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ)
      p' (w, D) = ∑ D2, A p' (w, D2) * (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D2 D := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [compOn_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · intro w2 _ hw2
    simp [hw2]
  · simp

lemma compOn_mul_apply (A : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ)
    (w' : Work X Y k Z) (D' : X → Option Y) (p : Work X Y k Z × (X → Option Y)) :
    (compOn k Z * A : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ)
      (w', D') p = ∑ D1, (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D' D1 * A (w', D1) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [compOn_apply]
  rw [Finset.sum_eq_single w']
  · simp
  · intro w1 _ hw1
    simp [Ne.symm hw1]
  · simp

/-- The entries of the compressed query `cO`. -/
lemma cO_apply (w' w : Work X Y k Z) (D' D : X → Option Y) :
    cO k Z (w', D') (w, D) =
      if w'.1 = w.1 ∧ w'.2.2 = w.2.2 then
        mi Y ^ k * ∑ yh : Fin k → AddChar Y ℂ, amp yh w'.2.1 w.2.1 * Tm w.1 yh D' D
      else 0 := by
  have h1 : cO k Z (w', D') (w, D) =
      ∑ D1, (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D' D1 *
        oracleQuery k Z (w', D1) (w, D1) * (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D1 D := by
    rw [cO, compOn_conjTranspose, mul_compOn_apply]
    simp only [compOn_mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D1 _ => ?_
    rw [Finset.sum_eq_single D1]
    · intro D2 _ hD2
      rw [oracleQuery_apply]
      simp [Ne.symm hD2]
    · simp
  rw [h1]
  have h2 : ∀ D1 : X → Option Y, oracleQuery k Z (w', D1) (w, D1) =
      if w'.1 = w.1 ∧ w'.2.2 = w.2.2 then
        mi Y ^ k * ∑ yh : Fin k → AddChar Y ℂ,
          amp yh w'.2.1 w.2.1 * ∏ x, shiftDiag (chi w.1 yh x) (D1 x)
      else 0 := by
    intro D1
    rw [oracleQuery_apply]
    simp only [true_and]
    by_cases hw : w'.1 = w.1 ∧ w'.2.2 = w.2.2
    · rw [if_pos hw]
      have : (w' = (w.1, w.2.1 + resp w.1 D1, w.2.2)) ↔ w'.2.1 = w.2.1 + resp w.1 D1 := by
        constructor
        · intro h; rw [h]
        · intro h; exact Prod.ext hw.1 (Prod.ext h hw.2)
      simp only [this]
      rw [ind_eq_chars]
      congr 1
      refine Finset.sum_congr rfl fun yh _ => ?_
      rw [amp, ← prod_resp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Pi.add_apply, AddChar.map_add_eq_mul]
      ring
    · rw [if_neg hw, if_neg]
      intro h
      exact hw ⟨by rw [h], by rw [h]⟩
  simp only [h2]
  split_ifs with hw
  · simp only [Tm_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yh _ => Finset.sum_congr rfl fun D1 _ => ?_
    ring
  · simp

end Query

end

end QCertBench.COMPORACLE
