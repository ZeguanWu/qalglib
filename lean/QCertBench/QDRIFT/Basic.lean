import QCertBench.QDRIFT.Statement
import QCertBench.DUHAMEL.Basic

/-!
# QDRIFT: basic facts

* `expI K s = e^{isK}` is DUHAMEL's `evol K (−s)`, so for Hermitian `K` it is unitary with
  `(e^{isK})* = e^{−isK}`; the group law gives `e^{itH} = (e^{itH/N})^N`.
* `conjMap` turns products into compositions; `liou` is linear in `K` ((B4): `ℒ = ∑_j h_j ℒ_j`).
* `‖H‖ ≤ λ` (the second inequality of (B3)) and the claim `FirstOrder`.
-/

namespace QCertBench.QDRIFT

open Matrix QCertBench.DIAMOND QCertBench.DUHAMEL
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The exponential -/

lemma expI_eq_evol (K : Matrix X X ℂ) (s : ℝ) : expI K s = evol K (-s) := by
  unfold expI evol
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

lemma expI_zero (K : Matrix X X ℂ) : expI K 0 = 1 := by
  simp [expI]

lemma expI_add (K : Matrix X X ℂ) (a b : ℝ) : expI K (a + b) = expI K a * expI K b := by
  rw [expI_eq_evol, expI_eq_evol, expI_eq_evol, neg_add, evol_add]

lemma expI_conjTranspose {K : Matrix X X ℂ} (hK : K.IsHermitian) (s : ℝ) :
    (expI K s)ᴴ = expI K (-s) := by
  rw [expI_eq_evol, expI_eq_evol, conjTranspose_evol hK, neg_neg]

lemma expI_unitary {K : Matrix X X ℂ} (hK : K.IsHermitian) (s : ℝ) :
    (expI K s)ᴴ * expI K s = 1 := by
  rw [expI_conjTranspose hK, expI_eq_evol, expI_eq_evol, neg_neg, evol_mul_neg]

lemma expI_nat_mul (K : Matrix X X ℂ) (s : ℝ) : ∀ n : ℕ, expI K (n * s) = expI K s ^ n
  | 0 => by rw [Nat.cast_zero, zero_mul, expI_zero, pow_zero]
  | n + 1 => by rw [Nat.cast_succ, add_mul, one_mul, expI_add, expI_nat_mul K s n, pow_succ]

/-! ## Unitary channels -/

omit [DecidableEq X] in
lemma conjMap_apply (U ρ : Matrix X X ℂ) : conjMap U ρ = U * ρ * Uᴴ := rfl

lemma conjMap_one : conjMap (1 : Matrix X X ℂ) = LinearMap.id := by
  ext ρ : 1
  simp [conjMap_apply]

omit [DecidableEq X] in
lemma conjMap_mul (U V : Matrix X X ℂ) : conjMap (U * V) = conjMap U ∘ₗ conjMap V := by
  ext ρ : 1
  simp only [conjMap_apply, LinearMap.comp_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- `ρ ↦ Uⁿ ρ (Uⁿ)*` is the chain of `n` copies of `ρ ↦ U ρ U*`. -/
lemma conjMap_pow (U : Matrix X X ℂ) : ∀ n : ℕ, conjMap (U ^ n) = chain fun _ : Fin n => conjMap U
  | 0 => by rw [pow_zero, conjMap_one]; rfl
  | n + 1 => by
    rw [pow_succ', conjMap_mul, conjMap_pow U n]
    rfl

/-! ## The Liouvillian -/

omit [DecidableEq X] in
lemma liou_apply (K ρ : Matrix X X ℂ) : liou K ρ = Complex.I • (K * ρ - ρ * K) := rfl

omit [DecidableEq X] in
/-- **(B4)**: `ℒ` is linear in the Hamiltonian. -/
lemma liou_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (K : ι → Matrix X X ℂ) :
    liou (∑ j ∈ s, c j • K j) = ∑ j ∈ s, c j • liou (K j) := by
  ext ρ : 1
  rw [liou_apply, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, liou_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    smul_comm]

variable {ι : Type*} [Fintype ι]

omit [DecidableEq X] in
lemma liou_ham (h : ι → ℝ) (Hs : ι → Matrix X X ℂ) :
    liou (ham h Hs) = ∑ j, ((h j : ℝ) : ℂ) • liou (Hs j) :=
  liou_sum _ _ _

/-! ## The decomposition -/

lemma lam_pos {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι] {h : ι → ℝ}
    {Hs : ι → Matrix X X ℂ} (hd : IsDecomposition h Hs) : 0 < lam h :=
  Finset.sum_pos (fun j _ => hd.1 j) Finset.univ_nonempty

/-- `∑_j h_j/λ = 1`. -/
lemma sum_prob {h : ι → ℝ} (hl : lam h ≠ 0) : ∑ j, h j / lam h = 1 := by
  rw [← Finset.sum_div, ← lam, div_self hl]

lemma sum_prob_complex {h : ι → ℝ} (hl : lam h ≠ 0) : ∑ j, ((h j / lam h : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_sum, sum_prob hl, Complex.ofReal_one]

/-- `H` is Hermitian. -/
lemma ham_isHermitian {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] {h : ι → ℝ}
    {Hs : ι → Matrix X X ℂ} (hd : IsDecomposition h Hs) : (ham h Hs).IsHermitian := by
  unfold ham
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hd.2 j).1.eq]

/-- **(B3), second inequality**: `‖H‖ ≤ λ`. -/
lemma norm_ham_le {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] {h : ι → ℝ}
    {Hs : ι → Matrix X X ℂ} (hd : IsDecomposition h Hs) : ‖ham h Hs‖ ≤ lam h := by
  unfold ham lam
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hd.1 j).le, (hd.2 j).2, mul_one]

/-- **The claim `FirstOrder`**: `1 + (t/N)ℒ = ∑_j (h_j/λ)(1 + τℒ_j)`. -/
theorem firstOrder : FirstOrder := by
  intro X ι _ _ _ _ h Hs hd t N _
  have hl : lam h ≠ 0 := (lam_pos hd).ne'
  have hl' : (lam h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
  rw [Finset.sum_congr rfl fun j _ => smul_add _ _ _, Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_prob_complex hl, one_smul, liou_ham, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  unfold tau
  push_cast
  field_simp

end

end QCertBench.QDRIFT
