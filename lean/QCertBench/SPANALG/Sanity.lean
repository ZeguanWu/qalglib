import QCertBench.SPANALG.Statement
import QCertBench.ADVGEN.Sanity

/-!
# SPANALG: non-vacuity and definition checks

Not part of the proof. Written before the proof, at the freeze:

* **OR on two bits** (`orP`, the brief's example): the span program with `V = ℂ`, `|t⟩ = 1`, one input
  vector `1` labeled `(j, 1)` for each bit `j`. `orP_eval`: it computes OR. Its witness sizes by hand:
  `wsize(00) = 2`, `wsize(01) = wsize(10) = 1`, `wsize(11) = 1/2`, so `wsize(orP) = 2`
  (`orP_wsizeOn`). Inputs of both values: `00` and `01`.
* **Eigenbases exist.** `exists_eigenbasis`: every Hermitian matrix has a complete set of orthonormal
  eigenvectors (Mathlib's spectral theorem), and adjacency matrices are Hermitian
  (`adjacency_isHermitian`). So the hypotheses `IsOrthonormalEigenbasis` of `Theorem87`, `Theorem83`
  can always hold.
* **All hypotheses at once.** `theorem87_hyps`, `theorem89_hyps`: examples with `δ > 0`. `orP` satisfies
  the hypothesis `0 < wsize(P, 𝒟)` of `Theorem83`, and computes OR on `𝒟 = B²` (`Theorem61Lower`).
  `theorem14_hyps`: `ADVGEN`'s exact scan algorithm for OR satisfies the hypotheses of
  `Theorem14Lower` with error `1/10`.
* **Readings.** `lemma22_second_false_at_zero`: Lemma 2.2's second form is false for `|t⟩ = 0`
  (reading R4). `theorem89_false_without_nonzero`: Theorem 8.9 is false if `|φ⟩ = 0` is allowed
  (R5). `toyP_wsizeOn`, `printed83_false`: the printed chain `≤ 8c²(1 + 1/wsize(P,𝒟)) ≤ 16c²` of
  Theorem 8.3 is false for a span program with `wsize(P, 𝒟) = 1/4` (R9, issue SPANALG-3).
-/

namespace QCertBench.SPANALG

open Matrix Finset QCertBench.ADVGEN QCertBench.ADVPOS QCertBench.HELSTROM
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-! ## Eigenbases exist -/

/-- Every Hermitian matrix has a complete set of orthonormal eigenvectors (Mathlib's spectral
theorem, `Matrix.IsHermitian.eigenvectorBasis`). -/
theorem exists_eigenbasis {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) : ∃ (β : m → m → ℂ) (ρ : m → ℝ), IsOrthonormalEigenbasis M β ρ := by
  refine ⟨fun k => ⇑(hM.eigenvectorBasis k), hM.eigenvalues, rfl, fun k l => ?_, fun k => ?_⟩
  · have h := (orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal) k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  · rw [hM.mulVec_eigenvectorBasis k]
    rfl

/-- `A_G = [[0, B], [B†, 0]]` is Hermitian. -/
theorem adjacency_isHermitian {T U : Type*} (B : Matrix T U ℂ) : (adjacency B).IsHermitian := by
  unfold adjacency
  refine Matrix.IsHermitian.fromBlocks ?_ rfl ?_
  · simp [Matrix.IsHermitian]
  · simp [Matrix.IsHermitian]

/-! ## OR on two bits -/

/-- The span program for OR on two bits: `V = ℂ`, `|t⟩ = 1`, and input vector `j` is `1`, labeled by
`(j, 1)`. -/
def orP : SpanProgram 2 Unit (Fin 2) where
  target := fun _ => 1
  vec := fun _ _ => 1
  label := fun i => some (i, 1)

lemma orP_avail (x : Fin 2 → Fin 2) (i : Fin 2) : orP.Avail x i ↔ x i = 1 := by
  simp [SpanProgram.Avail, SpanProgram.availB, orP]

lemma orP_eval (x : Fin 2 → Fin 2) : orP.eval x = if x 0 = 1 ∨ x 1 = 1 then 1 else 0 := by
  unfold SpanProgram.eval
  by_cases h : x 0 = 1 ∨ x 1 = 1
  · rw [ite_eq_left h, ite_eq_left]
    apply Submodule.subset_span
    rcases h with h | h
    · exact ⟨0, (orP_avail x 0).2 h, rfl⟩
    · exact ⟨1, (orP_avail x 1).2 h, rfl⟩
  · rw [ite_eq_right h, ite_eq_right]
    push Not at h
    have he : {i | orP.Avail x i} = ∅ := by
      ext i
      fin_cases i <;> simp [orP_avail, h.1, h.2]
    rw [he, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
    intro h0
    have := congrFun h0 ()
    simp [orP] at this

lemma orP_eval_00 : orP.eval ![0, 0] = 0 := by
  rw [orP_eval]; decide

lemma orP_eval_01 : orP.eval ![0, 1] = 1 := by
  rw [orP_eval]; decide

lemma orP_Smat : orP.Smat (fun _ => 1) = 1 := by
  ext i j
  simp [SpanProgram.Smat, SpanProgram.costW, orP, Matrix.diagonal_apply, Matrix.one_apply]

lemma orP_proj_apply (x : Fin 2 → Fin 2) (w : Fin 2 → ℂ) (i : Fin 2) :
    (orP.Proj x *ᵥ w) i = if x i = 1 then w i else 0 := by
  simp only [SpanProgram.Proj, Matrix.mulVec_diagonal, orP_avail]
  split_ifs <;> simp

lemma orP_A_mulVec (v : Fin 2 → ℂ) : orP.A *ᵥ v = fun _ => v 0 + v 1 := by
  funext k
  simp [SpanProgram.A, orP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma sqNorm_two (v : Fin 2 → ℂ) : sqNorm v = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  simp [sqNorm, Fin.sum_univ_two]

/-- The witness size on a 1-input, from the set of costs of its witnesses. -/
lemma orP_wsize_one (x : Fin 2 → Fin 2) (hx : orP.eval x = 1) (r : ℝ)
    (h : IsLeast {r | ∃ w : Fin 2 → ℂ, (if x 0 = 1 then w 0 else 0) +
      (if x 1 = 1 then w 1 else 0) = 1 ∧ r = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2} r) :
    orP.wsize (fun _ => 1) x = r := by
  unfold SpanProgram.wsize
  rw [ite_eq_left hx, orP_Smat]
  have hset : {r | ∃ w, orP.IsWitness1 x w ∧ r = sqNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w)} =
      {r | ∃ w : Fin 2 → ℂ, (if x 0 = 1 then w 0 else 0) +
        (if x 1 = 1 then w 1 else 0) = 1 ∧ r = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2} := by
    ext r
    simp only [Set.mem_setOf_eq, SpanProgram.IsWitness1, orP_A_mulVec, orP_proj_apply,
      Matrix.one_mulVec, sqNorm_two]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, congrFun hw (), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, funext fun _ => hw, rfl⟩
  rw [hset]
  exact h.csInf_eq

lemma orP_wsize_00 : orP.wsize (fun _ => 1) ![0, 0] = 2 := by
  unfold SpanProgram.wsize
  rw [ite_eq_right (by rw [orP_eval_00]; decide), orP_Smat]
  have hset : {r | ∃ w, orP.IsWitness0 ![0, 0] w ∧
      r = sqNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (orP.Aᴴ *ᵥ w))} = {2} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, SpanProgram.IsWitness0, Matrix.one_mulVec]
    constructor
    · rintro ⟨w, ⟨hw, -⟩, rfl⟩
      have hw' : w () = 1 := by simpa [ip, orP, dotProduct] using hw
      rw [sqNorm_two]
      simp [Matrix.mulVec, dotProduct, SpanProgram.A, orP, hw']
      norm_num
    · rintro rfl
      refine ⟨fun _ => 1, ⟨by simp [ip, orP, dotProduct], ?_⟩, ?_⟩
      · funext i
        rw [orP_proj_apply]
        fin_cases i <;> simp
      · rw [sqNorm_two]
        simp [Matrix.mulVec, dotProduct, SpanProgram.A, orP]
        norm_num
  rw [hset, csInf_singleton]

lemma orP_wsize_01 : orP.wsize (fun _ => 1) ![0, 1] = 1 := by
  refine orP_wsize_one _ orP_eval_01 1 ⟨⟨![0, 1], by simp, by simp⟩, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  have h1 : w 1 = 1 := by simpa using hw
  rw [h1]
  simp only [norm_one, one_pow]
  nlinarith [sq_nonneg ‖w 0‖]

lemma orP_wsize_10 : orP.wsize (fun _ => 1) ![1, 0] = 1 := by
  refine orP_wsize_one _ (by rw [orP_eval]; decide) 1 ⟨⟨![1, 0], by simp, by simp⟩, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  have h0 : w 0 = 1 := by simpa using hw
  rw [h0]
  simp only [norm_one, one_pow]
  nlinarith [sq_nonneg ‖w 1‖]

lemma orP_wsize_11 : orP.wsize (fun _ => 1) ![1, 1] = 1 / 2 := by
  refine orP_wsize_one _ (by rw [orP_eval]; decide) (1 / 2)
    ⟨⟨![1 / 2, 1 / 2], by norm_num, by norm_num⟩, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  have hs : w 0 + w 1 = 1 := by simpa using hw
  have hpar := parallelogram_law_with_norm ℂ (w 0) (w 1)
  rw [hs, norm_one] at hpar
  nlinarith [sq_nonneg ‖w 0 - w 1‖]

lemma fin2_fun_cases (x : Fin 2 → Fin 2) :
    x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
  have h0 : x 0 = 0 ∨ x 0 = 1 := by omega
  have h1 : x 1 = 0 ∨ x 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; funext i; fin_cases i <;> simp [h0, h1]
  · right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; funext i; fin_cases i <;> simp [h0, h1]

/-- **`wsize(orP) = 2`**, attained at `00`. -/
lemma orP_wsizeOn : orP.wsizeOn (fun _ => 1) Finset.univ = 2 := by
  unfold SpanProgram.wsizeOn
  haveI : Nonempty (Finset.univ : Finset (Fin 2 → Fin 2)) := ⟨⟨![0, 0], Finset.mem_univ _⟩⟩
  apply le_antisymm
  · refine ciSup_le fun x => ?_
    rcases fin2_fun_cases x.1 with h | h | h | h <;> rw [h]
    · rw [orP_wsize_00]
    · rw [orP_wsize_01]; norm_num
    · rw [orP_wsize_10]; norm_num
    · rw [orP_wsize_11]; norm_num
  · have hb : BddAbove (Set.range fun x : (Finset.univ : Finset (Fin 2 → Fin 2)) =>
        orP.wsize (fun _ => 1) x) := (Set.finite_range _).bddAbove
    have := le_ciSup hb ⟨![0, 0], Finset.mem_univ _⟩
    rwa [orP_wsize_00] at this

/-- `orP` satisfies the hypothesis `0 < wsize(P, 𝒟)` of `Theorem83` on `𝒟 = B²`, and computes OR there
(the hypothesis of `Theorem61Lower` with `f = OR`). -/
lemma orP_hyps :
    0 < orP.wsizeOn (fun _ => 1) Finset.univ ∧
      ∀ x : (Finset.univ : Finset (Fin 2 → Fin 2)),
        orP.eval x.1 = if x.1 0 = 1 ∨ x.1 1 = 1 then 1 else 0 := by
  refine ⟨by rw [orP_wsizeOn]; norm_num, fun x => orP_eval x.1⟩

/-! ## All hypotheses at once for Theorems 8.7 and 8.9, Lemma 8.10 -/

/-- One vertex on each side, no edge, `|t⟩ = 1`: `A_G = 0` has the eigenvalue-zero eigenvector `|τ⟩`
with `|⟨t|ψ_T⟩|² = 1 · ‖ψ‖²`. With an eigenbasis of `A_{G'}` (`exists_eigenbasis`), every hypothesis of
`Theorem87` holds with `δ = 1`. -/
lemma theorem87_hyps :
    let ψ : Unit ⊕ Unit → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
    ψ ≠ 0 ∧ adjacency (0 : Matrix Unit Unit ℂ) *ᵥ ψ = 0 ∧
      (1 : ℝ) * sqNorm ψ ≤ ‖ip (fun _ : Unit => (1 : ℂ)) (fun i => ψ (Sum.inl i))‖ ^ 2 ∧
      ∃ (β : Unit ⊕ (Unit ⊕ Unit) → Unit ⊕ (Unit ⊕ Unit) → ℂ) (ρ : Unit ⊕ (Unit ⊕ Unit) → ℝ),
        IsOrthonormalEigenbasis (adjacency (addOutput (fun _ : Unit => (1 : ℂ))
          (0 : Matrix Unit Unit ℂ))) β ρ := by
  intro ψ
  refine ⟨fun h => by simpa [ψ] using congrFun h (Sum.inl ()), ?_, ?_, exists_eigenbasis
    (adjacency_isHermitian _)⟩
  · simp [adjacency, Matrix.fromBlocks_mulVec]
  · simp [ψ, sqNorm, ip, dotProduct]

/-- `X = 0` on `ℂ`, `|t⟩ = |φ⟩ = 1`, `δ = 1`, and `X' = [[1]]` with the eigenvector `1`: every hypothesis
of `Theorem89` and `Lemma810`. -/
lemma theorem89_hyps :
    (0 : Matrix Unit Unit ℂ).PosSemidef ∧ (fun _ : Unit => (1 : ℂ)) ≠ 0 ∧
      (0 : Matrix Unit Unit ℂ) *ᵥ (fun _ => 1) = 0 ∧
      (1 : ℝ) * sqNorm (fun _ : Unit => (1 : ℂ)) ≤ ‖ip (fun _ : Unit => (1 : ℂ)) (fun _ => 1)‖ ^ 2 ∧
      IsOrthonormalEigenbasis ((0 : Matrix Unit Unit ℂ) +
        Matrix.vecMulVec (fun _ : Unit => (1 : ℂ)) (star fun _ => 1))
        (fun (_ : Unit) (_ : Unit) => (1 : ℂ)) (fun _ => 1) := by
  refine ⟨Matrix.PosSemidef.zero, fun h => by simpa using congrFun h (), by simp, ?_, rfl, ?_, ?_⟩
  · simp [sqNorm, ip, dotProduct]
  · intro k l
    simp [ip, dotProduct]
  · intro k
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec]

/-- **Theorem 8.9 needs `|φ⟩ ≠ 0`** (reading R5). With `|φ⟩ = 0` the hypothesis `|⟨t|φ⟩|² ≥ δ‖|φ⟩‖²`
holds for every `δ`, and for `X = 0`, `|t⟩ = 1`, `δ = 8`, `Λ = 1` the left side is `8 > 4`. -/
theorem theorem89_false_without_nonzero :
    ¬ ∀ (δ : ℝ), δ * sqNorm (0 : Unit → ℂ) ≤ ‖ip (fun _ : Unit => (1 : ℂ)) 0‖ ^ 2 →
      δ * ∑ k ∈ Finset.univ.filter (fun _ : Unit => (1 : ℝ) ≤ 1 ∧
          ip (fun _ : Unit => (1 : ℂ)) (fun _ => 1) ≠ 0),
        1 / (1 : ℝ) * ‖ip (fun _ : Unit => (1 : ℂ)) (fun _ => 1)‖ ^ 2 ≤ 4 * 1 := by
  intro h
  have := h 8 (by simp [sqNorm, ip])
  have hip : ip (fun _ : Unit => (1 : ℂ)) (fun _ => 1) = 1 := by simp [ip, dotProduct]
  simp [hip] at this
  norm_num at this

/-- **Lemma 2.2's second form needs `|t⟩ ≠ 0`** (reading R4). For `|t⟩ = 0`, `f_P(x) = 1`, while
`Π(x)A†|t⟩ = 0` lies in every range. -/
theorem lemma22_second_false_at_zero :
    let P : SpanProgram 0 Unit Unit := ⟨fun _ => 0, fun _ _ => 0, fun _ => none⟩
    P.eval (fun i => Fin.elim0 i) = 1 ∧
      P.Proj (fun i => Fin.elim0 i) *ᵥ (P.Aᴴ *ᵥ P.target) ∈
        LinearMap.range (Matrix.mulVecLin (P.Proj (fun i => Fin.elim0 i) * P.Aᴴ *
          (1 - ((sqNorm P.target : ℂ)⁻¹) • Matrix.vecMulVec P.target (star P.target)))) := by
  intro P
  refine ⟨?_, ⟨0, ?_⟩⟩
  swap
  · rw [Matrix.mulVecLin_apply, mulVec_zero]
    have h0 : P.target = 0 := rfl
    rw [h0, mulVec_zero, mulVec_zero]
  unfold SpanProgram.eval
  rw [ite_eq_left]
  have : P.target = 0 := rfl
  rw [this]
  exact Submodule.zero_mem _

/-! ## The printed `≤ 16c²` of Theorem 8.3 (reading R9, issue SPANALG-3) -/

/-- One bit, `V = ℂ`, `|t⟩ = 2`, one input vector `1` labeled `(1, 1)`. On `x = 0` it is `0`, and the
only witness is `|w'⟩ = 1/2`, so `wsize(P, 0) = |A†|w'⟩|² = 1/4`. -/
def toyP : SpanProgram 1 Unit Unit where
  target := fun _ => 2
  vec := fun _ _ => 1
  label := fun _ => some (0, 1)

lemma toyP_eval : toyP.eval (fun _ => 0) = 0 := by
  unfold SpanProgram.eval
  rw [ite_eq_right]
  have he : {i | toyP.Avail (fun _ => 0) i} = ∅ := by
    ext i
    simp [SpanProgram.Avail, SpanProgram.availB, toyP]
  rw [he, Set.image_empty, Submodule.span_empty, Submodule.mem_bot]
  intro h0
  have := congrFun h0 ()
  simp [toyP] at this

lemma toyP_wsize : toyP.wsize (fun _ => 1) (fun _ => 0) = 1 / 4 := by
  unfold SpanProgram.wsize
  rw [ite_eq_right (by rw [toyP_eval]; decide)]
  have hS : toyP.Smat (fun _ => 1) = 1 := by
    ext i j
    simp [SpanProgram.Smat, SpanProgram.costW, toyP, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hS]
  have hset : {r | ∃ w, toyP.IsWitness0 (fun _ => 0) w ∧
      r = sqNorm ((1 : Matrix Unit Unit ℂ) *ᵥ (toyP.Aᴴ *ᵥ w))} = {1 / 4} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, SpanProgram.IsWitness0, Matrix.one_mulVec]
    constructor
    · rintro ⟨w, ⟨hw, -⟩, rfl⟩
      have hw' : w () = 1 / 2 := by
        have : 2 * w () = 1 := by simpa [ip, toyP, dotProduct] using hw
        linear_combination this / 2
      simp [sqNorm, Matrix.mulVec, dotProduct, SpanProgram.A, toyP, hw']
      norm_num
    · rintro rfl
      refine ⟨fun _ => 1 / 2, ⟨by simp [ip, toyP, dotProduct], ?_⟩, ?_⟩
      · funext i
        simp [SpanProgram.Proj, SpanProgram.Avail, SpanProgram.availB, toyP]
      · simp [sqNorm, Matrix.mulVec, dotProduct, SpanProgram.A, toyP]
        norm_num
  rw [hset, csInf_singleton]

lemma toyP_wsizeOn : toyP.wsizeOn (fun _ => 1) {fun _ => 0} = 1 / 4 := by
  unfold SpanProgram.wsizeOn
  have : ∀ x : ({fun _ => 0} : Finset (Fin 1 → Fin 2)), toyP.wsize (fun _ => 1) x = 1 / 4 := by
    rintro ⟨x, hx⟩
    rw [Finset.mem_singleton] at hx
    subst hx
    exact toyP_wsize
  simp only [this, ciSup_const]

lemma toyP_wsizeOn' : toyP.wsizeOn 1 {fun _ => 0} = 1 / 4 :=
  toyP_wsizeOn

/-- **The printed Theorem 8.3**, with the chain `≤ 8c²(1 + 1/wsize(P,𝒟)) ≤ 16c²` for every `𝒟`. -/
def Theorem83Printed : Prop :=
  ∀ (n : ℕ) (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (P : SpanProgram n ι I) (D : Finset (Fin n → Fin 2)), 0 < P.wsizeOn 1 D →
    ∃ (ι' I' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype I') (_ : DecidableEq I')
      (P' : SpanProgram n ι' I'),
      (∀ x, P'.eval x = P.eval x) ∧ ∀ x ∈ D,
        P.eval x = 0 → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
          (β : κ → (ι' ⊕ I') ⊕ (Unit ⊕ I') → ℂ) (ρ : κ → ℝ),
          IsOrthonormalEigenbasis (P'.graphAdj x) β ρ → ∀ c : ℝ, 0 ≤ c →
          ∑ k ∈ univ.filter (fun k => |ρ k| ≤ c / P.wsizeOn 1 D),
              ‖ip (β k) (Pi.single outVertex 1)‖ ^ 2 ≤ 8 * c ^ 2 * (1 + 1 / P.wsizeOn 1 D) ∧
            8 * c ^ 2 * (1 + 1 / P.wsizeOn 1 D) ≤ 16 * c ^ 2

/-- **The printed chain of (8.8) is false** for `toyP` on `𝒟 = {0}`, where `wsize(P, 𝒟) = 1/4`: with
`c = 1` its last step says `40 ≤ 16`. Every `P'` has an eigenbasis, so the claim is not vacuous. -/
theorem printed83_false : ¬ Theorem83Printed := by
  intro h
  obtain ⟨ι', I', _, _, _, _, P', -, hP'⟩ :=
    h 1 Unit Unit toyP {fun _ => 0} (by rw [toyP_wsizeOn']; norm_num)
  obtain ⟨β, ρ, hβ⟩ := exists_eigenbasis (adjacency_isHermitian (P'.biadj fun _ => 0))
  have := (hP' (fun _ => 0) (Finset.mem_singleton_self _) toyP_eval _ β ρ hβ 1 zero_le_one).2
  rw [toyP_wsizeOn'] at this
  norm_num at this

/-! ## The hypotheses of `Theorem14Lower` -/

/-- `ADVGEN`'s exact scan algorithm for OR on `n + 1` bits (inputs `{0} ∪ {weight one}`) satisfies the
hypotheses of `Theorem14Lower`: a projective measurement, and error at most `1/10` with the bit query. -/
lemma theorem14_hyps (n : ℕ) :
    IsProjective (labelMeasurement fun w : Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2) =>
        orFn w.2.2) ∧
      ComputesOn (scan n) (fun x : orInputs n => xorQuery (Fin (n + 1) → Fin 2) x.1)
        (labelMeasurement fun w : Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2) => orFn w.2.2)
        orF Set.univ (1 / 10) := by
  refine ⟨isProjective_labelMeasurement _, fun x hx => ?_⟩
  have := scan_computesOn (n := n) x hx
  linarith

end

end QCertBench.SPANALG
