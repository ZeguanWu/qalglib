import QCertBench.SPANALG.Witness

/-!
# SPANALG: the graphs `G_P(x)` and Theorem 8.5

Proof module.

* `adjacency_mulVec_inl`, `adjacency_mulVec_inr`, `addOutput_mulVec_apply`, `addOutput_conj_mulVec_*`: the
  rows of `A_G` and of `A_{G'}` (Definition 8.1, (8.17)).
* `biadj_eq`: `B_{G_P(x)}` is `G'` for `B_G = (A; Π̄(x))` and `|t'⟩ = (|t⟩, 0)` (the proof of Theorem 8.3).
* `graphAdj_TV`, `graphAdj_TI`, `graphAdj_out`, `graphAdj_UI`: the equations (8.6a)–(8.6d) at `ρ = 0`;
  (8.6c) reads `⟨t|ψ_{T,V}⟩` (issue SPANALG-4).
* `eigvecOne`, `eigvecZero`: the vectors of the proof of Theorem 8.5, `(0, −1, Π(x)|w⟩)` and
  `(|w'⟩, −A†|w'⟩, 0)`.
* `theorem85_claim`.
-/

namespace QCertBench.SPANALG

open Matrix Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

@[scoped simp] lemma fun_zero_eq {α : Type*} : (fun _ : α => (0 : ℂ)) = 0 := rfl

/-! ## Rows of `A_G` and `A_{G'}` -/

section Rows

variable {T U : Type*} [Fintype T] [Fintype U]

lemma adjacency_mulVec_inl (B : Matrix T U ℂ) (ψ : T ⊕ U → ℂ) (i : T) :
    (adjacency B *ᵥ ψ) (Sum.inl i) = (B *ᵥ fun j => ψ (Sum.inr j)) i := by
  simp [adjacency, fromBlocks_mulVec, Function.comp_def]

lemma adjacency_mulVec_inr (B : Matrix T U ℂ) (ψ : T ⊕ U → ℂ) (j : U) :
    (adjacency B *ᵥ ψ) (Sum.inr j) = (Bᴴ *ᵥ fun i => ψ (Sum.inl i)) j := by
  simp [adjacency, fromBlocks_mulVec, Function.comp_def]

lemma addOutput_mulVec_apply (t : T → ℂ) (B : Matrix T U ℂ) (v : Unit ⊕ U → ℂ) (i : T) :
    (addOutput t B *ᵥ v) i = t i * v (Sum.inl ()) + (B *ᵥ fun j => v (Sum.inr j)) i := by
  simp [addOutput, Function.comp_def, Matrix.mulVec, dotProduct]

lemma addOutput_conj_mulVec_out (t : T → ℂ) (B : Matrix T U ℂ) (u : T → ℂ) :
    ((addOutput t B)ᴴ *ᵥ u) (Sum.inl ()) = ip t u := by
  simp [addOutput, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mulVec,
    Matrix.mulVec, dotProduct, ip_apply]

lemma addOutput_conj_mulVec_inr (t : T → ℂ) (B : Matrix T U ℂ) (u : T → ℂ) (j : U) :
    ((addOutput t B)ᴴ *ᵥ u) (Sum.inr j) = (Bᴴ *ᵥ u) j := by
  simp [addOutput, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mulVec]

/-- The rows of `A_{G'}` on `T`. -/
lemma adjOut_T (t : T → ℂ) (B : Matrix T U ℂ) (ψ : T ⊕ (Unit ⊕ U) → ℂ) (i : T) :
    (adjacency (addOutput t B) *ᵥ ψ) (Sum.inl i) =
      t i * ψ outVertex + (B *ᵥ fun j => ψ (Sum.inr (Sum.inr j))) i := by
  rw [adjacency_mulVec_inl, addOutput_mulVec_apply]
  rfl

/-- The row of `A_{G'}` at the output vertex. -/
lemma adjOut_out (t : T → ℂ) (B : Matrix T U ℂ) (ψ : T ⊕ (Unit ⊕ U) → ℂ) :
    (adjacency (addOutput t B) *ᵥ ψ) outVertex = ip t fun i => ψ (Sum.inl i) := by
  show (adjacency (addOutput t B) *ᵥ ψ) (Sum.inr (Sum.inl ())) = _
  rw [adjacency_mulVec_inr, addOutput_conj_mulVec_out]

/-- The rows of `A_{G'}` on `U`. -/
lemma adjOut_U (t : T → ℂ) (B : Matrix T U ℂ) (ψ : T ⊕ (Unit ⊕ U) → ℂ) (j : U) :
    (adjacency (addOutput t B) *ᵥ ψ) (Sum.inr (Sum.inr j)) =
      (Bᴴ *ᵥ fun i => ψ (Sum.inl i)) j := by
  rw [adjacency_mulVec_inr, addOutput_conj_mulVec_inr]

end Rows

/-! ## The graphs `G_P(x)` -/

namespace SpanProgram

variable {n : ℕ} {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (P : SpanProgram n ι I)

/-- `B_{G_P(x)}` is `G'` for `B_G = (A; Π̄(x))` and the vector `(|t⟩, 0)`. -/
lemma biadj_eq (x : Fin n → Fin 2) :
    P.biadj x = addOutput (Sum.elim P.target 0) (Matrix.fromRows P.A (1 - P.Proj x)) := by
  ext (k | i) (u | j) <;> simp [biadj, addOutput]

lemma graphAdj_eq (x : Fin n → Fin 2) :
    P.graphAdj x = adjacency (addOutput (Sum.elim P.target 0) (Matrix.fromRows P.A (1 - P.Proj x))) := by
  rw [graphAdj, biadj_eq]

lemma one_sub_proj_conjTranspose (x : Fin n → Fin 2) : (1 - P.Proj x)ᴴ = 1 - P.Proj x := by
  rw [conjTranspose_sub, conjTranspose_one, proj_conjTranspose]

/-- (8.6a) at `ρ = 0`: the rows `V`. -/
lemma graphAdj_TV (x : Fin n → Fin 2) (ψ : (ι ⊕ I) ⊕ (Unit ⊕ I) → ℂ) (k : ι) :
    (P.graphAdj x *ᵥ ψ) (Sum.inl (Sum.inl k)) =
      P.target k * ψ outVertex + (P.A *ᵥ fun i => ψ (Sum.inr (Sum.inr i))) k := by
  rw [graphAdj_eq, adjOut_T, fromRows_mulVec]
  rfl

/-- (8.6b) at `ρ = 0`: the rows `I` of `T`. -/
lemma graphAdj_TI (x : Fin n → Fin 2) (ψ : (ι ⊕ I) ⊕ (Unit ⊕ I) → ℂ) (i : I) :
    (P.graphAdj x *ᵥ ψ) (Sum.inl (Sum.inr i)) =
      ((1 - P.Proj x) *ᵥ fun i => ψ (Sum.inr (Sum.inr i))) i := by
  rw [graphAdj_eq, adjOut_T, fromRows_mulVec]
  simp

/-- (8.6c) at `ρ = 0`: the row `μ₀` is `⟨t|ψ_{T,V}⟩`. -/
lemma graphAdj_out (x : Fin n → Fin 2) (ψ : (ι ⊕ I) ⊕ (Unit ⊕ I) → ℂ) :
    (P.graphAdj x *ᵥ ψ) outVertex = ip P.target fun k => ψ (Sum.inl (Sum.inl k)) := by
  rw [graphAdj_eq, adjOut_out, ip_sum_type]
  simp [ip]

/-- (8.6d) at `ρ = 0`: the rows `I` of `U`. -/
lemma graphAdj_UI (x : Fin n → Fin 2) (ψ : (ι ⊕ I) ⊕ (Unit ⊕ I) → ℂ) (i : I) :
    (P.graphAdj x *ᵥ ψ) (Sum.inr (Sum.inr i)) =
      (P.Aᴴ *ᵥ fun k => ψ (Sum.inl (Sum.inl k))) i +
        ((1 - P.Proj x) *ᵥ fun i => ψ (Sum.inl (Sum.inr i))) i := by
  rw [graphAdj_eq, adjOut_U, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mulVec,
    one_sub_proj_conjTranspose]
  rfl

/-- The vector `(0, −1, Π(x)|w⟩)` of the proof of Theorem 8.5. -/
def eigvecOne (x : Fin n → Fin 2) (w : I → ℂ) : (ι ⊕ I) ⊕ (Unit ⊕ I) → ℂ :=
  Sum.elim 0 (Sum.elim (fun _ => -1) (P.Proj x *ᵥ w))

/-- The vector `(|w'⟩, −A†|w'⟩, 0)` of the proof of Theorem 8.5. -/
def eigvecZero (w : ι → ℂ) : (ι ⊕ I) ⊕ (Unit ⊕ I) → ℂ :=
  Sum.elim (Sum.elim w (-(P.Aᴴ *ᵥ w))) 0

lemma eigvecOne_out (x : Fin n → Fin 2) (w : I → ℂ) : P.eigvecOne x w outVertex = -1 := rfl

/-- For a witness, `(0, −1, Π(x)|w⟩)` is an eigenvalue-zero eigenvector of `A_{G_P(x)}`. -/
lemma graphAdj_eigvecOne {x : Fin n → Fin 2} {w : I → ℂ} (hw : P.IsWitness1 x w) :
    P.graphAdj x *ᵥ P.eigvecOne x w = 0 := by
  funext v
  rcases v with (k | i) | (u | i)
  · rw [graphAdj_TV]
    have := congrFun hw k
    simp only [eigvecOne, Sum.elim_inr, outVertex, Sum.elim_inl, Pi.zero_apply] at this ⊢
    rw [this]
    ring
  · rw [graphAdj_TI, one_sub_proj_apply]
    simp only [eigvecOne, Sum.elim_inr, Pi.zero_apply]
    rw [proj_apply]
    split_ifs <;> rfl
  · cases u
    rw [show (Sum.inr (Sum.inl ()) : (ι ⊕ I) ⊕ (Unit ⊕ I)) = outVertex from rfl, graphAdj_out]
    simp [eigvecOne]
  · rw [graphAdj_UI]
    simp [eigvecOne]

lemma sqNorm_eigvecOne (x : Fin n → Fin 2) (w : I → ℂ) :
    sqNorm (P.eigvecOne x w) = 1 + sqNorm (P.Proj x *ᵥ w) := by
  rw [sqNorm_sum_type, sqNorm_sum_type]
  simp [eigvecOne, sqNorm]

/-- For a witness `|w'⟩`, `(|w'⟩, −A†|w'⟩, 0)` solves every equation except the one at `μ₀`. -/
lemma zeroExcept_eigvecZero {x : Fin n → Fin 2} {w : ι → ℂ} (hw : P.Proj x *ᵥ (P.Aᴴ *ᵥ w) = 0) :
    ZeroExceptOutput (P.graphAdj x) (P.eigvecZero w) := by
  intro v hv
  rcases v with (k | i) | (u | i)
  · rw [graphAdj_TV]
    simp [eigvecZero, outVertex]
  · rw [graphAdj_TI]
    simp [eigvecZero]
  · exact absurd rfl hv
  · rw [graphAdj_UI]
    have h := congrFun hw i
    rw [proj_apply] at h
    simp only [eigvecZero, Sum.elim_inl]
    rw [one_sub_proj_apply]
    split_ifs with hi
    · rw [ite_eq_left hi] at h
      rw [h, add_zero]
      rfl
    · simp

end SpanProgram

/-! ## Theorem 8.5 -/

lemma sqNorm_Smat_proj_le {n : ℕ} {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    [DecidableEq I] (P : SpanProgram n ι I) (s : Fin n → ℝ) (x : Fin n → Fin 2) (w : I → ℂ) :
    sqNorm (P.Smat s *ᵥ (P.Proj x *ᵥ w)) ≤ sqNorm (P.Smat s *ᵥ w) := by
  unfold sqNorm
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [SpanProgram.Smat, mulVec_diagonal]
  rw [P.proj_apply]
  split_ifs
  · exact le_rfl
  · simp only [mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem theorem85_claim : Theorem85 := by
  intro n ι I _ _ _ _ P x s _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- a solution with `ψ_{U,0} ≠ 0` gives a witness for `f_P(x) = 1`
    rintro ⟨ψ, hψ, h0⟩
    rw [P.eval_eq_one_iff]
    set u : I → ℂ := fun i => ψ (Sum.inr (Sum.inr i))
    have hTV : ∀ k, P.target k * ψ outVertex + (P.A *ᵥ u) k = 0 := fun k => by
      rw [← P.graphAdj_TV x ψ k]
      exact hψ _ (by simp [outVertex])
    have hTI : P.Proj x *ᵥ u = u := by
      funext i
      have h := hψ (Sum.inl (Sum.inr i)) (by simp [outVertex])
      rw [P.graphAdj_TI, P.one_sub_proj_apply] at h
      rw [P.proj_apply]
      split_ifs with hi
      · rfl
      · rw [ite_eq_right hi] at h
        exact h.symm
    refine ⟨-(ψ outVertex)⁻¹ • u, ?_⟩
    rw [SpanProgram.IsWitness1, mulVec_smul, mulVec_smul, hTI]
    funext k
    have := hTV k
    rw [Pi.smul_apply, smul_eq_mul,
      show (P.A *ᵥ u) k = -(P.target k * ψ outVertex) by linear_combination this]
    field_simp
  · intro h1
    obtain ⟨w, hw⟩ := (P.eval_eq_one_iff x).1 h1
    refine ⟨P.eigvecOne x w, fun v _ => ?_, by rw [P.eigvecOne_out]; norm_num⟩
    rw [P.graphAdj_eigvecOne hw]
    rfl
  · -- a solution with `⟨t|ψ_{T,V}⟩ ≠ 0` gives a witness for `f_P(x) = 0`
    rintro ⟨ψ, hψ, h0⟩
    set v : ι → ℂ := fun k => ψ (Sum.inl (Sum.inl k))
    have hA : P.Proj x *ᵥ (P.Aᴴ *ᵥ v) = 0 := by
      funext i
      have h := hψ (Sum.inr (Sum.inr i)) (by simp [outVertex])
      rw [P.graphAdj_UI, P.one_sub_proj_apply] at h
      rw [P.proj_apply]
      split_ifs with hi
      · rw [ite_eq_left hi, add_zero] at h
        exact h
      · rfl
    refine P.eval_zero_of_witness0 (w := (ip P.target v)⁻¹ • v) ⟨?_, ?_⟩
    · rw [ip_smul_right, inv_mul_cancel₀ h0]
    · rw [mulVec_smul, mulVec_smul, hA, smul_zero]
  · intro h0
    obtain ⟨w, hw1, hw2⟩ := (P.eval_eq_zero_iff x).1 h0
    refine ⟨P.eigvecZero w, P.zeroExcept_eigvecZero hw2, ?_⟩
    show ip P.target w ≠ 0
    rw [hw1]
    exact one_ne_zero
  · intro h1
    obtain ⟨w, hw, hcost⟩ := P.exists_opt_one s h1
    refine ⟨P.eigvecOne x w, P.graphAdj_eigvecOne hw, fun v => rfl, ?_⟩
    show 1 / (1 + P.wsize s x) ≤ ‖(-1 : ℂ)‖ ^ 2 /
      (‖(-1 : ℂ)‖ ^ 2 + sqNorm (P.Smat s *ᵥ (P.Proj x *ᵥ w)))
    simp only [norm_neg, norm_one, one_pow]
    have hle := sqNorm_Smat_proj_le P s x w
    have h0 := sqNorm_nonneg (P.Smat s *ᵥ (P.Proj x *ᵥ w))
    rw [hcost] at hle
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · intro h0 w' hw' hcost
    refine ⟨P.eigvecZero w', P.zeroExcept_eigvecZero hw'.2, fun u => rfl, ?_⟩
    show 1 / (sqNorm w' + P.wsize s x) ≤ ‖ip P.target w'‖ ^ 2 /
      (sqNorm w' + sqNorm (P.Smat s *ᵥ -(P.Aᴴ *ᵥ w')))
    rw [hw'.1, norm_one, one_pow, mulVec_neg, sqNorm_neg, hcost]

end

end QCertBench.SPANALG
