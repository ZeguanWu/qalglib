import QAlgLib.CTMODEL.Statement
import QAlgLib.MCGATE.Main

/-!
# CTMODEL: the error model (proof)

* `implementsWithin_iff_norm`: `ImplementsWithin V U ε` is `‖V J − J U‖ ≤ ε` in Mathlib's operator
  norm on matrices (`Matrix.Norms.L2Operator`).
* `J`: `Jᴴ J = 1`, `‖J‖ ≤ 1`, `(U ⊗ I) J = J U`, `(J Jᴴ) |x 0⟩ = |x 0⟩`.
* `norm_embed_le`: `embed` is norm-contractive (a copy of item `CASQLSP`'s lemma of the same name,
  `CASQLSP/OpBounds.lean`, re-checked here: `embed` is a unital `⋆`-algebra homomorphism).
* `pointwise_form`: the error in coordinates.
* `implementsWithin_mul`: Liu26's two-factor composition.
* `implementsWithin_place`: placement on other wires (block (c)).
-/

namespace QAlgLib.CTMODEL

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

/-! ## The norm -/

lemma implementsWithin_iff_norm {n m : ℕ} (V : Op (n + m)) (U : Op n) (ε : ℝ) :
    ImplementsWithin V U ε ↔ ‖V * J n m - J n m * U‖ ≤ ε :=
  Iff.rfl

lemma implementsWithin_nonneg {n m : ℕ} {V : Op (n + m)} {U : Op n} {ε : ℝ}
    (h : ImplementsWithin V U ε) : 0 ≤ ε :=
  (norm_nonneg _).trans h

lemma implementsWithin_mono {n m : ℕ} {V : Op (n + m)} {U : Op n} {ε ε' : ℝ}
    (h : ImplementsWithin V U ε) (hε : ε ≤ ε') : ImplementsWithin V U ε' :=
  h.trans hε

instance instNontrivialOp (n : ℕ) : Nontrivial (Op n) :=
  inferInstance

lemma norm_le_one_of_unitary {n : ℕ} {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) :
    ‖V‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary hV).le

/-! ## `J` -/

lemma J_apply {n m : ℕ} (z : Qubits (n + m)) (x : Qubits n) :
    J n m z x = if z = Fin.append x 0 then 1 else 0 :=
  rfl

lemma append_zero_inj {n m : ℕ} {x x' : Qubits n} :
    (Fin.append x (0 : Qubits m) = Fin.append x' 0) ↔ x = x' := by
  constructor
  · intro h
    funext i
    have := congrFun h (Fin.castAdd m i)
    rwa [Fin.append_left, Fin.append_left] at this
  · rintro rfl
    rfl

lemma J_conj_mul_J (n m : ℕ) : (J n m)ᴴ * J n m = 1 := by
  ext x x'
  rw [MCGATE.mul_J_apply, conjTranspose_apply, J_apply, Matrix.one_apply]
  by_cases h : x = x'
  · subst h
    simp
  · rw [ite_eq_right (fun h' => h (append_zero_inj.1 h').symm), ite_eq_right h, star_zero]

lemma norm_J_le (n m : ℕ) : ‖J n m‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (J n m)
  rw [J_conj_mul_J, CStarRing.norm_one] at h
  nlinarith [norm_nonneg (J n m)]

lemma norm_J_conj_le (n m : ℕ) : ‖(J n m)ᴴ‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose]
  exact norm_J_le n m

/-- The wires off the first `n` are the last `m`. -/
lemma agree_castAdd_iff {n m : ℕ} (z y : Qubits (n + m)) :
    Agree (Fin.castAddEmb m) z y ↔ ∀ j, z (Fin.natAdd n j) = y (Fin.natAdd n j) := by
  constructor
  · intro h j
    exact h _ fun i hi => castAdd_ne_natAdd i j hi
  · intro h k hk
    refine Fin.addCases (fun i hk => ?_) (fun j _ => h j) k hk
    exact absurd rfl (hk i)

/-- `(U ⊗ I) J = J U`. -/
lemma embed_castAdd_mul_J {n m : ℕ} (U : Op n) :
    embed (Fin.castAddEmb m) U * J n m = J n m * U := by
  ext z x
  rw [MCGATE.mul_J_apply, MCGATE.J_mul_apply, embed_apply]
  have hx : (Fin.append x (0 : Qubits m)) ∘ (Fin.castAddEmb m) = x :=
    funext fun i => Fin.append_left _ _ _
  have hz : z ∘ (Fin.castAddEmb m) = EXACTUNIV.dataOf z := rfl
  rw [hx, hz]
  have hA : Agree (Fin.castAddEmb m) z (Fin.append x 0) ↔ ∀ j, z (Fin.natAdd n j) = 0 := by
    rw [agree_castAdd_iff]
    simp only [Fin.append_right, Pi.zero_apply]
  by_cases h : ∀ j, z (Fin.natAdd n j) = 0
  · rw [if_pos (hA.2 h), if_pos h]
  · rw [if_neg (mt hA.1 h), if_neg h]

/-- `J Jᴴ` fixes the columns of `J`. -/
lemma J_mul_conj_apply_append {n m : ℕ} (w : Qubits (n + m)) (u : Qubits n) :
    (J n m * (J n m)ᴴ) w (Fin.append u 0) = J n m w u := by
  have := MCGATE.mul_J_apply (J n m * (J n m)ᴴ) w u
  rw [← this, Matrix.mul_assoc, J_conj_mul_J, Matrix.mul_one]

/-! ## `embed` is contractive (copied from item `CASQLSP`, `OpBounds.lean`) -/

/-- `embed w` as a unital `⋆`-algebra homomorphism. -/
def embedHom {k n : ℕ} (w : Fin k ↪ Fin n) : Op k →⋆ₐ[ℂ] Op n where
  toFun := embed w
  map_one' := embed_one w
  map_mul' U V := embed_mul w U V
  map_zero' := embed_zero w
  map_add' U V := embed_add w U V
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [embed_smul, embed_one]
  map_star' U := by
    simp only [star_eq_conjTranspose]
    exact embed_conjTranspose w U

lemma norm_embed_le {k n : ℕ} (w : Fin k ↪ Fin n) (U : Op k) : ‖embed w U‖ ≤ ‖U‖ :=
  NonUnitalStarAlgHom.norm_apply_le (embedHom w) U

lemma embed_sub {k n : ℕ} (w : Fin k ↪ Fin n) (U V : Op k) :
    embed w (U - V) = embed w U - embed w V := by
  rw [sub_eq_add_neg, embed_add, sub_eq_add_neg, ← neg_one_smul ℂ V, embed_smul, neg_one_smul]

/-! ## The error in coordinates -/

lemma toCLM_apply {n m : ℕ} (A : Matrix (Qubits (n + m)) (Qubits n) ℂ) (ψ : State n) :
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) ψ =
      WithLp.toLp 2 (A *ᵥ WithLp.ofLp ψ) :=
  rfl

/-- **`PointwiseForm`.** -/
theorem pointwise_form {n m : ℕ} (V : Op (n + m)) (U : Op n) (ε : ℝ) :
    ImplementsWithin V U ε ↔
      0 ≤ ε ∧ ∀ ψ : State n,
        ‖act V (tensor ψ (ket (0 : Qubits m))) - tensor (act U ψ) (ket 0)‖ ≤ ε * ‖ψ‖ := by
  have key : ∀ ψ : State n,
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * J n m - J n m * U)) ψ =
        act V (tensor ψ (ket (0 : Qubits m))) - tensor (act U ψ) (ket 0) := by
    intro ψ
    rw [toCLM_apply, MCGATE.tensor_ket_zero, MCGATE.tensor_ket_zero, act_eq, act_eq,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  constructor
  · intro h
    have hε := implementsWithin_nonneg h
    refine ⟨hε, fun ψ => ?_⟩
    rw [← key]
    exact ((ContinuousLinearMap.opNorm_le_iff hε).1 h) ψ
  · rintro ⟨hε, h⟩
    refine (ContinuousLinearMap.opNorm_le_iff hε).2 fun ψ => ?_
    rw [key]
    exact h ψ

/-! ## Two factors on a shared register (Liu26 p. 3) -/

/-- **`LiuComposition`**, for contractions `V₂` and `U₁` (unitaries in the claim). -/
theorem implementsWithin_mul {n m : ℕ} {V₁ V₂ : Op (n + m)} {U₁ U₂ : Op n} {ε₁ ε₂ : ℝ}
    (hV₂ : ‖V₂‖ ≤ 1) (hU₁ : ‖U₁‖ ≤ 1) (h₁ : ImplementsWithin V₁ U₁ ε₁)
    (h₂ : ImplementsWithin V₂ U₂ ε₂) : ImplementsWithin (V₂ * V₁) (U₂ * U₁) (ε₁ + ε₂) := by
  rw [implementsWithin_iff_norm] at h₁ h₂ ⊢
  have e : V₂ * V₁ * J n m - J n m * (U₂ * U₁) =
      V₂ * (V₁ * J n m - J n m * U₁) + (V₂ * J n m - J n m * U₂) * U₁ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e]
  have hε₁ := (norm_nonneg _).trans h₁
  have hε₂ := (norm_nonneg _).trans h₂
  calc ‖V₂ * (V₁ * J n m - J n m * U₁) + (V₂ * J n m - J n m * U₂) * U₁‖
      ≤ ‖V₂ * (V₁ * J n m - J n m * U₁)‖ + ‖(V₂ * J n m - J n m * U₂) * U₁‖ := norm_add_le _ _
    _ ≤ ‖V₂‖ * ‖V₁ * J n m - J n m * U₁‖ + ‖V₂ * J n m - J n m * U₂‖ * ‖U₁‖ :=
        add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
    _ ≤ 1 * ε₁ + ε₂ * 1 := by
        gcongr
    _ = ε₁ + ε₂ := by ring

lemma implementsWithin_one (n m : ℕ) : ImplementsWithin (1 : Op (n + m)) (1 : Op n) 0 := by
  rw [implementsWithin_iff_norm, Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero]

/-! ## Placement on other wires (block (c)) -/

lemma castAddEmb_trans_sumEmb {k n m m' : ℕ} (e : Fin k ↪ Fin n) (f : Fin m ↪ Fin m') :
    (Fin.castAddEmb m).trans (MCGATE.sumEmb e f) = e.trans (Fin.castAddEmb m') := by
  ext i
  simp only [Function.Embedding.trans_apply, Fin.coe_castAddEmb, MCGATE.sumEmb_castAdd]

/-- `embed (sumEmb e f) (J Jᴴ)` fixes the columns of the larger `J`. -/
lemma embed_JJ_mul_J {k n m m' : ℕ} (e : Fin k ↪ Fin n) (f : Fin m ↪ Fin m') :
    embed (MCGATE.sumEmb e f) (J k m * (J k m)ᴴ) * J n m' = J n m' := by
  ext z x
  rw [MCGATE.mul_J_apply, embed_apply, MCGATE.append_comp_sumEmb]
  have h0 : (0 : Qubits m') ∘ f = 0 := rfl
  rw [h0, J_mul_conj_apply_append, J_apply, J_apply]
  by_cases hz : z = Fin.append x 0
  · subst hz
    rw [if_pos (Agree.refl _ _), MCGATE.append_comp_sumEmb, h0, if_pos rfl, if_pos rfl]
  · rw [if_neg hz]
    split_ifs with hA hc
    · exfalso
      apply hz
      refine eq_of_agree_of_comp_eq hA ?_
      rw [hc, MCGATE.append_comp_sumEmb, h0]
    · rfl
    · rfl

/-- **Block (c)**: an implementation placed on other wires implements the placed operator to the
same error. -/
theorem implementsWithin_place {k n m m' : ℕ} (e : Fin k ↪ Fin n) (f : Fin m ↪ Fin m')
    {V : Op (k + m)} {U : Op k} {ε : ℝ} (h : ImplementsWithin V U ε) :
    ImplementsWithin (embed (MCGATE.sumEmb e f) V) (embed e U) ε := by
  rw [implementsWithin_iff_norm] at h ⊢
  set s := MCGATE.sumEmb e f
  have hU : embed s (embed (Fin.castAddEmb m) U) = embed (Fin.castAddEmb m') (embed e U) := by
    rw [← AE.embed_trans, ← AE.embed_trans, castAddEmb_trans_sumEmb]
  have e1 : embed s ((V * J k m - J k m * U) * (J k m)ᴴ) * J n m' =
      embed s V * J n m' - J n m' * embed e U := by
    rw [← embed_castAdd_mul_J (m := m) U, ← Matrix.sub_mul, Matrix.mul_assoc, embed_mul,
      Matrix.mul_assoc, embed_JJ_mul_J, embed_sub, Matrix.sub_mul, hU, embed_castAdd_mul_J]
  rw [← e1]
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  calc ‖embed s ((V * J k m - J k m * U) * (J k m)ᴴ) * J n m'‖
      ≤ ‖embed s ((V * J k m - J k m * U) * (J k m)ᴴ)‖ * ‖J n m'‖ := l2_opNorm_mul _ _
    _ ≤ ‖(V * J k m - J k m * U) * (J k m)ᴴ‖ * 1 :=
        mul_le_mul (norm_embed_le _ _) (norm_J_le n m') (norm_nonneg _) (norm_nonneg _)
    _ ≤ (‖V * J k m - J k m * U‖ * ‖(J k m)ᴴ‖) * 1 :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) zero_le_one
    _ ≤ (ε * 1) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h (norm_J_conj_le k m) (norm_nonneg _) hε)
          zero_le_one
    _ = ε := by ring

/-! ## Padding -/

lemma castLEEmb_eq_sumEmb {n a b : ℕ} (h : a ≤ b) :
    Fin.castLEEmb (Nat.add_le_add_left h n) =
      MCGATE.sumEmb (Function.Embedding.refl (Fin n)) (Fin.castLEEmb h) := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [MCGATE.sumEmb_castAdd]
    rfl
  · rw [MCGATE.sumEmb_natAdd]
    rfl

lemma implementsWithin_pad {n a b : ℕ} (h : a ≤ b) {V : Op (n + a)} {U : Op n} {ε : ℝ}
    (hV : ImplementsWithin V U ε) : ImplementsWithin (pad (Nat.add_le_add_left h n) V) U ε := by
  have := implementsWithin_place (Function.Embedding.refl (Fin n)) (Fin.castLEEmb h) hV
  rwa [embed_refl, ← castLEEmb_eq_sumEmb] at this

lemma pad_mem_unitaryGroup {a b : ℕ} (h : a ≤ b) {V : Op a} (hV : V ∈ unitaryGroup (Qubits a) ℂ) :
    pad h V ∈ unitaryGroup (Qubits b) ℂ :=
  embed_mem_unitaryGroup _ hV

end

end QAlgLib.CTMODEL
