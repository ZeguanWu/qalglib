import QCertBench.MCGATE.Basic
import QCertBench.EXACTUNIV.Multi
import QCertBench.AE.Program

/-!
# MCGATE: clean work composes (proof of claim (5))

* `cleanImpl_iff_J`: a clean implementation is the matrix identity `C J = J U`, with EXACTUNIV's
  isometry `J : |x⟩ ↦ |x⟩|0…0⟩` (`ψ ⊗ |0^w⟩ = J ψ`, `tensor_ket_zero`).
* `cleanImpl_append`: products; `cleanImpl_place`: a clean circuit placed on other wires by
  `sumEmb e f` (work wires into work wires) implements `embed e V`; `cleanImpl_substW`:
  substitution with a shared work register; `cleanImpl_inverse`: the inverse circuit implements `U†`.
-/

namespace QCertBench.MCGATE

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {G : ℕ → Type} (I : ∀ k, G k → Op k)

/-! ## `J` and clean implementations -/

lemma mul_J_apply {n m w : ℕ} (M : Matrix (Qubits n) (Qubits (m + w)) ℂ) (z : Qubits n)
    (x : Qubits m) : (M * EXACTUNIV.J m w) z x = M z (Fin.append x 0) := by
  rw [mul_apply, Finset.sum_eq_single (Fin.append x 0)]
  · simp only [EXACTUNIV.J, of_apply]
    split_ifs with h
    · rw [mul_one]
    · exact (h rfl).elim
  · intro y _ hy
    simp only [EXACTUNIV.J, of_apply]
    split_ifs with h
    · exact (hy h).elim
    · rw [mul_zero]
  · simp

lemma J_mul_apply {m w k : ℕ} (U : Matrix (Qubits m) (Qubits k) ℂ) (z : Qubits (m + w))
    (x : Qubits k) :
    (EXACTUNIV.J m w * U) z x =
      if ∀ j, z (Fin.natAdd m j) = 0 then U (EXACTUNIV.dataOf z) x else 0 := by
  rw [mul_apply]
  simp only [EXACTUNIV.J, of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hw
  · rw [Finset.sum_eq_single (EXACTUNIV.dataOf z)]
    · rw [ite_eq_left ((EXACTUNIV.append_ext_iff z _).2 ⟨rfl, hw⟩)]
    · intro y _ hy
      rw [ite_eq_right fun h => hy ((EXACTUNIV.append_ext_iff z y).1 (h.trans (by rfl))).1.symm]
    · simp
  · refine Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_right fun h => hw ((EXACTUNIV.append_ext_iff z y).1 (h.trans (by rfl))).2]

/-- `ψ ⊗ |0^w⟩ = J ψ`. -/
lemma tensor_ket_zero {m w : ℕ} (ψ : State m) :
    tensor ψ (ket (0 : Qubits w)) = WithLp.toLp 2 (EXACTUNIV.J m w *ᵥ WithLp.ofLp ψ) := by
  ext z
  rw [tensor_apply, ket_apply]
  show _ = (EXACTUNIV.J m w *ᵥ WithLp.ofLp ψ) z
  rw [Matrix.mulVec, dotProduct]
  have h := J_mul_apply (k := 1) (Matrix.of fun x (_ : Qubits 1) => WithLp.ofLp ψ x) z 0
  rw [mul_apply] at h
  simp only [of_apply] at h
  rw [h]
  by_cases hw : ∀ j, z (Fin.natAdd m j) = 0
  · rw [ite_eq_left (show (fun j => z (Fin.natAdd m j)) = 0 from funext hw), ite_eq_left hw,
      mul_one]
    rfl
  · rw [ite_eq_right (show ¬((fun j => z (Fin.natAdd m j)) = 0) from fun h => hw (congrFun h)),
      ite_eq_right hw, mul_zero]

/-- **A clean implementation is `C J = J U`.** -/
lemma cleanImpl_iff_J {m w : ℕ} (C : Circuit G (m + w)) (U : Op m) :
    CleanImpl I C U ↔ Circuit.eval I C * EXACTUNIV.J m w = EXACTUNIV.J m w * U := by
  have key : ∀ ψ : State m,
      act (Circuit.eval I C) (tensor ψ (ket (0 : Qubits w))) = tensor (act U ψ) (ket 0) ↔
        (Circuit.eval I C * EXACTUNIV.J m w) *ᵥ WithLp.ofLp ψ =
          (EXACTUNIV.J m w * U) *ᵥ WithLp.ofLp ψ := by
    intro ψ
    rw [tensor_ket_zero, tensor_ket_zero, act_eq, act_eq, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    constructor
    · intro h
      simpa using congrArg WithLp.ofLp h
    · intro h
      rw [h]
  unfold CleanImpl
  simp only [key]
  constructor
  · intro h
    ext z x
    have h' := congrFun (h (ket x)) z
    simpa [ket, Matrix.mulVec, dotProduct, Pi.single_apply] using h'
  · intro h ψ
    rw [h]

/-! ## Products -/

lemma cleanImpl_append {m w : ℕ} {C₁ C₂ : Circuit G (m + w)} {U₁ U₂ : Op m}
    (h₁ : CleanImpl I C₁ U₁) (h₂ : CleanImpl I C₂ U₂) : CleanImpl I (C₁ ++ C₂) (U₂ * U₁) := by
  intro ψ
  rw [Circuit.eval_append, AA.act_mul_apply, h₁, h₂, AA.act_mul_apply]

lemma cleanImpl_nil' {m w : ℕ} : CleanImpl I ([] : Circuit G (m + w)) 1 := by
  intro ψ
  rw [Circuit.eval_nil, act_one, act_one]
  rfl

/-! ## Placement on other wires -/

lemma sumEmb_castAdd {a b c d : ℕ} (e : Fin a ↪ Fin c) (f : Fin b ↪ Fin d) (i : Fin a) :
    sumEmb e f (Fin.castAdd b i) = Fin.castAdd d (e i) := by
  simp [sumEmb, finSumFinEquiv_symm_apply_castAdd]

lemma sumEmb_natAdd {a b c d : ℕ} (e : Fin a ↪ Fin c) (f : Fin b ↪ Fin d) (j : Fin b) :
    sumEmb e f (Fin.natAdd a j) = Fin.natAdd c (f j) := by
  simp [sumEmb, finSumFinEquiv_symm_apply_natAdd]

lemma append_comp_sumEmb {a b c d : ℕ} (e : Fin a ↪ Fin c) (f : Fin b ↪ Fin d)
    (p : Qubits c) (q : Qubits d) :
    (Fin.append p q) ∘ sumEmb e f = Fin.append (p ∘ e) (q ∘ f) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Function.comp_apply, sumEmb_castAdd, Fin.append_left, Fin.append_left]
    rfl
  · rw [Function.comp_apply, sumEmb_natAdd, Fin.append_right, Fin.append_right]
    rfl

/-- The work part of a label. -/
def workOf {m w : ℕ} (z : Qubits (m + w)) : Qubits w := fun j => z (Fin.natAdd m j)

lemma append_data_work {m w : ℕ} (z : Qubits (m + w)) :
    Fin.append (EXACTUNIV.dataOf z) (workOf z) = z := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

lemma not_mem_range_castAdd {a b c d : ℕ} {e : Fin a ↪ Fin c} {f : Fin b ↪ Fin d} {j : Fin c} :
    (∀ i, sumEmb e f i ≠ Fin.castAdd d j) ↔ ∀ i, e i ≠ j := by
  constructor
  · intro h i hi
    exact h (Fin.castAdd b i) (by rw [sumEmb_castAdd, hi])
  · intro h k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [sumEmb_castAdd]
      exact fun hi => h i (Fin.castAdd_injective _ _ hi)
    · rw [sumEmb_natAdd]
      exact fun hi => castAdd_ne_natAdd j (f i) hi.symm

lemma not_mem_range_natAdd {a b c d : ℕ} {e : Fin a ↪ Fin c} {f : Fin b ↪ Fin d} {j : Fin d} :
    (∀ i, sumEmb e f i ≠ Fin.natAdd c j) ↔ ∀ i, f i ≠ j := by
  constructor
  · intro h i hi
    exact h (Fin.natAdd a i) (by rw [sumEmb_natAdd, hi])
  · intro h k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [sumEmb_castAdd]
      exact fun hi => castAdd_ne_natAdd (e i) j hi
    · rw [sumEmb_natAdd]
      exact fun hi => h i (Fin.natAdd_injective _ _ hi)

/-- **Placement**: a clean implementation put on other wires, its work wires into work wires. -/
lemma cleanImpl_place {k n w w' : ℕ} (e : Fin k ↪ Fin n) (f : Fin w ↪ Fin w')
    {D : Circuit G (k + w)} {V : Op k} (h : CleanImpl I D V) :
    CleanImpl I (Circuit.mapWires (sumEmb e f) D) (embed e V) := by
  rw [cleanImpl_iff_J] at h ⊢
  rw [AE.eval_mapWires]
  ext z x
  rw [mul_J_apply, embed_apply, J_mul_apply]
  have hz := append_data_work z
  set p := EXACTUNIV.dataOf z
  set q := workOf z
  rw [← hz, append_comp_sumEmb, append_comp_sumEmb]
  have hM : ∀ (r : Qubits k) (s : Qubits w) (r' : Qubits k),
      Circuit.eval I D (Fin.append r s) (Fin.append r' 0) = if s = 0 then V r r' else 0 := by
    intro r s r'
    have := congrFun (congrFun h (Fin.append r s)) r'
    rw [mul_J_apply, J_mul_apply] at this
    rw [this]
    have hd : EXACTUNIV.dataOf (Fin.append r s) = r := funext fun i => Fin.append_left _ _ _
    have hw : (∀ j, Fin.append r s (Fin.natAdd k j) = 0) ↔ s = 0 := by
      simp only [Fin.append_right]
      exact ⟨fun h => funext h, fun h j => by rw [h]; rfl⟩
    simp only [hd, hw]
  have h0 : (0 : Qubits w') ∘ f = 0 := rfl
  rw [h0, hM]
  have hdz : EXACTUNIV.dataOf (Fin.append p q) = p := funext fun i => Fin.append_left _ _ _
  have hwz : (∀ j, Fin.append p q (Fin.natAdd n j) = 0) ↔ q = 0 := by
    simp only [Fin.append_right]
    exact ⟨fun h => funext h, fun h j => by rw [h]; rfl⟩
  simp only [hwz, embed_apply]
  -- the two conditions agree
  by_cases hq : q = 0
  · rw [hq]
    have hag : Agree (sumEmb e f) (Fin.append p 0) (Fin.append x 0) ↔ Agree e p x := by
      constructor
      · intro hA j hj
        have := hA (Fin.castAdd w' j) (not_mem_range_castAdd.2 hj)
        rwa [Fin.append_left, Fin.append_left] at this
      · intro hA k' hk
        refine Fin.addCases (fun j hk => ?_) (fun j _ => ?_) k' hk
        · rw [Fin.append_left, Fin.append_left]
          exact hA j (not_mem_range_castAdd.1 hk)
        · rw [Fin.append_right, Fin.append_right]
    simp only [h0, hag, ite_true]
  · rw [ite_eq_right hq]
    split_ifs with hA hqf
    · exfalso
      apply hq
      funext j
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun hqf i
      · simp only [not_exists] at hj
        have := hA (Fin.natAdd n j) (not_mem_range_natAdd.2 hj)
        rwa [Fin.append_right, Fin.append_right] at this
    · rfl
    · rfl

/-! ## Substitution -/

lemma substW_cons {G' : ℕ → Type} {w : ℕ} (f : ∀ k, G k → Circuit G' (k + w)) {n : ℕ}
    (i : Instr G n) (C : Circuit G n) :
    substW f (i :: C) =
      Circuit.mapWires (sumEmb i.wires (Function.Embedding.refl (Fin w))) (f i.arity i.gate) ++
        substW f C := by
  simp [substW, List.flatMap_cons]

lemma cleanImpl_substW {G' : ℕ → Type} (I' : ∀ k, G' k → Op k) {w : ℕ}
    (f : ∀ k, G k → Circuit G' (k + w)) (hf : ∀ (k : ℕ) (g : G k), CleanImpl I' (f k g) (I k g))
    {n : ℕ} (C : Circuit G n) : CleanImpl I' (substW f C) (Circuit.eval I C) := by
  induction C with
  | nil => exact cleanImpl_nil' I'
  | cons i C ih =>
    rw [substW_cons, Circuit.eval_cons]
    exact cleanImpl_append I' (cleanImpl_place I' i.wires _ (hf i.arity i.gate)) ih

lemma size_substW {G' : ℕ → Type} {w : ℕ} (f : ∀ k, G k → Circuit G' (k + w)) {n : ℕ}
    (C : Circuit G n) :
    Circuit.size (substW f C) = (C.map fun i => Circuit.size (f i.arity i.gate)).sum := by
  rw [substW, size_flatMap]
  simp [size_mapWires]

lemma count_substW {G' : ℕ → Type} {w : ℕ} (f : ∀ k, G k → Circuit G' (k + w)) {n : ℕ}
    (C : Circuit G n) (p : ∀ k, G' k → Bool) :
    Circuit.count p (substW f C) = (C.map fun i => Circuit.count p (f i.arity i.gate)).sum := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    rw [substW_cons, Circuit.count, List.countP_append, ← Circuit.count, ← Circuit.count, ih,
      AE.count_mapWires, List.map_cons, List.sum_cons]

lemma twoQubit_substW {G' : ℕ → Type} {w : ℕ} (f : ∀ k, G k → Circuit G' (k + w))
    (hf : ∀ (k : ℕ) (g : G k), TwoQubit (f k g)) {n : ℕ} (C : Circuit G n) :
    TwoQubit (substW f C) :=
  twoQubit_flatMap C _ fun i _ => twoQubit_mapWires _ (hf i.arity i.gate)

/-! ## The inverse -/

lemma cleanImpl_inverse (adj : ∀ k, G k → G k)
    (hI : ∀ (k : ℕ) (g : G k), I k g ∈ unitaryGroup (Qubits k) ℂ)
    (hadj : ∀ (k : ℕ) (g : G k), I k (adj k g) = (I k g)ᴴ) {m w : ℕ} {C : Circuit G (m + w)}
    {U : Op m} (hU : U ∈ unitaryGroup (Qubits m) ℂ) (h : CleanImpl I C U) :
    CleanImpl I (Circuit.inverse adj C) Uᴴ := by
  rw [cleanImpl_iff_J] at h ⊢
  rw [Circuit.eval_inverse I adj hadj]
  have hC := Circuit.eval_mem_unitaryGroup I hI C
  have h1 : (Circuit.eval I C)ᴴ * Circuit.eval I C = 1 := by
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff').1 hC
  have h2 : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff).1 hU
  calc (Circuit.eval I C)ᴴ * EXACTUNIV.J m w
      = (Circuit.eval I C)ᴴ * EXACTUNIV.J m w * (U * Uᴴ) := by rw [h2, Matrix.mul_one]
    _ = (Circuit.eval I C)ᴴ * (Circuit.eval I C * EXACTUNIV.J m w) * Uᴴ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = EXACTUNIV.J m w * Uᴴ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-! ## Claim (5) -/

/-- **Claim (5)**: clean work composes. -/
theorem cleanCompose_claim : CleanCompose := by
  refine ⟨fun G I m w C₁ C₂ U₁ U₂ h₁ h₂ => ⟨cleanImpl_append I h₁ h₂, size_append C₁ C₂,
      fun t₁ t₂ => twoQubit_append.2 ⟨t₁, t₂⟩⟩,
    fun G I k n w w' e f D V h => ⟨cleanImpl_place I e f h, size_mapWires _ D,
      fun t => twoQubit_mapWires _ t⟩,
    fun G G' I I' w f hf n C => ⟨cleanImpl_substW I I' f hf C, size_substW f C,
      fun p => count_substW f C p, fun t => twoQubit_substW f t C⟩,
    fun G I adj hI hadj m w C U hU h => ⟨cleanImpl_inverse I adj hI hadj hU h,
      size_inverse adj C, fun t => twoQubit_inverse adj t⟩⟩

end

end QCertBench.MCGATE
