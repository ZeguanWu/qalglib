import QCertBench.PATCOMPOSE.Compose
import QCertBench.CPTP.Theorems
import QCertBench.PATTERNSEM.Channel

/-!
# PATCOMPOSE: the branches and the realized map of a composite (proof)

* The branches of `𝒫₂𝒫₁` are the pairs of branches of `𝒫₁` and `𝒫₂` (`splitL`, `splitR`, `join`,
  `outcomesEquiv`): `V ∖ O₂ = (V₁ ∖ O₁) ∪ (V₂ ∖ O₂)`, a disjoint union.
* `branches`: the claim `Branches`, with `branchMap_compose`.
* `realize_compose`: summing `A_{s₂} A_{s₁} ρ A_{s₁}† A_{s₂}†` over the pairs gives `T₂(T₁(ρ))`
  ("the composite pattern `𝒫₂𝒫₁` realizes `T₂T₁`"); `Σ_𝐬 A_𝐬† A_𝐬 = I` for the composite from
  item PATTERNSEM's identity for `𝒫₁` and `𝒫₂`, so the realized map is a channel
  (`compositionality`).
-/

namespace QCertBench.PATCOMPOSE

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.CPTP

noncomputable section

universe u c

variable {Q : Type*} [DecidableEq Q] {P₁ P₂ : Pattern Q}

/-! ## The measured qubits of a composite -/

lemma outcomeMap_of_mem (P : Pattern Q) (s : Outcomes P) {a : Q} (ha : a ∈ P.V \ P.O) :
    outcomeMap P s a = s ⟨a, ha⟩ :=
  dite_eq_left ha

lemma mem_left (h₂ : P₂.Valid) (hc : Composable P₁ P₂) {a : Q} (ha : a ∈ P₁.V \ P₁.O) :
    a ∈ (compose P₂ P₁).V \ (compose P₂ P₁).O := by
  obtain ⟨ha₁, haO⟩ := Finset.mem_sdiff.1 ha
  refine Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ ha₁, fun h => haO ?_⟩
  exact mem_O₁_of_mem hc ha₁ (h₂.1.2.1 h)

lemma mem_right {a : Q} (ha : a ∈ P₂.V \ P₂.O) : a ∈ (compose P₂ P₁).V \ (compose P₂ P₁).O := by
  obtain ⟨ha₂, haO⟩ := Finset.mem_sdiff.1 ha
  exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ ha₂, haO⟩

lemma not_mem_right (hc : Composable P₁ P₂) {a : Q} (ha : a ∈ P₁.V \ P₁.O) :
    a ∉ P₂.V \ P₂.O := fun h =>
  (Finset.mem_sdiff.1 ha).2 (mem_O₁_of_mem hc (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 h).1)

lemma mem_cases (hc : Composable P₁ P₂) {a : Q}
    (ha : a ∈ (compose P₂ P₁).V \ (compose P₂ P₁).O) : a ∈ P₁.V \ P₁.O ∨ a ∈ P₂.V \ P₂.O := by
  obtain ⟨haV, haO⟩ := Finset.mem_sdiff.1 ha
  by_cases ha₁ : a ∈ P₁.V \ P₁.O
  · exact Or.inl ha₁
  · refine Or.inr (Finset.mem_sdiff.2 ⟨?_, haO⟩)
    rcases Finset.mem_union.1 haV with h | h
    · have hO : a ∈ P₁.O := by
        by_contra hO
        exact ha₁ (Finset.mem_sdiff.2 ⟨h, hO⟩)
      rw [← hc.1] at hO
      exact (Finset.mem_inter.1 hO).2
    · exact h

/-! ## Splitting and joining branches -/

/-- The branch of `𝒫₁` a branch of `𝒫₂𝒫₁` passes through. -/
def splitL (s : Outcomes (compose P₂ P₁)) : Outcomes P₁ :=
  fun a => outcomeMap (compose P₂ P₁) s a.1

/-- The branch of `𝒫₂` a branch of `𝒫₂𝒫₁` passes through. -/
def splitR (s : Outcomes (compose P₂ P₁)) : Outcomes P₂ :=
  fun a => outcomeMap (compose P₂ P₁) s a.1

/-- The branch of `𝒫₂𝒫₁` through the branches `s₁` of `𝒫₁` and `s₂` of `𝒫₂`. -/
def join (s₁ : Outcomes P₁) (s₂ : Outcomes P₂) : Outcomes (compose P₂ P₁) :=
  fun a => if a.1 ∈ P₁.V \ P₁.O then outcomeMap P₁ s₁ a.1 else outcomeMap P₂ s₂ a.1

lemma splitsAs_split (s : Outcomes (compose P₂ P₁)) : SplitsAs P₁ P₂ s (splitL s) (splitR s) :=
  ⟨fun _ ha => outcomeMap_of_mem P₁ _ ha, fun _ ha => outcomeMap_of_mem P₂ _ ha⟩

lemma splitsAs_join (h₂ : P₂.Valid) (hc : Composable P₁ P₂) (s₁ : Outcomes P₁)
    (s₂ : Outcomes P₂) : SplitsAs P₁ P₂ (join s₁ s₂) s₁ s₂ := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [outcomeMap_of_mem _ _ (mem_left h₂ hc ha), join, ite_eq_left ha]
  · rw [outcomeMap_of_mem _ _ (mem_right ha), join, ite_eq_right (not_mem_right hc · ha)]

lemma eq_of_splitsAs (hc : Composable P₁ P₂) {s s' : Outcomes (compose P₂ P₁)}
    {s₁ : Outcomes P₁} {s₂ : Outcomes P₂} (hs : SplitsAs P₁ P₂ s s₁ s₂)
    (hs' : SplitsAs P₁ P₂ s' s₁ s₂) : s = s' := by
  funext a
  rw [← outcomeMap_of_mem _ s a.2, ← outcomeMap_of_mem _ s' a.2]
  rcases mem_cases hc a.2 with h | h
  · rw [← hs.1 a.1 h, hs'.1 a.1 h]
  · rw [← hs.2 a.1 h, hs'.2 a.1 h]

lemma eq_split_of_splitsAs {s : Outcomes (compose P₂ P₁)} {s₁ : Outcomes P₁} {s₂ : Outcomes P₂}
    (hs : SplitsAs P₁ P₂ s s₁ s₂) : s₁ = splitL s ∧ s₂ = splitR s := by
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩
  · rw [← outcomeMap_of_mem _ s₁ a.2, hs.1 a.1 a.2]
    rfl
  · rw [← outcomeMap_of_mem _ s₂ a.2, hs.2 a.1 a.2]
    rfl

/-- **The branches of `𝒫₂𝒫₁` are the pairs of branches.** -/
def outcomesEquiv (h₂ : P₂.Valid) (hc : Composable P₁ P₂) :
    Outcomes (compose P₂ P₁) ≃ Outcomes P₁ × Outcomes P₂ where
  toFun s := (splitL s, splitR s)
  invFun p := join p.1 p.2
  left_inv s := eq_of_splitsAs hc (splitsAs_join h₂ hc _ _) (splitsAs_split s)
  right_inv p := by
    obtain ⟨e1, e2⟩ := eq_split_of_splitsAs (splitsAs_join h₂ hc p.1 p.2)
    exact Prod.ext e1.symm e2.symm

/-! ## The claim `Branches` -/

theorem branches : Branches.{u} := by
  intro Q _ P₁ P₂ h₁ h₂ hc
  refine ⟨fun s₁ s₂ => ⟨join s₁ s₂, splitsAs_join h₂ hc s₁ s₂,
      fun s hs => eq_of_splitsAs hc hs (splitsAs_join h₂ hc s₁ s₂)⟩,
    fun s => ⟨(splitL s, splitR s), splitsAs_split s, fun p hp => ?_⟩,
    fun s s₁ s₂ hs => LinearMap.ext fun v => branchMap_compose h₁ h₂ hc s s₁ s₂ hs v⟩
  obtain ⟨e1, e2⟩ := eq_split_of_splitsAs hp
  exact Prod.ext e1 e2

/-! ## The realized map -/

/-- The matrix of a composite of linear maps between registers. -/
lemma linMat_comp {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (f : VState B →ₗ[ℂ] VState C) (g : VState A →ₗ[ℂ] VState B) :
    linMat (f ∘ₗ g) = linMat f * linMat g := by
  ext y x
  rw [Matrix.mul_apply]
  show f (g (vket x)) y = _
  rw [apply_eq_sum_linMat f (g (vket x)) y]
  rfl

lemma linMat_comp3 {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] (f : VState C →ₗ[ℂ] VState D)
    (g : VState B →ₗ[ℂ] VState C) (h : VState A →ₗ[ℂ] VState B) :
    linMat (f ∘ₗ g ∘ₗ h) = linMat f * linMat g * linMat h := by
  rw [linMat_comp, linMat_comp, Matrix.mul_assoc]

lemma linMat_castReg_self (S : Finset Q) : linMat (castReg S S) = 1 := by
  ext y x
  rw [linMat, of_apply, castReg_self, vket_apply, one_apply]

lemma linMat_castReg_isometry {S T : Finset Q} (h : S = T) :
    (linMat (castReg S T))ᴴ * linMat (castReg S T) = 1 := by
  subst h
  rw [linMat_castReg_self, conjTranspose_one, Matrix.one_mul]

lemma branchMat_compose (h₁ : P₁.Valid) (h₂ : P₂.Valid) (hc : Composable P₁ P₂)
    (s : Outcomes (compose P₂ P₁)) :
    branchMat (compose P₂ P₁) s =
      branchMat P₂ (splitR s) * linMat (castReg P₁.O P₂.I) * branchMat P₁ (splitL s) :=
  (congrArg linMat (LinearMap.ext fun v => branchMap_compose h₁ h₂ hc s _ _ (splitsAs_split s) v :
    branchMap (compose P₂ P₁) s =
      branchMap P₂ (splitR s) ∘ₗ castReg P₁.O P₂.I ∘ₗ branchMap P₁ (splitL s))).trans
    (linMat_comp3 _ _ _)

/-- Kraus maps compose when the operators are the products along a bijection of the indices. -/
lemma kraus_compose {X Y Z W T S₁ S₂ : Type*} [Fintype X] [Fintype Z] [Fintype W] [Fintype T]
    [Fintype S₁] [Fintype S₂] (B : T → Matrix Y X ℂ) (M₁ : S₁ → Matrix Z X ℂ) (K : Matrix W Z ℂ)
    (M₂ : S₂ → Matrix Y W ℂ) (e : T ≃ S₁ × S₂) (hB : ∀ t, B t = M₂ (e t).2 * K * M₁ (e t).1)
    (ρ : Matrix X X ℂ) :
    ∑ t, B t * ρ * (B t)ᴴ =
      ∑ s₂, M₂ s₂ * (K * (∑ s₁, M₁ s₁ * ρ * (M₁ s₁)ᴴ) * Kᴴ) * (M₂ s₂)ᴴ := by
  simp only [hB, conjTranspose_mul, Matrix.mul_assoc]
  rw [Fintype.sum_equiv e _
      (fun p => M₂ p.2 * (K * (M₁ p.1 * (ρ * ((M₁ p.1)ᴴ * (Kᴴ * (M₂ p.2)ᴴ)))))) fun _ => rfl,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- `Σ B† B = 1` from the same identities for the factors and `K† K = 1`. -/
lemma kraus_sum_compose {X Y Z W T S₁ S₂ : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [Fintype T] [Fintype S₁] [Fintype S₂] [DecidableEq X] [DecidableEq Z] [DecidableEq W]
    (B : T → Matrix Y X ℂ) (M₁ : S₁ → Matrix Z X ℂ) (K : Matrix W Z ℂ)
    (M₂ : S₂ → Matrix Y W ℂ) (e : T ≃ S₁ × S₂) (hB : ∀ t, B t = M₂ (e t).2 * K * M₁ (e t).1)
    (h₁ : ∑ s₁, (M₁ s₁)ᴴ * M₁ s₁ = 1) (hK : Kᴴ * K = 1) (h₂ : ∑ s₂, (M₂ s₂)ᴴ * M₂ s₂ = 1) :
    ∑ t, (B t)ᴴ * B t = 1 := by
  classical
  simp only [hB, conjTranspose_mul]
  rw [Fintype.sum_equiv e _
      (fun p => (M₁ p.1)ᴴ * (Kᴴ * (M₂ p.2)ᴴ) * (M₂ p.2 * K * M₁ p.1)) fun _ => rfl,
    Fintype.sum_prod_type]
  have hs : ∀ s₁, ∑ s₂, (M₁ s₁)ᴴ * (Kᴴ * (M₂ s₂)ᴴ) * (M₂ s₂ * K * M₁ s₁) = (M₁ s₁)ᴴ * M₁ s₁ := by
    intro s₁
    have e2 : ∑ s₂, (M₁ s₁)ᴴ * (Kᴴ * (M₂ s₂)ᴴ) * (M₂ s₂ * K * M₁ s₁) =
        (M₁ s₁)ᴴ * (Kᴴ * (∑ s₂, (M₂ s₂)ᴴ * M₂ s₂) * K) * M₁ s₁ := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    rw [e2, h₂, Matrix.mul_one, hK, Matrix.mul_one]
  rw [Finset.sum_congr rfl fun s₁ _ => hs s₁]
  exact h₁

/-- **The composite realizes `T₂T₁`** (DKP07 Theorem 1, the composition case, as its proof shows). -/
theorem realize_compose (h₁ : P₁.Valid) (h₂ : P₂.Valid) (hc : Composable P₁ P₂)
    (ρ : Matrix (VQubits {a // a ∈ P₁.I}) (VQubits {a // a ∈ P₁.I}) ℂ) :
    realize (compose P₂ P₁) ρ = realize P₂ (castOp P₁.O P₂.I (realize P₁ ρ)) :=
  kraus_compose (branchMat (compose P₂ P₁)) (branchMat P₁) (linMat (castReg P₁.O P₂.I))
    (branchMat P₂) (outcomesEquiv h₂ hc) (fun s => branchMat_compose h₁ h₂ hc s) ρ

/-- `Σ_𝐬 A_𝐬† A_𝐬 = I` for the composite. -/
theorem sum_branchMat_compose (h₁ : P₁.Valid) (h₂ : P₂.Valid) (hc : Composable P₁ P₂) :
    ∑ s, (branchMat (compose P₂ P₁) s)ᴴ * branchMat (compose P₂ P₁) s = 1 :=
  kraus_sum_compose (branchMat (compose P₂ P₁)) (branchMat P₁) (linMat (castReg P₁.O P₂.I))
    (branchMat P₂) (outcomesEquiv h₂ hc) (fun s => branchMat_compose h₁ h₂ hc s)
    (sum_branchMat P₁ h₁) (linMat_castReg_isometry hc.2) (sum_branchMat P₂ h₂)

/-- **The claim `Compositionality`.** -/
theorem compositionality : Compositionality.{u, c} := by
  intro Q _ P₁ P₂ h₁ h₂ hc
  have hk : IsKrausRep (realize (compose P₂ P₁)) (branchMat (compose P₂ P₁))
      (branchMat (compose P₂ P₁)) := isKrausRep_realize (compose P₂ P₁)
  have hs := sum_branchMat_compose h₁ h₂ hc
  refine ⟨fun ρ => realize_compose h₁ h₂ hc ρ, ?_, ?_⟩
  · exact isCompletelyPositive_of_kraus hk
  · exact isTracePreserving_of_kraus hs hk

end

end QCertBench.PATCOMPOSE
