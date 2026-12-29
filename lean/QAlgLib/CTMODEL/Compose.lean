import QAlgLib.CTMODEL.Basic

/-!
# CTMODEL: programs, composition and relabeling (proof)

* `programUnitary_claim`, `exactIsZeroError_claim`, `padTensor_claim`.
* `composition_claim` (block (a), Tan25 Lemma A.1's induction on `L` with errors `εᵢ`),
  `tanLemma21_claim`, `liuComposition_claim`, `programComposition_claim`.
* `relabel_claim` (block (c)).
-/

namespace QAlgLib.CTMODEL

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

/-! ## Programs -/

lemma ctMat_mem_unitaryGroup (k : ℕ) (g : CTGate k) : ctMat k g ∈ unitaryGroup (Qubits k) ℂ :=
  (gates_unitary k g.toGate).1

lemma progOp_mem_unitaryGroup {n : ℕ} (C : Program n) : progOp C ∈ unitaryGroup (Qubits n) ℂ :=
  Circuit.eval_mem_unitaryGroup ctMat ctMat_mem_unitaryGroup C

lemma progOp_append {n : ℕ} (C₁ C₂ : Program n) : progOp (C₁ ++ C₂) = progOp C₂ * progOp C₁ :=
  Circuit.eval_append ctMat C₁ C₂

lemma progOp_nil {n : ℕ} : progOp ([] : Program n) = 1 :=
  rfl

lemma tCount_append {n : ℕ} (C₁ C₂ : Program n) : tCount (C₁ ++ C₂) = tCount C₁ + tCount C₂ :=
  List.countP_append

lemma tCount_nil {n : ℕ} : tCount ([] : Program n) = 0 :=
  rfl

lemma progOp_mapWires {k n : ℕ} (e : Fin k ↪ Fin n) (C : Program k) :
    progOp (Circuit.mapWires e C) = embed e (progOp C) :=
  AE.eval_mapWires ctMat e C

lemma tCount_mapWires {k n : ℕ} (e : Fin k ↪ Fin n) (C : Program k) :
    tCount (Circuit.mapWires e C) = tCount C :=
  AE.count_mapWires _ e C

theorem programUnitary_claim : ProgramUnitary :=
  ⟨ctMat_mem_unitaryGroup, fun _ => progOp_mem_unitaryGroup⟩

theorem exactIsZeroError_claim : ExactIsZeroError := by
  intro n m C U
  rw [ExactImpl, MCGATE.cleanImpl_iff_J, implementsWithin_iff_norm, norm_le_zero_iff, sub_eq_zero]
  rfl

theorem padTensor_claim : PadTensor := by
  intro a k V
  have h : Fin.castLEEmb (Nat.le_add_right a k) = Fin.castAddEmb k := by
    ext i
    rfl
  rw [pad, h]
  exact (tensor_claim a k V 1).1

/-! ## Composition -/

lemma composition_aux (n M : ℕ) : ∀ (L : ℕ) (m : Fin L → ℕ) (hm : ∀ i, m i ≤ M)
    (V : ∀ i, Op (n + m i)) (U : Fin L → Op n) (ε : Fin L → ℝ),
    (∀ i, V i ∈ unitaryGroup (Qubits (n + m i)) ℂ) → (∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) →
    (∀ i, ImplementsWithin (V i) (U i) (ε i)) →
      (List.ofFn fun i => pad (Nat.add_le_add_left (hm i) n) (V i)).prod ∈
          unitaryGroup (Qubits (n + M)) ℂ ∧
        ImplementsWithin (List.ofFn fun i => pad (Nat.add_le_add_left (hm i) n) (V i)).prod
          (List.ofFn U).prod (∑ i, ε i) := by
  intro L
  induction L with
  | zero =>
    intro m hm V U ε _ _ _
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨one_mem _, implementsWithin_one n M⟩
  | succ L ih =>
    intro m hm V U ε hV hU h
    obtain ⟨hW, hWi⟩ := ih (fun i => m i.succ) (fun i => hm i.succ) (fun i => V i.succ)
      (fun i => U i.succ) (fun i => ε i.succ) (fun i => hV i.succ) (fun i => hU i.succ)
      (fun i => h i.succ)
    have hUr : (List.ofFn fun i : Fin L => U i.succ).prod ∈ unitaryGroup (Qubits n) ℂ :=
      Submonoid.list_prod_mem _ fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hU i.succ
    have hP := pad_mem_unitaryGroup (Nat.add_le_add_left (hm 0) n) (hV 0)
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    refine ⟨mul_mem hP hW, ?_⟩
    have := implementsWithin_mul (norm_le_one_of_unitary hP) (norm_le_one_of_unitary hUr) hWi
      (implementsWithin_pad (hm 0) (h 0))
    rwa [add_comm (∑ i : Fin L, ε i.succ)] at this

theorem composition_claim : Composition :=
  fun n L M m hm V U ε hV hU h => composition_aux n M L m hm V U ε hV hU h

theorem tanLemma21_claim : TanLemma21 := by
  intro n L m V U ε hV hU h
  have := composition_claim n L (Finset.univ.sup m) m
    (fun i => Finset.le_sup (f := m) (Finset.mem_univ i)) V U (fun _ => ε) hV hU h
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem liuComposition_claim : LiuComposition := by
  intro n m V₁ V₂ U₁ U₂ ε₁ ε₂ _ hV₂ hU₁ _ h₁ h₂
  exact implementsWithin_mul (norm_le_one_of_unitary hV₂) (norm_le_one_of_unitary hU₁) h₁ h₂

/-! ## Composition of programs -/

lemma programComposition_eps (n M : ℕ) : ∀ (L : ℕ) (m ℓ : Fin L → ℕ) (U : Fin L → Op n)
    (ε : Fin L → ℝ), (∀ i, m i ≤ M) → (∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) →
    (∀ i, EpsApprox (U i) (ε i) (ℓ i) (m i)) →
      EpsApprox (List.ofFn U).prod (∑ i, ε i) (∑ i, ℓ i) M := by
  intro L
  induction L with
  | zero =>
    intro m ℓ U ε _ _ _
    refine ⟨[], rfl, ?_⟩
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact implementsWithin_one n M
  | succ L ih =>
    intro m ℓ U ε hm hU h
    obtain ⟨Cr, hCr, hCri⟩ := ih (fun i => m i.succ) (fun i => ℓ i.succ) (fun i => U i.succ)
      (fun i => ε i.succ) (fun i => hm i.succ) (fun i => hU i.succ) (fun i => h i.succ)
    obtain ⟨C₀, hC₀, hC₀i⟩ := h 0
    have hUr : (List.ofFn fun i : Fin L => U i.succ).prod ∈ unitaryGroup (Qubits n) ℂ :=
      Submonoid.list_prod_mem _ fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hU i.succ
    refine ⟨Cr ++ Circuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left (hm 0) n)) C₀, ?_, ?_⟩
    · rw [tCount_append, tCount_mapWires, hCr, hC₀, Fin.sum_univ_succ, add_comm]
    · rw [progOp_append, progOp_mapWires, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
      have hP := pad_mem_unitaryGroup (Nat.add_le_add_left (hm 0) n) (progOp_mem_unitaryGroup C₀)
      have := implementsWithin_mul (norm_le_one_of_unitary hP) (norm_le_one_of_unitary hUr) hCri
        (implementsWithin_pad (hm 0) hC₀i)
      rwa [add_comm (∑ i : Fin L, ε i.succ)] at this

lemma programComposition_exact (n M : ℕ) : ∀ (L : ℕ) (m ℓ : Fin L → ℕ) (U : Fin L → Op n),
    (∀ i, m i ≤ M) → (∀ i, HasExactImpl (U i) (ℓ i) (m i)) →
      HasExactImpl (List.ofFn U).prod (∑ i, ℓ i) M := by
  intro L
  induction L with
  | zero =>
    intro m ℓ U _ _
    refine ⟨[], rfl, ?_⟩
    simp only [List.ofFn_zero, List.prod_nil]
    exact MCGATE.cleanImpl_nil' ctMat
  | succ L ih =>
    intro m ℓ U hm h
    obtain ⟨Cr, hCr, hCri⟩ := ih (fun i => m i.succ) (fun i => ℓ i.succ) (fun i => U i.succ)
      (fun i => hm i.succ) (fun i => h i.succ)
    obtain ⟨C₀, hC₀, hC₀i⟩ := h 0
    refine ⟨Cr ++ Circuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left (hm 0) n)) C₀, ?_, ?_⟩
    · rw [tCount_append, tCount_mapWires, hCr, hC₀, Fin.sum_univ_succ, add_comm]
    · have hpl := MCGATE.cleanImpl_place ctMat (Function.Embedding.refl (Fin n))
        (Fin.castLEEmb (hm 0)) hC₀i
      rw [embed_refl, ← castLEEmb_eq_sumEmb] at hpl
      rw [List.ofFn_succ, List.prod_cons]
      exact MCGATE.cleanImpl_append ctMat hCri hpl

theorem programComposition_claim : ProgramComposition := by
  intro n L M m ℓ U ε hm
  exact ⟨fun hU h => programComposition_eps n M L m ℓ U ε hm hU h,
    fun h => programComposition_exact n M L m ℓ U hm h⟩

/-! ## Relabeling (block (c)) -/

theorem relabel_claim : Relabel := by
  refine ⟨fun k n m m' e f V U ε h => implementsWithin_place e f h,
    fun k n e C => ⟨tCount_mapWires e C, progOp_mapWires e C⟩, ?_⟩
  intro k n m m' e U ε ℓ hm
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, hCi⟩
    refine ⟨Circuit.mapWires (MCGATE.sumEmb e (Fin.castLEEmb hm)) C, ?_, ?_⟩
    · rw [tCount_mapWires, hC]
    · rw [progOp_mapWires]
      exact implementsWithin_place e _ hCi
  · rintro ⟨C, hC, hCi⟩
    exact ⟨Circuit.mapWires (MCGATE.sumEmb e (Fin.castLEEmb hm)) C, by rw [tCount_mapWires, hC],
      MCGATE.cleanImpl_place ctMat e _ hCi⟩

end

end QAlgLib.CTMODEL
