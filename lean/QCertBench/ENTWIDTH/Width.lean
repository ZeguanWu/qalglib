import QCertBench.ENTWIDTH.Monotone
import QCertBench.ENTWIDTH.Trees

/-!
# ENTWIDTH: the widths (VDMB07 Eqs. (15)–(22) and Theorem 3)

* `entWidth_nonneg`, `entWidth_le`, `le_entWidth`: the infimum over trees, for states.
* `sameSize` (Eqs. (16)–(21)): for every tree `T`, `max_{e∈T} E_e(|φ′⟩) ≤ max_{e∈T} E_e(|φ⟩)` by (19) at each
  edge; the infimum over `T` gives `E_wd(|φ′⟩) ≤ E_wd(|φ⟩)` (VDMB07 takes an optimal `T₀` and a maximal edge `e₀`; the
  infimum needs neither).
* `ewd_le_pad`: `E_wd(|φ⟩) ≤ E_wd(|φ⟩_A|0⟩_Ā)` for any placement `e` of the qubits (pruning, `exists_restrict`, and
  `cutEntropy_pad`); `ewd_pad_le`: `E_wd(|ψ⟩|0⟩) ≤ E_wd(|ψ⟩)` (`grow`, `cuts_grow`).
* `theorem3` (Theorem 3): `|ψ⟩ ≥_LOCC |φ⟩` means `|ψ⟩ → |φ⟩_A|0⟩_Ā`, so
  `E_wd(|ψ⟩) ≥ E_wd(|φ⟩_A|0⟩_Ā) ≥ E_wd(|φ⟩)` (Eq. (22) and the padding).
* `eq15` (Eq. (15)): from Eq. (14) at each edge.
-/

namespace QCertBench.ENTWIDTH

open QCertBench.CIRCUIT QCertBench.VREG

noncomputable section

/-! ## The infimum over trees -/

section Inf

variable {V : Type} [Fintype V] [DecidableEq V]

lemma maxCut_entropy_nonneg (T : SubcubicTree V) {ψ : VState V} (hψ : ‖ψ‖ = 1) :
    0 ≤ T.maxCut fun A => cutEntropy A ψ :=
  (cutEntropy_nonneg _ hψ).trans (T.le_maxCut (fun A => cutEntropy A ψ) (SubcubicTree.mem_cuts.2 (Or.inl rfl)))

lemma entWidth_nonneg {ψ : VState V} (hψ : ‖ψ‖ = 1) : 0 ≤ entWidth ψ :=
  Real.iInf_nonneg fun T => maxCut_entropy_nonneg T hψ

lemma entWidth_le (T : SubcubicTree V) {ψ : VState V} (hψ : ‖ψ‖ = 1) :
    entWidth ψ ≤ T.maxCut fun A => cutEntropy A ψ :=
  ciInf_le ⟨0, by rintro _ ⟨T', rfl⟩; exact maxCut_entropy_nonneg T' hψ⟩ T

lemma le_entWidth [Nonempty (SubcubicTree V)] {ψ : VState V} {c : ℝ}
    (h : ∀ T : SubcubicTree V, c ≤ T.maxCut fun A => cutEntropy A ψ) : c ≤ entWidth ψ :=
  le_ciInf h

lemma entWidth_of_isEmpty [IsEmpty (SubcubicTree V)] (ψ : VState V) : entWidth ψ = 0 :=
  Real.iInf_of_isEmpty _

lemma chiWidth_of_isEmpty [IsEmpty (SubcubicTree V)] (ψ : VState V) : chiWidth ψ = 0 :=
  Real.iInf_of_isEmpty _

/-- A chain `node (leaf a₁) (node (leaf a₂) …)` with the leaves of a nonempty list. -/
def chain {α : Type} : (l : List α) → l ≠ [] → BTree α
  | [a], _ => .leaf a
  | a :: b :: l, _ => .node (.leaf a) (chain (b :: l) (List.cons_ne_nil _ _))

lemma leaves_chain {α : Type} : ∀ (l : List α) (h : l ≠ []), (chain l h).leaves = l
  | [a], _ => rfl
  | a :: b :: l, _ => by simp [chain, BTree.leaves, leaves_chain (b :: l)]

omit [DecidableEq V] in
/-- **There is a subcubic tree on every set of at least two qubits.** -/
lemma nonempty_subcubicTree (h : 2 ≤ Fintype.card V) : Nonempty (SubcubicTree V) := by
  classical
  have hl : (Finset.univ : Finset V).toList.length = Fintype.card V := by simp
  obtain ⟨a, l, hal⟩ : ∃ a l, (Finset.univ : Finset V).toList = a :: l := by
    cases h' : (Finset.univ : Finset V).toList with
    | nil => rw [h'] at hl; simp at hl; omega
    | cons a l => exact ⟨a, l, rfl⟩
  have hl0 : l ≠ [] := by
    rintro rfl
    rw [hal] at hl
    simp at hl
    omega
  refine ⟨⟨.leaf a, chain l hl0, ?_, fun v => ?_⟩⟩
  · rw [leaves_chain, BTree.leaves, List.singleton_append, ← hal]
    exact Finset.nodup_toList _
  · rw [leaves_chain, BTree.leaves, List.singleton_append, ← hal]
    exact Finset.mem_toList.2 (Finset.mem_univ v)

lemma isEmpty_subcubicTree (h : Fintype.card V < 2) : IsEmpty (SubcubicTree V) :=
  ⟨fun T => absurd (two_le_card_of_tree T) (by omega)⟩

end Inf

/-! ## Eqs. (16)–(21): states on the same qubits -/

theorem sameSize : SameSize := by
  intro V _ _ φ φ' hφ hφ' h
  rcases isEmpty_or_nonempty (SubcubicTree V) with hV | hV
  · rw [entWidth_of_isEmpty, entWidth_of_isEmpty]
  · refine le_entWidth fun T => (entWidth_le T hφ').trans (T.maxCut_mono fun A _ => ?_)
    exact step19 V A φ φ' hφ hφ' h

/-! ## Qubits in `|0⟩` -/

/-- **`E_wd(|φ⟩) ≤ E_wd(|φ⟩_A|0⟩_Ā)`** for every placement `e : Fin n ↪ Fin N` of the qubits of `|φ⟩`. -/
theorem ewd_le_pad {n N : ℕ} (e : Fin n ↪ Fin N) {φ : State n} (hφ : ‖φ‖ = 1) :
    ewd n φ ≤ ewd N (UNIVRESOURCE.pad e φ) := by
  have hpad : ‖UNIVRESOURCE.pad e φ‖ = 1 := by rw [norm_pad, hφ]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := isEmpty_subcubicTree (V := Fin n) (by simpa using hn)
    rw [ewd, entWidth_of_isEmpty]
    exact entWidth_nonneg hpad
  · have hN : 2 ≤ N := hn.trans (by simpa using Fintype.card_le_of_embedding e)
    have := nonempty_subcubicTree (V := Fin N) (by simpa using hN)
    refine le_entWidth fun T' => ?_
    obtain ⟨T, hT⟩ := exists_restrict e T' hn
    refine (entWidth_le T hφ).trans (T.maxCut_le _ fun C hC => ?_)
    obtain ⟨X, hX, rfl⟩ := hT C hC
    rw [← cutEntropy_pad]
    exact T'.le_maxCut (fun A => cutEntropy A (UNIVRESOURCE.pad e φ)) hX

/-- **`E_wd(|ψ⟩|0⟩) ≤ E_wd(|ψ⟩)`**, the new qubit last. -/
theorem ewd_pad_le {N : ℕ} {ψ : State N} (hψ : ‖ψ‖ = 1) :
    ewd (N + 1) (UNIVRESOURCE.pad Fin.castSuccEmb ψ) ≤ ewd N ψ := by
  have hpad : ‖UNIVRESOURCE.pad Fin.castSuccEmb ψ‖ = 1 := by rw [norm_pad, hψ]
  have pre : ∀ X : Finset (Fin (N + 1)),
      cutEntropy X (UNIVRESOURCE.pad Fin.castSuccEmb ψ) =
        cutEntropy (X.preimage Fin.castSucc (Fin.castSucc_injective _).injOn) ψ := fun X =>
    cutEntropy_pad X ψ
  rcases Nat.lt_or_ge N 2 with hN | hN
  · -- one qubit (or none): the tree with the single edge `{N + 1} | {1, …, N}`, whose cut entropy is `0`
    have := isEmpty_subcubicTree (V := Fin N) (by simpa using hN)
    rw [ewd, ewd, entWidth_of_isEmpty (V := Fin N) ψ]
    rcases Nat.lt_or_ge N 1 with h0 | h1
    · have := isEmpty_subcubicTree (V := Fin (N + 1)) (by simp; omega)
      rw [entWidth_of_isEmpty (V := Fin (N + 1))]
    · have hN1 : N = 1 := by omega
      subst hN1
      let T : SubcubicTree (Fin 2) := twoLeaves (Fin.last 1) 0 (by decide) (by decide)
      refine (entWidth_le T hpad).trans (T.maxCut_le _ fun C hC => ?_)
      have hC' : C = {Fin.last 1} := by
        simpa [T, twoLeaves, SubcubicTree.cuts, BTree.lower, BTree.leaves] using hC
      subst hC'
      rw [pre]
      have : ({Fin.last 1} : Finset (Fin 2)).preimage Fin.castSucc (Fin.castSucc_injective _).injOn = ∅ := by
        ext x
        simp only [Finset.mem_preimage, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        exact Fin.castSucc_ne_last x
      rw [this, cutEntropy_empty hψ]
  · have := nonempty_subcubicTree (V := Fin N) (by simpa using hN)
    refine le_entWidth fun T => (entWidth_le (grow T) hpad).trans ((grow T).maxCut_le _ fun C hC => ?_)
    rw [pre]
    rcases cuts_grow T C hC with h | h
    · exact T.le_maxCut (fun A => cutEntropy A ψ) h
    · rw [h, cutEntropy_empty hψ]
      exact maxCut_entropy_nonneg T hψ

/-- **VDMB07 pp. 23–24**: `E_wd(|ψ⟩|0⟩) = E_wd(|ψ⟩)`. -/
theorem padZero : PadZero := fun _ _ _ hψ =>
  le_antisymm (ewd_pad_le hψ) (ewd_le_pad Fin.castSuccEmb hψ)

/-! ## Theorem 3 -/

/-- **VDMB07 Theorem 3**, from Eqs. (16)–(21) and the padding: `|ψ⟩ ≥_LOCC |φ⟩` gives
`E_wd(|ψ⟩) ≥ E_wd(|φ⟩_A|0⟩_Ā) ≥ E_wd(|φ⟩)`. -/
theorem theorem3 : Theorem3 := by
  intro N n ψ φ _ hψ hφ ⟨e, h⟩
  have hpad : ‖UNIVRESOURCE.pad e φ‖ = 1 := by rw [norm_pad, hφ]
  exact (ewd_le_pad e hφ).trans (sameSize (Fin N) ψ _ hψ hpad h)

/-! ## Eq. (15) -/

/-- **VDMB07 Eq. (15)**: `χ_wd(|ψ⟩) ≥ E_wd(|ψ⟩)`, from Eq. (14) at each edge. -/
theorem eq15 : Eq15 := by
  intro V _ _ ψ hψ
  rcases isEmpty_or_nonempty (SubcubicTree V) with hV | hV
  · rw [entWidth_of_isEmpty, chiWidth_of_isEmpty]
  · exact le_ciInf fun T => (entWidth_le T hψ).trans
      (T.maxCut_mono fun A _ => cutEntropy_le_logb_cutRank A hψ)

end

end QCertBench.ENTWIDTH
