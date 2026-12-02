import QCertBench.ENTWIDTH.Width
import QCertBench.LOCC.Sanity

/-!
# ENTWIDTH: sanity checks

* **The tree encoding**: VDMB07 Fig. 1(a), a subcubic tree with six leaves, cut at the edge of its last leaf, has the
  nine edge cuts of the figure's nine edges (`fig1`, `card_cuts_fig1`); every set of at least two qubits has a
  subcubic tree (`nonempty_subcubicTree`, in `Width`), and no set of fewer has one (`isEmpty_subcubicTree`).
* **The width is not trivial**: the Bell pair `(|00⟩ + |11⟩)/√2` has `E_{A,B} = 1` across its cut and
  `E_wd = 1` (`ewd_bell`; VDMB07 p. 24: "the entanglement width of the output Bell pairs is equal to one"), while one
  qubit has `E_wd = 0` (the convention of issue MBR-2).
* **The hypotheses of every claim hold together**: unit vectors (`norm_bellV`), a state transformed into itself by the
  empty protocol (`transforms_self`, the hypothesis of `Step19` and `SameSize`), and `|φ⟩_A|0⟩_Ā ≥_LOCC |φ⟩` for every
  placement `A` (`geLOCC_pad`, the hypothesis of (P1) in `Theorem3`, with `N > n`).
-/

namespace QCertBench.ENTWIDTH

open Matrix QCertBench.CIRCUIT QCertBench.VREG Polynomial
open scoped ComplexOrder

noncomputable section

/-! ## The tree of VDMB07 Fig. 1(a) -/

/-- **VDMB07 Fig. 1(a)**: four inner vertices in a path; the two at the ends have two leaves each, the two in the middle
one each; cut at the edge of the top vertex's rightmost leaf (leaf `5`). -/
def fig1 : SubcubicTree (Fin 6) where
  left := .node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)) (.leaf 4)
  right := .leaf 5
  nodup := by decide
  complete := by decide

/-- Fig. 1(a) has nine edges (six leaf edges and three inner edges), and nine edge cuts. -/
theorem card_cuts_fig1 : fig1.cuts.card = 9 := by
  decide

/-! ## The Bell pair -/

/-- The Bell pair `(|00⟩ + |11⟩)/√2` on qubits `0, 1` (item LOCC's `bell`). -/
def bellV : State 2 := WithLp.toLp 2 fun z => LOCC.bell (z 0, z 1)

theorem norm_bellV : ‖bellV‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have h := LOCC.isState_bell
  rw [LOCC.IsState] at h
  rw [← h]
  exact Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 2) _ _ fun _ => rfl

lemma entropy_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    entropy (diagonal fun i => (d i : ℂ)) = -∑ i, d i * Real.logb 2 (d i) := by
  have hH : (diagonal fun i => (d i : ℂ)).IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hroots : (diagonal fun i => (d i : ℂ)).charpoly.roots = Finset.univ.val.map fun i => (d i : ℂ) := by
    rw [charpoly_diagonal, Finset.prod_eq_multiset_prod]
    have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => (d i : ℂ))
    rw [Multiset.map_map] at h
    exact h
  rw [entropy_eq_roots hH, hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  simp

/-- `S(I/2) = 1` on a qubit. -/
lemma entropy_half : entropy ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have h : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = diagonal fun _ => ((1 / 2 : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [one_apply, diagonal, hij]
  rw [h, entropy_diagonal, Fin.sum_univ_two]
  have : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  rw [this]
  norm_num

/-- **`E_{A,B} = 1` for the Bell pair**, for either qubit as `A`. -/
theorem cutEntropy_bell (a : Fin 2) : cutEntropy {a} bellV = 1 := by
  unfold cutEntropy
  rw [cutState_eq]
  have hA : ∀ x : {x // x ∈ ({a} : Finset (Fin 2))}, x = ⟨a, Finset.mem_singleton_self a⟩ :=
    fun x => Subtype.ext (Finset.mem_singleton.1 x.2)
  have key : ∀ y a : Fin 2, y ≠ a → y = 1 - a := by decide
  have key2 : ∀ a : Fin 2, 1 - a ≠ a := by decide
  have hb : (1 - a) ∉ ({a} : Finset (Fin 2)) := fun h => key2 a (Finset.mem_singleton.1 h)
  have hB : ∀ x : {x // x ∉ ({a} : Finset (Fin 2))}, x = ⟨1 - a, hb⟩ := fun x =>
    Subtype.ext (key x.1 a fun h => x.2 (Finset.mem_singleton.2 h))
  let f : Fin 2 → VQubits {x // x ∈ ({a} : Finset (Fin 2))} := fun u _ => u
  let g : Fin 2 → VQubits {x // x ∉ ({a} : Finset (Fin 2))} := fun u _ => u
  have hf : Function.Injective f := fun u v h => congrFun h ⟨a, Finset.mem_singleton_self a⟩
  have hg : Function.Injective g := fun u v h => congrFun h ⟨1 - a, hb⟩
  rw [entropy_reducedA_extend hf hg LOCC.bell _ (fun u v => ?_) (fun k l hkl => ?_), LOCC.reducedA_bell,
    entropy_half]
  · simp only [UNIVRESOURCE.bisplit, bellV, PiLp.toLp_apply, LOCC.bell, f, g]
    have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases h2 a with rfl | rfl <;> simp [eq_comm]
  · exfalso
    rcases hkl with hk | hl
    · exact hk ⟨k ⟨a, Finset.mem_singleton_self a⟩, funext fun x => by rw [hA x]⟩
    · exact hl ⟨l ⟨1 - a, hb⟩, funext fun x => by rw [hB x]⟩

/-- On two qubits, the first tree has one leaf on each side, so its edge cut is `{0}` or `{1}`. -/
lemma left_cut_two (T : SubcubicTree (Fin 2)) :
    T.left.leaves.toFinset = {0} ∨ T.left.leaves.toFinset = {1} := by
  have hne : T.left.leaves.toFinset ≠ ∅ := by
    rw [Ne, List.toFinset_eq_empty_iff]
    exact BTree.leaves_ne_nil _
  obtain ⟨b, hb⟩ : ∃ b, b ∈ T.right.leaves := List.exists_mem_of_ne_nil _ (BTree.leaves_ne_nil _)
  have hnu : T.left.leaves.toFinset ≠ Finset.univ := fun h => by
    have hdisj := (List.nodup_append.1 T.nodup).2.2
    have hbL : b ∈ T.left.leaves := List.mem_toFinset.1 (h ▸ Finset.mem_univ b)
    exact hdisj b hbL b hb rfl
  generalize T.left.leaves.toFinset = S at hne hnu
  revert S
  decide

/-- **`E_wd` of the Bell pair is `1`** (VDMB07 p. 24). -/
theorem ewd_bell : ewd 2 bellV = 1 := by
  have := nonempty_subcubicTree (V := Fin 2) (by simp)
  apply le_antisymm
  · let T : SubcubicTree (Fin 2) := twoLeaves 0 1 (by decide) (by decide)
    refine (entWidth_le T norm_bellV).trans (T.maxCut_le _ fun C hC => ?_)
    have hC' : C = {0} := by
      simpa [T, twoLeaves, SubcubicTree.cuts, BTree.lower, BTree.leaves] using hC
    rw [hC', cutEntropy_bell]
  · refine le_entWidth fun T => ?_
    have hmem : T.left.leaves.toFinset ∈ T.cuts := SubcubicTree.mem_cuts.2 (Or.inl rfl)
    refine le_trans ?_ (T.le_maxCut (fun A => cutEntropy A bellV) hmem)
    rcases left_cut_two T with h | h <;> rw [h, cutEntropy_bell]

/-- **One qubit has `E_wd = 0`** (no subcubic tree; issue MBR-2). -/
theorem ewd_one (ψ : State 1) : ewd 1 ψ = 0 := by
  have := isEmpty_subcubicTree (V := Fin 1) (by simp)
  exact entWidth_of_isEmpty ψ

/-! ## The hypotheses -/

/-- Every vector is transformed into itself by the empty protocol (the hypothesis of `Step19` and `SameSize`). -/
theorem transforms_self {V : Type} [Fintype V] [DecidableEq V] (ψ : VState V) :
    UNIVRESOURCE.LOCCTransforms ψ ψ :=
  ⟨.done, trivial, 1, by simp⟩

/-- **(P1)'s hypothesis with `N > n`**: `|φ⟩_A|0⟩_Ā ≥_LOCC |φ⟩` for every placement `A` of the qubits. -/
theorem geLOCC_pad {n N : ℕ} (e : Fin n ↪ Fin N) (φ : State n) :
    UNIVRESOURCE.GeLOCC (UNIVRESOURCE.pad e φ) φ :=
  ⟨e, transforms_self _⟩

/-- **The hypotheses hold together**: the Bell pair is a state, `|Φ⁺⟩|0⟩ ≥_LOCC |Φ⁺⟩` with a unit vector on three
qubits, and the Bell pair is transformed into itself. -/
theorem hyps :
    ‖bellV‖ = 1 ∧ ‖UNIVRESOURCE.pad Fin.castSuccEmb bellV‖ = 1 ∧
      UNIVRESOURCE.GeLOCC (UNIVRESOURCE.pad Fin.castSuccEmb bellV) bellV ∧
      UNIVRESOURCE.LOCCTransforms (V := Fin 2) bellV bellV :=
  ⟨norm_bellV, by rw [norm_pad, norm_bellV], geLOCC_pad _ _, transforms_self _⟩

end

end QCertBench.ENTWIDTH
