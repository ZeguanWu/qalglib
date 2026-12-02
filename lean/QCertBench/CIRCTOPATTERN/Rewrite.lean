import QCertBench.CIRCTOPATTERN.Invariant
import QCertBench.SIGNALSHIFT.Basic

/-!
# CIRCTOPATTERN: standardization and signal shifting keep the graph and the measurements

BK09's proof of Proposition 7.3: "Standardization does not change the underlying entanglement graph".
Every rewrite rule of item STANDARD (DKP07 §5.2) keeps, in order, the list of the edges of its `E`
commands and the list of its measurements (qubit, plane, angle):

* `EX`, `EZ` move a correction past `E_ij` (and add a `Z`); `MX`, `MZ` fold a correction into a
  measurement's signals;
* the free commutations swap two commands one of which has no edge (resp. is no measurement).

Item SIGNALSHIFT's signal shifting changes only signals (`filterMap_skel`). So every pattern the
translation rewrites to, and its signal-shifted form, has the qubits, the `E` edges and the
measurements of the translation (`Translation`).
-/

namespace QCertBench.CIRCTOPATTERN

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.JUNIV
  QCertBench.STANDARD QCertBench.SIGNALSHIFT

/-- The data of a measurement command: its qubit, plane and angle (signals forgotten). -/
def measData : Cmd ℕ → Option (ℕ × Plane × ℝ)
  | .M i p a _ _ => some (i, p, a)
  | _ => none

/-- Two adjacent commands, one of which `g` forgets, can be swapped under `filterMap g`. -/
theorem filterMap_swap {β : Type} (g : Cmd ℕ → Option β) (x y : Cmd ℕ)
    (h : g x = none ∨ g y = none) : [x, y].filterMap g = [y, x].filterMap g := by
  rcases h with h | h
  · rw [List.filterMap_cons_none h]
    change _ = List.filterMap g ([y] ++ [x])
    rw [List.filterMap_append, List.filterMap_cons_none h, List.filterMap_nil, List.append_nil]
  · rw [List.filterMap_cons_none h]
    change List.filterMap g ([x] ++ [y]) = _
    rw [List.filterMap_append, List.filterMap_cons_none h, List.filterMap_nil, List.append_nil]

section Generic

variable {β : Type} (g : Cmd ℕ → Option β) (hX : ∀ i s, g (.X i s) = none)
  (hZ : ∀ i s, g (.Z i s) = none) (hsig : ∀ c, g (skel c) = g c)
  (hE : ∀ (a : Cmd ℕ) (i j : ℕ) (h : i ≠ j), ¬ IsEnt a → g a = none ∨ g (.E i j h) = none)
include hX hZ hsig hE

omit hsig hE in
theorem g_corr {c : Cmd ℕ} (hc : IsCorr c) : g c = none := by
  cases c <;> simp_all [IsCorr]

/-- **Every rewrite rule keeps `filterMap g`.** -/
theorem rule_filterMap {l r : List (Cmd ℕ)} (h : Rule l r) : l.filterMap g = r.filterMap g := by
  cases h with
  | ex₁ i j h s => simp [List.filterMap_cons, hX, hZ]
  | ex₂ i j h s => simp [List.filterMap_cons, hX, hZ]
  | ez₁ i j h s => simp [List.filterMap_cons, hZ]
  | ez₂ i j h s => simp [List.filterMap_cons, hZ]
  | mx i α s t r =>
    have key : g (.M i .XY α s t) = g (.M i .XY α (s + r) t) := by
      rw [← hsig (.M i .XY α s t), ← hsig (.M i .XY α (s + r) t)]
      rfl
    rw [List.filterMap_cons_none (hX i r)]
    simp only [List.filterMap_cons, List.filterMap_nil, key]
  | mz i α s t r =>
    have key : g (.M i .XY α s t) = g (.M i .XY α s (r + t)) := by
      rw [← hsig (.M i .XY α s t), ← hsig (.M i .XY α s (r + t))]
      rfl
    rw [List.filterMap_cons_none (hZ i r)]
    simp only [List.filterMap_cons, List.filterMap_nil, key]
  | commE a i j h ha hd => exact filterMap_swap g _ _ (hE a i j h ha)
  | commC c a hc ha hd => exact filterMap_swap g _ _ (Or.inl (g_corr g hX hZ hc))

theorem listStep_filterMap {l l' : List (Cmd ℕ)} (h : ListStep l l') :
    l.filterMap g = l'.filterMap g := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  simp only [List.filterMap_append, rule_filterMap g hX hZ hsig hE hr]

/-- **`⇒⋆` keeps the type of the pattern and `filterMap g` of its commands.** -/
theorem rewritesStar_filterMap {P P' : Pattern ℕ} (h : RewritesStar P P') :
    P'.V = P.V ∧ P'.I = P.I ∧ P'.O = P.O ∧ P'.cmds.filterMap g = P.cmds.filterMap g := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hV, hI, hO, hl⟩ := hstep
    obtain ⟨hV', hI', hO', hl'⟩ := ih
    exact ⟨hV.trans hV', hI.trans hI', hO.trans hO',
      (listStep_filterMap g hX hZ hsig hE hl).symm.trans hl'⟩

end Generic

theorem edgeOf_skel (c : Cmd ℕ) : edgeOf (skel c) = edgeOf c := by
  cases c <;> rfl

theorem measData_skel (c : Cmd ℕ) : measData (skel c) = measData c := by
  cases c <;> rfl

theorem edgeOf_hE (a : Cmd ℕ) (i j : ℕ) (h : i ≠ j) (ha : ¬ IsEnt a) :
    edgeOf a = none ∨ edgeOf (.E i j h) = none := by
  left
  cases a <;> simp_all [IsEnt, edgeOf]

theorem measData_hE (a : Cmd ℕ) (i j : ℕ) (h : i ≠ j) (_ : ¬ IsEnt a) :
    measData a = none ∨ measData (.E i j h) = none :=
  Or.inr rfl

/-- The measured qubits are the first components of the measurement data. -/
theorem filterMap_measOf (l : List (Cmd ℕ)) :
    l.filterMap Cmd.measOf = (l.filterMap measData).map Prod.fst := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp [List.filterMap_cons, Cmd.measOf, measData, ih]

/-- **What rewriting and signal shifting keep**: for `R` a pattern the translation rewrites to, or its
signal-shifted form, the type, the `E` edges and the measurement data are the translation's. -/
theorem keeps {n : ℕ} (C : Circuit JGate n) (P : Pattern ℕ)
    (hP : RewritesStar (translate C) P) (R : Pattern ℕ) (hR : R ∈ [P, signalShift P]) :
    R.V = (translate C).V ∧ R.I = (translate C).I ∧ R.O = (translate C).O ∧
      R.cmds.filterMap edgeOf = (run C).cmds.filterMap edgeOf ∧
      R.cmds.filterMap measData = (run C).cmds.filterMap measData := by
  obtain ⟨hV, hI, hO, he⟩ := rewritesStar_filterMap edgeOf (fun _ _ => rfl) (fun _ _ => rfl)
    edgeOf_skel edgeOf_hE hP
  obtain ⟨-, -, -, hm⟩ := rewritesStar_filterMap measData (fun _ _ => rfl) (fun _ _ => rfl)
    measData_skel measData_hE hP
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hR
  rcases hR with rfl | rfl
  · exact ⟨hV, hI, hO, he, hm⟩
  · exact ⟨hV, hI, hO, (filterMap_skel edgeOf edgeOf_skel P.cmds).trans he,
      (filterMap_skel measData measData_skel P.cmds).trans hm⟩

/-- **BK09 Definition 7.1, Proposition 7.3 (first part) and Proposition 7.4 (qubits and
measurements).** -/
theorem translation : Translation := by
  intro n C P hP R hR
  have hs := inv_run C
  obtain ⟨hV, hI, hO, he, hm⟩ := keeps C P hP R hR
  refine ⟨hV, hI, hO, ?_, ?_, ?_⟩
  · rw [edgesIn, he, gcEdges, ← hs.edges_eq]
    rfl
  · rw [filterMap_measOf, List.length_map, hm, ← List.length_map (f := Prod.fst),
      ← filterMap_measOf]
    have h1 := hs.meas_count
    have h2 := next_run C
    omega
  · intro i p a s t hi
    have hmem : (i, p, a) ∈ R.cmds.filterMap measData :=
      List.mem_filterMap.2 ⟨_, hi, rfl⟩
    rw [hm] at hmem
    obtain ⟨c, hc, hcd⟩ := List.mem_filterMap.1 hmem
    cases c with
    | M i' p' a' s' t' =>
      simp only [measData, Option.some.injEq, Prod.mk.injEq] at hcd
      obtain ⟨rfl, rfl, rfl⟩ := hcd
      obtain ⟨h1, h2, h3⟩ := hs.meas_spec _ _ _ s' t' hc
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [hV]
        exact Finset.mem_range.2 h3.1
      · rw [hO]
        simp only [translate, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact h3.2
    | N _ => simp [measData] at hcd
    | E _ _ _ => simp [measData] at hcd
    | X _ _ => simp [measData] at hcd
    | Z _ _ => simp [measData] at hcd

end QCertBench.CIRCTOPATTERN
