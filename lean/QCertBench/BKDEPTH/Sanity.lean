import QCertBench.BKDEPTH.Statement

/-!
# BKDEPTH: sanity checks

Not part of the proof. They check the definitions on small cases and show that the hypotheses of
each claim can hold together:

* **Preparation depth**: for `E_01 E_12` the middle qubit has degree `2` and a schedule of two
  timesteps exists.
* **The 2D cluster**: the preparation of any set of sites of `ℤ²` (`E_ab` for its lattice pairs)
  entangles neighbouring sites only, each pair once, as `ClusterPrep4` assumes.
* **Theorem 4.1's hypotheses hold**: two `J` gadgets in a row, `X_2^{s_1} M_1^{−β} E_12 X_1^{s_0}
  M_0^{−α} E_01` (printed order), form a valid wild pattern with no preparation command, cut into two
  standard parts; four rewrite steps (EX, free commutation, MX, free commutation) take it to the
  standard pattern `X_2^{s_1} Z_2^{s_0} [M_1^{−β}]^{s_0} M_0^{−α} E_12 E_01`. Every pattern with no
  preparation command can be cut into standard parts (one command each), so `wildDepth` is the least
  element of a nonempty set.
* **The one-gate circuit** of `DepthBoundFalse` translates to item JGADGET's `𝔍(α)` on the qubits
  `0, 1`, a pattern in `EMC` form.
* **Lemma 8.10's hypotheses hold** for every `n`: the cascade of `n − 1` CNOT gates from each wire to
  the last one is a circuit of two-qubit unitary gates whose operator is the parity unitary.
-/

namespace QCertBench.BKDEPTH

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.STANDARD QCertBench.SIGNALSHIFT
  QCertBench.OPENGRAPH QCertBench.JUNIV QCertBench.CIRCTOPATTERN QCertBench.JGADGET

noncomputable section

open Cmd Signal

/-! ## Preparation depth -/

/-- `E_01 E_12` (run order). -/
def twoEnt : List (Cmd ℕ) :=
  [E 0 1 (by decide), E 1 2 (by decide)]

/-- The middle qubit has degree `2`, and the two commands run in two timesteps. -/
theorem twoEnt_prep :
    entDegree twoEnt 1 = 2 ∧ IsPrepSchedule twoEnt [[(0, 1)], [(1, 2)]] := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [twoEnt, entPairs, entOf]
  · simp

/-! ## The 2D cluster: the hypotheses hold -/

/-- The entangling commands of a set `C ⊆ ℤ²` of sites, as a cluster state is prepared (RBB03
Eq. (5), item CLUSTER's `latticePairs`): `E_ab` for each pair `(a, b)` of sites of `C` with
`b − a ∈ γ_2`, in some order. -/
def clusterPrep (C : Finset (CLUSTER.Site 2)) : List (Cmd (CLUSTER.Site 2)) :=
  (CLUSTER.latticePairs C).toList.filterMap fun p =>
    if h : (p.1 : CLUSTER.Site 2) ≠ p.2 then some (E p.1 p.2 h) else none

theorem ne_of_mem_gamma {a b : CLUSTER.Site 2} (h : b - a ∈ CLUSTER.gamma 2) : a ≠ b := by
  rintro rfl
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
  have := congrFun hi i
  simp at this

theorem not_both_mem_gamma {a b : CLUSTER.Site 2} (h : b - a ∈ CLUSTER.gamma 2) :
    a - b ∉ CLUSTER.gamma 2 := by
  intro h'
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h'
  have h1 : a - b = -(b - a) := by abel
  rw [h1, ← hi] at hj
  have := congrFun hj i
  by_cases hij : j = i
  · subst hij
    simp at this
  · simp [Ne.symm hij] at this

theorem entPairs_clusterPrep (C : Finset (CLUSTER.Site 2)) :
    entPairs (clusterPrep C) =
      (CLUSTER.latticePairs C).toList.map fun p => ((p.1 : CLUSTER.Site 2), (p.2 : CLUSTER.Site 2)) := by
  unfold clusterPrep entPairs
  rw [List.filterMap_filterMap, ← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro p hp
  have hp' : (p.2 : CLUSTER.Site 2) - p.1 ∈ CLUSTER.gamma 2 := by
    simpa [CLUSTER.latticePairs] using (Finset.mem_toList.1 hp)
  simp [ne_of_mem_gamma hp', entOf]

/-- **The hypotheses of `ClusterPrep4` hold** for the preparation of every set of sites of `ℤ²`: its
entangling commands join neighbouring sites, each pair once. -/
theorem clusterPrep_hypotheses (C : Finset (CLUSTER.Site 2)) :
    (∀ p ∈ entPairs (clusterPrep C), (CLUSTER.lattice 2).Adj p.1 p.2) ∧
      ((entPairs (clusterPrep C)).map fun p => s(p.1, p.2)).Nodup := by
  rw [entPairs_clusterPrep]
  have hmem : ∀ p ∈ (CLUSTER.latticePairs C).toList,
      (p.2 : CLUSTER.Site 2) - p.1 ∈ CLUSTER.gamma 2 := fun p hp => by
    simpa [CLUSTER.latticePairs] using (Finset.mem_toList.1 hp)
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    have h := hmem p hp
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨ne_of_mem_gamma h, Or.inl h⟩
  · rw [List.map_map]
    refine (Finset.nodup_toList _).map_on ?_
    intro p hp q hq hpq
    have h1 := hmem p hp
    have h2 := hmem q hq
    simp only [Function.comp_apply, Sym2.eq_iff] at hpq
    rcases hpq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · exfalso
      apply not_both_mem_gamma h1
      rw [ha, hb]
      exact h2

/-! ## Theorem 4.1: the hypotheses hold -/

/-- Two `J` gadgets in a row, `J(β) J(α)` on one wire (BK09 Eq. (13) twice), in run order:
`E_01, M_0^{−α}, X_1^{s_0}, E_12, M_1^{−β}, X_2^{s_1}`. -/
def twoJ (α β : ℝ) : Pattern ℕ :=
  ⟨{0, 1, 2}, {0}, {2},
    [E 0 1 (by decide), M 0 .XY (-α) zero zero, X 1 (out 0),
      E 1 2 (by decide), M 1 .XY (-β) zero zero, X 2 (out 1)]⟩

/-- Its standard form: `E_01, E_12, M_0^{−α}, [M_1^{−β}]^{s_0}, Z_2^{s_0}, X_2^{s_1}`. -/
def twoJStd (α β : ℝ) : Pattern ℕ :=
  ⟨{0, 1, 2}, {0}, {2},
    [E 0 1 (by decide), E 1 2 (by decide), M 0 .XY (-α) zero zero,
      M 1 .XY (-β) (zero + out 0) zero, Z 2 (out 0), X 2 (out 1)]⟩

/-- The two gadgets form a valid pattern with no preparation command. -/
theorem twoJ_valid (α β : ℝ) : (twoJ α β).Valid ∧ NoPrep (twoJ α β) := by
  refine ⟨of_decide_eq_true (by rfl), ?_⟩
  intro c hc
  simp only [twoJ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsPrep]

/-- The cut of the two gadgets into two parts in standard form. -/
theorem twoJ_cut (α β : ℝ) :
    [[E 0 1 (by decide), M 0 .XY (-α) zero zero, X 1 (out 0)],
        [E 1 2 (by decide), M 1 .XY (-β) zero zero, X 2 (out 1)]].flatten = (twoJ α β).cmds ∧
      ∀ s ∈ [[E 0 1 (by decide), M 0 .XY (-α) zero zero, X 1 (out 0)],
        [E 1 2 (by decide), M 1 .XY (-β) zero zero, X 2 (out 1)]], EMC s := by
  refine ⟨rfl, ?_⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨[E 0 1 (by decide)], [M 0 .XY (-α) zero zero], [X 1 (out 0)], rfl,
      by simp [IsEnt], by simp [IsMeas], by simp [IsCorr]⟩
  · exact ⟨[E 1 2 (by decide)], [M 1 .XY (-β) zero zero], [X 2 (out 1)], rfl,
      by simp [IsEnt], by simp [IsMeas], by simp [IsCorr]⟩

/-- One rewrite step from a rule applied inside a command list. -/
theorem rewrites_of_rule {V I O : Finset ℕ} {l l' pre lhs rhs post : List (Cmd ℕ)}
    (hr : Rule lhs rhs) (hl : l = pre ++ lhs ++ post) (hl' : l' = pre ++ rhs ++ post) :
    Rewrites ⟨V, I, O, l⟩ ⟨V, I, O, l'⟩ :=
  ⟨rfl, rfl, rfl, pre, lhs, rhs, post, hr, hl, hl'⟩

/-- **The rewriting**: EX moves `E_12` before `X_1^{s_0}` and adds `Z_2^{s_0}`; `E_12` commutes
with `M_0^{−α}`; MX absorbs `X_1^{s_0}` into `M_1^{−β}`; `Z_2^{s_0}` commutes with the
measurement. -/
theorem twoJ_rewrites (α β : ℝ) : RewritesStar (twoJ α β) (twoJStd α β) := by
  have s1 := rewrites_of_rule (V := {0, 1, 2}) (I := {0}) (O := {2})
    (l := (twoJ α β).cmds)
    (l' := [E 0 1 (by decide), M 0 .XY (-α) zero zero, E 1 2 (by decide), Z 2 (out 0),
      X 1 (out 0), M 1 .XY (-β) zero zero, X 2 (out 1)])
    (pre := [E 0 1 (by decide), M 0 .XY (-α) zero zero])
    (post := [M 1 .XY (-β) zero zero, X 2 (out 1)])
    (Rule.ex₁ 1 2 (by decide) (out 0)) rfl rfl
  have s2 := rewrites_of_rule (V := {0, 1, 2}) (I := {0}) (O := {2})
    (l' := [E 0 1 (by decide), E 1 2 (by decide), M 0 .XY (-α) zero zero, Z 2 (out 0),
      X 1 (out 0), M 1 .XY (-β) zero zero, X 2 (out 1)])
    (pre := [E 0 1 (by decide)])
    (post := [Z 2 (out 0), X 1 (out 0), M 1 .XY (-β) zero zero, X 2 (out 1)])
    (Rule.commE (M 0 .XY (-α) zero zero) 1 2 (by decide) (by simp [IsEnt])
      (by simp [Cmd.qubits])) rfl rfl
  have s3 := rewrites_of_rule (V := {0, 1, 2}) (I := {0}) (O := {2})
    (l' := [E 0 1 (by decide), E 1 2 (by decide), M 0 .XY (-α) zero zero, Z 2 (out 0),
      M 1 .XY (-β) (zero + out 0) zero, X 2 (out 1)])
    (pre := [E 0 1 (by decide), E 1 2 (by decide), M 0 .XY (-α) zero zero, Z 2 (out 0)])
    (post := [X 2 (out 1)])
    (Rule.mx 1 (-β) zero zero (out 0)) rfl rfl
  have s4 := rewrites_of_rule (V := {0, 1, 2}) (I := {0}) (O := {2})
    (l' := (twoJStd α β).cmds)
    (pre := [E 0 1 (by decide), E 1 2 (by decide), M 0 .XY (-α) zero zero])
    (post := [X 2 (out 1)])
    (Rule.commC (Z 2 (out 0)) (M 1 .XY (-β) (zero + out 0) zero) (by simp [IsCorr])
      (by simp [IsCorr]) (by simp [Cmd.qubits])) rfl rfl
  exact .tail (.tail (.tail (.tail .refl s1) s2) s3) s4

/-- The standard form is in `EMC` form. -/
theorem twoJStd_emc (α β : ℝ) : EMC (twoJStd α β).cmds :=
  ⟨[E 0 1 (by decide), E 1 2 (by decide)],
    [M 0 .XY (-α) zero zero, M 1 .XY (-β) (zero + out 0) zero], [Z 2 (out 0), X 2 (out 1)], rfl,
    by simp [IsEnt], by simp [IsMeas], by simp [IsCorr]⟩

/-- Cutting a list into one-element parts and joining them gives the list back. -/
theorem flatten_map_singleton {α : Type*} (l : List α) : (l.map fun c => [c]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **Every pattern with no preparation command can be cut into standard parts**: one command per
part (a single `E`, `M`, `X` or `Z` command is in `EMC` form), so the set whose least element is
`wildDepth` is not empty. -/
theorem wildDepth_set_nonempty {Q : Type*} [DecidableEq Q] (P : Pattern Q) (hP : NoPrep P) :
    {d | ∃ parts : List (List (Cmd Q)), parts ≠ [] ∧ parts.flatten = P.cmds ∧
      (∀ s ∈ parts, EMC s) ∧ d = (parts.map (partDepth P.V)).sum}.Nonempty := by
  by_cases h : P.cmds = []
  · refine ⟨_, [[]], by simp, by simp [h], ?_, rfl⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨[], [], [], rfl, by simp, by simp, by simp⟩
  · refine ⟨_, P.cmds.map (fun c => [c]), by simpa using h, flatten_map_singleton _, ?_, rfl⟩
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
    have hN := hP c hc
    cases c with
    | N i => exact absurd trivial hN
    | E i j h => exact ⟨[E i j h], [], [], rfl, by simp [IsEnt], by simp, by simp⟩
    | M i p α s t => exact ⟨[], [M i p α s t], [], rfl, by simp, by simp [IsMeas], by simp⟩
    | X i s => exact ⟨[], [], [X i s], rfl, by simp, by simp, by simp [IsCorr]⟩
    | Z i s => exact ⟨[], [], [Z i s], rfl, by simp, by simp, by simp [IsCorr]⟩

/-! ## The one-gate circuit -/

/-- **One `J` gate**: the translation is item JGADGET's `𝔍(α)` on the qubits `0, 1`
(`E_01, M_0^{−α}, X_1^{s_0}`), in `EMC` form. -/
theorem translate_singleJ (α : ℝ) :
    translate (singleJ α) = jPattern 0 1 (by decide) α ∧
      EMC (translate (singleJ α)).cmds := by
  have h : translate (singleJ α) = jPattern 0 1 (by decide) α := by
    simp [CIRCTOPATTERN.translate, CIRCTOPATTERN.run, singleJ, CIRCTOPATTERN.TState.step,
      CIRCTOPATTERN.TState.init, jPattern]
    decide
  refine ⟨h, ?_⟩
  rw [h]
  exact ⟨[E 0 1 (by decide)], [M 0 .XY (-α) zero zero], [X 1 (out 0)], rfl,
    by simp [IsEnt], by simp [IsMeas], by simp [IsCorr]⟩

/-! ## Lemma 8.10: the hypotheses hold -/

/-- The operator of a map on basis labels, `|y⟩ ↦ |f y⟩`. -/
def permOp {k : ℕ} (f : Qubits k → Qubits k) : Op k :=
  Matrix.of fun x y => if x = f y then 1 else 0

theorem permOp_mul {k : ℕ} (f g : Qubits k → Qubits k) :
    permOp f * permOp g = permOp (f ∘ g) := by
  ext x y
  simp only [permOp, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g y)]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

theorem permOp_id {k : ℕ} : permOp (id : Qubits k → Qubits k) = 1 := by
  ext x y
  simp [permOp, Matrix.one_apply]

theorem permOp_conjTranspose {k : ℕ} {f : Qubits k → Qubits k} (hf : Function.Involutive f) :
    (permOp f).conjTranspose = permOp f := by
  ext x y
  simp only [permOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : y = f x
  · have h' : x = f y := by rw [h, hf]
    simp only [eq_true h, eq_true h', ↓reduceIte, star_one]
  · have h' : x ≠ f y := fun h' => h (by rw [h', hf])
    simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]

theorem permOp_mem_unitaryGroup {k : ℕ} {f : Qubits k → Qubits k} (hf : Function.Involutive f) :
    permOp f ∈ Matrix.unitaryGroup (Qubits k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permOp_conjTranspose hf,
    permOp_mul]
  have : f ∘ f = id := funext hf
  rw [this, permOp_id]

theorem embed_permOp {k n : ℕ} (w : Fin k ↪ Fin n) (f : Qubits k → Qubits k) :
    embed w (permOp f) = permOp (fun y => fill w (f (y ∘ w)) y) := by
  ext x y
  rw [embed_apply]
  simp only [permOp, Matrix.of_apply]
  by_cases hxy : x = fill w (f (y ∘ w)) y
  · subst hxy
    simp [(agree_fill w _ y).symm, fill_comp]
  · simp only [hxy, ↓reduceIte]
    by_cases ha : Agree w x y
    · have hne : x ∘ w ≠ f (y ∘ w) := by
        intro h
        apply hxy
        rw [← h]
        exact (fill_of_agree ha.symm).symm
      simp [ha, hne]
    · simp [ha]

/-- The CNOT gate on basis labels: `(a, b) ↦ (a, b + a)`. -/
def cnotMap (y : Qubits 2) : Qubits 2 :=
  ![y 0, y 1 + y 0]

theorem cnotMap_involutive : Function.Involutive cnotMap := by
  intro y
  funext i
  fin_cases i
  · rfl
  · simp only [cnotMap, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    generalize y 0 = a
    generalize y 1 = b
    revert a b
    decide

/-- The CNOT gate as a two-qubit unitary. -/
def cnotGate : UGate 2 :=
  ⟨permOp cnotMap, permOp_mem_unitaryGroup cnotMap_involutive⟩

/-- The wires of the CNOT from wire `i` to the last wire `m` of `m + 1` wires. -/
def toLast {m : ℕ} (i : Fin m) : Fin 2 ↪ Fin (m + 1) :=
  ⟨![i.castSucc, Fin.last m], by
    intro p q h
    fin_cases p <;> fin_cases q <;>
      simp_all [Fin.castSucc_ne_last, (Fin.castSucc_ne_last i).symm]⟩

/-- **The CNOT cascade**: CNOTs from the wires `0, …, m − 1` to the last wire `m`, in this order. -/
def cascade (m : ℕ) : Circuit UGate (m + 1) :=
  (List.finRange m).map fun i => ⟨cnotGate, toLast i⟩

/-- Adding the values of the wires `L` to the last wire. -/
def addLast {m : ℕ} (L : List (Fin m)) (y : Qubits (m + 1)) : Qubits (m + 1) :=
  Function.update y (Fin.last m) (y (Fin.last m) + (L.map fun i => y i.castSucc).sum)

theorem fill_toLast {m : ℕ} (i : Fin m) (y : Qubits (m + 1)) :
    fill (toLast i) (cnotMap (y ∘ toLast i)) y = addLast [i] y := by
  funext j
  have h0 : toLast i 0 = i.castSucc := rfl
  have h1 : toLast i 1 = Fin.last m := rfl
  by_cases hj : j = Fin.last m
  · subst hj
    have h := congrFun (fill_comp (toLast i) (cnotMap (y ∘ toLast i)) y) 1
    simp only [Function.comp_apply] at h
    rw [h1] at h
    rw [h]
    simp only [cnotMap, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h0, h1]
    simp [addLast]
  · by_cases hi : j = i.castSucc
    · subst hi
      have h := congrFun (fill_comp (toLast i) (cnotMap (y ∘ toLast i)) y) 0
      simp only [Function.comp_apply] at h
      rw [h0] at h
      rw [h]
      simp only [cnotMap, Function.comp_apply, Matrix.cons_val_zero]
      rw [h0]
      simp [addLast, Fin.castSucc_ne_last]
    · have hoff : ∀ a, toLast i a ≠ j := by
        intro a ha
        fin_cases a
        · exact hi ha.symm
        · exact hj ha.symm
      rw [← agree_fill (toLast i) (cnotMap (y ∘ toLast i)) y j hoff]
      simp [addLast, hj]

theorem addLast_cons {m : ℕ} (i : Fin m) (L : List (Fin m)) :
    addLast L ∘ addLast [i] = addLast (i :: L) := by
  funext y
  simp only [Function.comp_apply, addLast, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, add_zero]
  have hc : ∀ j : Fin m, Function.update y (Fin.last m) (y (Fin.last m) + y i.castSucc)
      j.castSucc = y j.castSucc := fun j =>
    Function.update_of_ne (Fin.castSucc_ne_last j) _ _
  simp only [hc, Function.update_self, Function.update_idem, add_assoc]

theorem eval_cascade_aux {m : ℕ} (L : List (Fin m)) :
    Circuit.eval uGateOp (L.map fun i => (⟨cnotGate, toLast i⟩ : Instr UGate (m + 1))) =
      permOp (addLast L) := by
  induction L with
  | nil =>
    have : addLast ([] : List (Fin m)) = id := by
      funext y
      simp [addLast]
    rw [this, permOp_id]
    rfl
  | cons i L ih =>
    rw [List.map_cons, Circuit.eval, ih]
    change permOp (addLast L) * embed (toLast i) (permOp cnotMap) = _
    rw [embed_permOp]
    have : (fun y => fill (toLast i) (cnotMap (y ∘ toLast i)) y) = addLast [i] :=
      funext (fill_toLast i)
    rw [this, permOp_mul, addLast_cons]

/-- **The hypotheses of `ParityLower` hold for every `n`**: the CNOT cascade is a circuit of
two-qubit unitaries whose operator is the parity unitary (global phase `1`). -/
theorem parity_hypotheses (n : ℕ) :
    ∃ C : Circuit UGate n, (∀ g ∈ C, g.arity ≤ 2) ∧
      C.eval uGateOp = Complex.exp ((0 : ℝ) * Complex.I) • parityOp n := by
  cases n with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    ext x y
    have h1 : x = y := Subsingleton.elim _ _
    have h2 : parityMap 0 y = y := Subsingleton.elim _ _
    subst h1
    simp [Circuit.eval, parityOp, h2]
  | succ m =>
    refine ⟨cascade m, ?_, ?_⟩
    · intro g hg
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
      exact le_rfl
    · rw [cascade, eval_cascade_aux]
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
      have : addLast (List.finRange m) = parityMap (m + 1) := by
        funext y j
        by_cases hj : j = Fin.last m
        · subst hj
          simp [addLast, parityMap, Fin.sum_univ_castSucc, ← Fin.sum_univ_def, add_comm]
        · have hj' : ¬ (j.val = m) := by
            intro h
            exact hj (Fin.ext (by simpa using h))
          simp [addLast, parityMap, hj, hj']
      rw [this]
      rfl


end

end QCertBench.BKDEPTH
