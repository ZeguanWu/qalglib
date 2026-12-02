import QCertBench.CLIFFORDROUND.Statement
import QCertBench.SIGNALSHIFT.Main

/-!
# CLIFFORDROUND: DKP07 Lemma 14 for standard patterns

DKP07's proof (p. 25): "By equations (15) and (16), the X-actions can be eliminated from `𝒫`, and
then Z-actions can be eliminated by using the extended calculus. The final pattern still implements
`T`, has no longer any dependent measurements, and has therefore computational depth complexity at
most 2."

* **Eqs. (15)–(16)** (`dropX`): `ᵗ[M_i^x]ˢ = ᵗ[M_i^x]` and `ᵗ[M_i^y]ˢ = ˢ⁺ᵗ[M_i^y]`. In item
  PATTERNSEM's semantics both sides have the same step for every outcome map: `-0 = 0`, and the
  angle `-π/2` gives the basis of `π/2` with the outcomes swapped, which is the extra Z-signal `s`
  (`ketPlane_drop`, from item SIGNALSHIFT's `ketPlane_XY_add_pi`). So the branch maps are equal
  (`branchMap_dropX`), and validity and standard form pass because the skeleton is kept and the
  domains only shrink.
* **The extended calculus** is item SIGNALSHIFT's signal shifting (`signalShift_sound`): it keeps the
  branch maps up to a bijection of the outcome strings and leaves no Z-signal; zero X-signals stay
  zero (`xsig_shiftList`).
* **Depth at most 2** (`qdepth_le_two`): with independent measurements every arc of the execution
  digraph comes from a correction, so it goes from a measured qubit to a qubit that a correction of
  the standard form acts on, which is never measured; a path has at most two vertices.
-/

namespace QCertBench.CLIFFORDROUND

open QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.STANDARD QCertBench.SIGNALSHIFT
  QCertBench.OPENGRAPH QCertBench.CPTP

noncomputable section

variable {Q : Type*} [DecidableEq Q]

/-! ## Eqs. (15)–(16) -/

/-- The Z-signal that replaces the X-signal: `t` for `M^x` (Eq. (15)), `s + t` for `M^y`
(Eq. (16)). -/
def ySig (α : ℝ) (s t : Signal Q) : Signal Q :=
  if α = 0 then t else s + t

/-- **Eqs. (15)–(16)** on one command: a measurement loses its X-signal, which is added to its
Z-signal unless the angle is `0`; the other commands are kept. -/
def dropX : Cmd Q → Cmd Q
  | .N i => .N i
  | .E i j h => .E i j h
  | .M i p α s t => .M i p α Signal.zero (ySig α s t)
  | .X i s => .X i s
  | .Z i s => .Z i s

/-- Only `M^x` and `M^y` measurements, for a command list. -/
def MxMyL (l : List (Cmd Q)) : Prop :=
  ∀ c ∈ l, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q),
    c = .M i p α s t → p = .XY ∧ (α = 0 ∨ α = Real.pi / 2)

lemma skel_dropX (c : Cmd Q) : skel (dropX c) = skel c := by
  cases c <;> rfl

lemma measOf_dropX (c : Cmd Q) : (dropX c).measOf = c.measOf := by
  cases c <;> rfl

lemma prepOf_dropX (c : Cmd Q) : (dropX c).prepOf = c.prepOf := by
  cases c <;> rfl

lemma qubits_dropX (c : Cmd Q) : (dropX c).qubits = c.qubits := by
  cases c <;> rfl

lemma dom_ySig_subset (α : ℝ) (s t : Signal Q) : (ySig α s t).dom ⊆ s.dom ∪ t.dom := by
  unfold ySig
  split_ifs
  · exact Finset.subset_union_right
  · exact symmDiff_le_sup (a := s.dom) (b := t.dom)

lemma dom_dropX_subset (c : Cmd Q) : (dropX c).dom ⊆ c.dom := by
  cases c with
  | M i p α s t =>
    simp only [dropX, Cmd.dom, Signal.zero, Finset.empty_union]
    exact dom_ySig_subset α s t
  | _ => exact le_rfl

lemma eval_ySig (α : ℝ) (s t : Signal Q) (σ : Q → Fin 2) :
    (ySig α s t).eval σ = if α = 0 then t.eval σ else s.eval σ + t.eval σ := by
  unfold ySig
  split_ifs
  · rfl
  · exact Signal.eval_add s t σ

lemma map_skel_map_dropX (l : List (Cmd Q)) : (l.map dropX).map skel = l.map skel := by
  rw [List.map_map]
  exact List.map_congr_left fun c _ => skel_dropX c

lemma measuredIn_map_dropX (l : List (Cmd Q)) : measuredIn (l.map dropX) = measuredIn l := by
  have h : (Cmd.measOf ∘ dropX : Cmd Q → Option Q) = Cmd.measOf := funext measOf_dropX
  rw [measuredIn, measuredIn, List.filterMap_map, h]

lemma preparedIn_map_dropX (l : List (Cmd Q)) : preparedIn (l.map dropX) = preparedIn l := by
  have h : (Cmd.prepOf ∘ dropX : Cmd Q → Option Q) = Cmd.prepOf := funext prepOf_dropX
  rw [preparedIn, preparedIn, List.filterMap_map, h]

/-- **The basis of an `M^x` or `M^y` measurement with its X-signal moved** (Eqs. (15)–(16)): at
`α = 0` the X-action does nothing (`-0 = 0`); at `α = π/2` it gives `-π/2`, whose basis is that of
`π/2` with the outcomes swapped. -/
lemma ketPlane_drop {α : ℝ} (hα : α = 0 ∨ α = Real.pi / 2) (a c b : Fin 2) :
    ketPlane .XY (planeAngle .XY α 0 (if α = 0 then c else a + c)) b =
      ketPlane .XY (planeAngle .XY α a c) b := by
  rw [ketPlane_planeAngle_XY α 0, ketPlane_planeAngle_XY α a]
  rcases hα with rfl | rfl
  · rw [ite_eq_left rfl]
    fin_cases a <;> simp [planeAngle, actX]
  · rw [ite_eq_right Real.pi_div_two_pos.ne']
    fin_cases a
    · simp [planeAngle]
    · have h := ketPlane_XY_add_pi (-(Real.pi / 2)) (b + c + 1)
      have h1 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
      have h2 : b + c + 1 + 1 = b + c := by
        rw [add_assoc, show (1 : Fin 2) + 1 = 0 from rfl, add_zero]
      rw [h1, h2] at h
      have h3 : b + (1 + c) = b + c + 1 := by abel
      simpa [planeAngle, actX, h3] using h

/-- **Eqs. (15)–(16) on a branch**: the dropped measurement has the same step for every outcome
map. -/
lemma step_dropX (σ : Q → Fin 2) {i : Q} {α : ℝ} (s t : Signal Q) (S : Finset Q)
    (hα : α = 0 ∨ α = Real.pi / 2) :
    step σ (dropX (.M i .XY α s t)) S = step σ (.M i .XY α s t) S := by
  have hk : ketPlane .XY (planeAngle .XY α ((Signal.zero : Signal Q).eval σ)
      ((ySig α s t).eval σ)) (σ i) = ketPlane .XY (planeAngle .XY α (s.eval σ) (t.eval σ)) (σ i) := by
    rw [Signal.eval_zero, eval_ySig]
    exact ketPlane_drop hα _ _ _
  simp only [dropX, step, hk]
  rfl

/-- The runs of the dropped list are those of the list. -/
theorem runTo_map_dropX (σ : Q → Fin 2) :
    ∀ (l : List (Cmd Q)) (S T : Finset Q), MxMyL l → runTo σ (l.map dropX) S T = runTo σ l S T
  | [], _, _, _ => rfl
  | c :: l, S, T, h => by
    have ih := fun S' => runTo_map_dropX σ l S' T (fun d hd => h d (List.mem_cons_of_mem _ hd))
    cases c with
    | N j =>
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      rfl
    | E j k hjk =>
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      rfl
    | M j p α s t =>
      obtain ⟨rfl, hα⟩ := h _ List.mem_cons_self j p α s t rfl
      rw [List.map_cons, runTo_cons, runTo_cons, ih, step_dropX σ s t S hα]
      rfl
    | X j s =>
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      rfl
    | Z j s =>
      rw [List.map_cons, runTo_cons, runTo_cons, ih]
      rfl

/-! ## The dropped pattern -/

/-- The dropped pattern is valid: the skeleton is kept and the domains only shrink. -/
lemma valid_map_dropX (P : Pattern Q) (hP : P.Valid) : (withCmds P (P.cmds.map dropX)).Valid := by
  obtain ⟨hOn, ⟨h0, h1, h2, h3⟩, hF⟩ := hP
  have hmt : ∀ k, measuredIn ((P.cmds.map dropX).take k) = measuredIn (P.cmds.take k) := fun k => by
    rw [← List.map_take, measuredIn_map_dropX]
  have hpt : ∀ k, preparedIn ((P.cmds.map dropX).take k) = preparedIn (P.cmds.take k) := fun k => by
    rw [← List.map_take, preparedIn_map_dropX]
  have hip : (withCmds P (P.cmds.map dropX)).implicitPrep = P.implicitPrep := by
    simp only [Pattern.implicitPrep, withCmds, preparedIn_map_dropX]
  have hlen : ∀ k, k < (P.cmds.map dropX).length → k < P.cmds.length := fun k hk => by
    simpa using hk
  refine ⟨⟨hOn.1, hOn.2.1, fun c hc => ?_⟩, ⟨fun k hk => ?_, fun k hk i hi => ?_,
    fun k hk hp i hi => ?_, fun i hi => ?_⟩, fun k hk i hi => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    rw [qubits_dropX]
    exact hOn.2.2 d hd
  · have hk' : k < (P.cmds.map dropX).length := hk
    change ((P.cmds.map dropX)[k]'hk').dom ⊆ measuredIn ((P.cmds.map dropX).take k)
    rw [List.getElem_map, hmt]
    exact (dom_dropX_subset _).trans (h0 k (hlen k hk))
  · have hk' : k < (P.cmds.map dropX).length := hk
    change i ∈ ((P.cmds.map dropX)[k]'hk').qubits at hi
    change i ∉ measuredIn ((P.cmds.map dropX).take k)
    rw [List.getElem_map, qubits_dropX] at hi
    rw [hmt]
    exact h1 k (hlen k hk) i hi
  · have hk' : k < (P.cmds.map dropX).length := hk
    change ((P.cmds.map dropX)[k]'hk').prepOf = none at hp
    change i ∈ ((P.cmds.map dropX)[k]'hk').qubits at hi
    change i ∈ P.I ∨ i ∈ (withCmds P (P.cmds.map dropX)).implicitPrep ∪
      preparedIn ((P.cmds.map dropX).take k)
    rw [List.getElem_map, prepOf_dropX] at hp
    rw [List.getElem_map, qubits_dropX] at hi
    rw [hip, hpt]
    exact h2 k (hlen k hk) hp i hi
  · change i ∈ measuredIn (P.cmds.map dropX) ↔ i ∉ P.O
    rw [measuredIn_map_dropX]
    exact h3 i hi
  · have hk' : k < (P.cmds.map dropX).length := hk
    change i ∈ ((P.cmds.map dropX)[k]'hk').prepOf at hi
    change i ∉ P.I ∧ i ∉ preparedIn ((P.cmds.map dropX).take k)
    rw [List.getElem_map, prepOf_dropX] at hi
    rw [hpt]
    exact hF k (hlen k hk) i hi

lemma startCmds_dropX (P : Pattern Q) : startCmds (withCmds P (P.cmds.map dropX)) = startCmds P := by
  simp only [startCmds, Pattern.implicitPrep, withCmds, preparedIn_map_dropX]

lemma runCmds_dropX (P : Pattern Q) :
    runCmds (withCmds P (P.cmds.map dropX)) = (runCmds P).map dropX := by
  rw [runCmds, runCmds, startCmds_dropX, List.map_append]
  congr 1
  simp only [startCmds, List.map_map]
  rfl

omit [DecidableEq Q] in
lemma mxmyL_runCmds [DecidableEq Q] (P : Pattern Q) (hX : OnlyMxMy P) : MxMyL (runCmds P) := by
  intro c hc i p α s t he
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
    cases he
  · exact hX c h i p α s t he

/-- **The branch maps of the dropped pattern** are those of the pattern. -/
theorem branchMap_dropX (P : Pattern Q) (hX : OnlyMxMy P) (s : Outcomes P) :
    branchMap (withCmds P (P.cmds.map dropX)) s = branchMap P s := by
  show runTo (outcomeMap P s) (runCmds (withCmds P (P.cmds.map dropX))) P.I P.O =
    runTo (outcomeMap P s) (runCmds P) P.I P.O
  rw [runCmds_dropX]
  exact runTo_map_dropX _ _ _ _ (mxmyL_runCmds P hX)

theorem realize_dropX (P : Pattern Q) (hX : OnlyMxMy P) :
    realize (withCmds P (P.cmds.map dropX)) = realize P := by
  have h : branchMat (withCmds P (P.cmds.map dropX)) = branchMat P :=
    funext fun s => congrArg linMat (branchMap_dropX P hX s)
  show krausMap (branchMat (withCmds P (P.cmds.map dropX)))
      (branchMat (withCmds P (P.cmds.map dropX))) = krausMap (branchMat P) (branchMat P)
  rw [h]
  rfl

omit [DecidableEq Q] in
lemma mxmyL_of_map_skel [DecidableEq Q] {l l' : List (Cmd Q)} (h : l'.map skel = l.map skel)
    (hl : MxMyL l) : MxMyL l' := by
  rintro c hc i p α s t rfl
  have : skel (.M i p α s t) ∈ l.map skel := h ▸ List.mem_map_of_mem hc
  obtain ⟨d, hd, hdc⟩ := List.mem_map.1 this
  cases d with
  | M j q β u v =>
    simp only [skel, Cmd.M.injEq] at hdc
    obtain ⟨-, rfl, rfl, -, -⟩ := hdc
    exact hl _ hd j q β u v rfl
  | N _ => cases hdc
  | E _ _ _ => cases hdc
  | X _ _ => cases hdc
  | Z _ _ => cases hdc

/-! ## Signal shifting keeps zero X-signals -/

lemma shiftSig_zero_left (i : Q) (t : Signal Q) : shiftSig i t Signal.zero = Signal.zero := by
  unfold shiftSig
  rw [ite_eq_right (by simp [Signal.zero])]

/-- In the signal-shifted list of a list whose measurements have no X-signal, no measurement has
an X-signal. -/
theorem xsig_shiftList : ∀ l : List (Cmd Q),
    (∀ c ∈ l, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q), c = .M i p α s t → s = Signal.zero) →
    ∀ c ∈ shiftList l, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q),
      c = .M i p α s t → s = Signal.zero
  | [], _ => by simp [shiftList_nil]
  | c :: l, hl => by
    have htail : ∀ c ∈ l, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q),
        c = .M i p α s t → s = Signal.zero := fun d hd => hl d (List.mem_cons_of_mem _ hd)
    by_cases hc : IsXYMeas c
    · obtain ⟨i, α, s, t, rfl⟩ := hc
      rw [shiftList_cons_M]
      rintro d hd j p β u v rfl
      rcases List.mem_cons.1 hd with h | h
      · cases h
        exact hl _ List.mem_cons_self _ _ _ _ _ rfl
      · refine xsig_shiftList (l.map (shiftCmd i t)) ?_ _ h j p β u v rfl
        intro d' hd' j' p' β' u' v' he
        obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd'
        cases d0 with
        | M j0 p0 β0 u0 v0 =>
          simp only [shiftCmd, Cmd.M.injEq] at he
          obtain ⟨-, -, -, rfl, -⟩ := he
          rw [htail _ hd0 j0 p0 β0 u0 v0 rfl]
          exact shiftSig_zero_left i t
        | N _ => cases he
        | E _ _ _ => cases he
        | X _ _ => cases he
        | Z _ _ => cases he
    · rw [shiftList_cons_of_not c l hc]
      rintro d hd j p β u v rfl
      rcases List.mem_cons.1 hd with h | h
      · exact hl c List.mem_cons_self j p β u v h.symm
      · exact xsig_shiftList l htail _ h j p β u v rfl
  termination_by l => l.length
  decreasing_by all_goals simp

/-! ## Depth at most `2` -/

omit [DecidableEq Q] in
lemma not_isCorr_of_mem {ns es ms : List (Cmd Q)} {c : Cmd Q} (hn : ∀ c ∈ ns, IsPrep c)
    (he : ∀ c ∈ es, IsEnt c) (hm : ∀ c ∈ ms, IsMeas c) (hc : c ∈ ns ++ es ++ ms) (hcor : IsCorr c) :
    False := by
  rcases List.mem_append.1 hc with h | h
  · rcases List.mem_append.1 h with h | h
    · have := hn c h
      cases c <;> simp_all [IsPrep, IsCorr]
    · have := he c h
      cases c <;> simp_all [IsEnt, IsCorr]
  · have := hm c h
    cases c <;> simp_all [IsMeas, IsCorr]

lemma measuredIn_corrs {cs : List (Cmd Q)} (hc : ∀ c ∈ cs, IsCorr c) : measuredIn cs = ∅ := by
  rw [measuredIn, List.toFinset_eq_empty_iff, List.filterMap_eq_nil_iff]
  intro c h
  have := hc c h
  cases c <;> simp_all [IsCorr, Cmd.measOf]

/-- **In standard form a corrected qubit is never measured**: all measurements come before the
corrections, and (D1) forbids measuring a qubit before a command on it. -/
lemma corr_unmeasured (l : List (Cmd Q)) (hN : NEMC l)
    (hD1 : ∀ k (hk : k < l.length), ∀ i ∈ l[k].qubits, i ∉ measuredIn (l.take k)) {c : Cmd Q}
    (hc : c ∈ l) (hcor : IsCorr c) {j : Q} (hj : j ∈ c.qubits) : j ∉ measuredIn l := by
  obtain ⟨ns, es, ms, cs, rfl, hn, he, hm, hcs⟩ := hN
  set pre := ns ++ es ++ ms with hpre
  have hl : ns ++ es ++ ms ++ cs = pre ++ cs := rfl
  rw [hl] at hD1 hc ⊢
  rcases List.mem_append.1 hc with h | h
  · exact (not_isCorr_of_mem hn he hm h hcor).elim
  · obtain ⟨m, hmlt, rfl⟩ := List.getElem_of_mem h
    have hk : pre.length + m < (pre ++ cs).length := by simp [hmlt]
    have hget : (pre ++ cs)[pre.length + m] = cs[m] := by
      rw [List.getElem_append_right (by omega)]
      simp
    have h1 := hD1 _ hk j (by rw [hget]; exact hj)
    rw [List.take_length_add_append] at h1
    intro hmem
    apply h1
    rw [measuredIn, List.filterMap_append, List.toFinset_append, Finset.mem_union] at hmem ⊢
    rcases hmem with hmem | hmem
    · exact Or.inl hmem
    · rw [← measuredIn, measuredIn_corrs hcs] at hmem
      exact absurd hmem (Finset.notMem_empty j)

/-- **The quantum depth of a valid standard pattern with independent measurements is at most `2`.** -/
theorem qdepth_le_two (P : Pattern Q) (hP : P.Valid) (hN : NEMC P.cmds) (hI : IndependentMeas P) :
    qdepth P ≤ 2 := by
  have hsrc : ∀ a j, ExecArc P a j → a ∈ measuredIn P.cmds := by
    rintro a j ⟨c, hc, -, ha⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact P.measuredIn_take_subset k (hP.2.1.1 k hk ha)
  have htgt : ∀ a j, ExecArc P a j → j ∉ measuredIn P.cmds := by
    rintro a j ⟨c, hc, ht, ha⟩
    refine corr_unmeasured P.cmds hN (fun k hk i hi => hP.2.1.2.1 k hk i hi) hc ?_
      (mem_qubits_of_target ht)
    cases c with
    | N _ => cases ht
    | E _ _ _ => cases ht
    | M i p α s t =>
      obtain ⟨rfl, rfl⟩ := hI _ hc i p α s t rfl
      simp [Cmd.dom, Signal.zero] at ha
    | X _ _ => trivial
    | Z _ _ => trivial
  apply csSup_le'
  rintro n ⟨π, ⟨-, -, -, hch⟩, rfl⟩
  match π, hch with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp
  | a :: b :: c :: rest, hch =>
    have h1 := List.isChain_cons_cons.1 hch
    have h2 := List.isChain_cons_cons.1 h1.2
    exact absurd (hsrc b c h2.1) (htgt a b h1.1)

/-! ## Lemma 14 -/

/-- **DKP07 Lemma 14 for standard patterns.** -/
theorem lemma14Standard : Lemma14Standard.{u} := by
  intro Q _ P hP hN hX
  have hV1 : (withCmds P (P.cmds.map dropX)).Valid := valid_map_dropX P hP
  have hN1 : NEMC (withCmds P (P.cmds.map dropX)).cmds :=
    nemc_of_map_skel (map_skel_map_dropX P.cmds) hN
  have hXY : OnlyXYL P.cmds := fun c hc i p α s t he => (hX c hc i p α s t he).1
  have hX1 : OnlyXY (withCmds P (P.cmds.map dropX)) :=
    onlyXYL_of_map_skel (map_skel_map_dropX P.cmds) hXY
  obtain ⟨hV2, hN2, hX2, ⟨τ, hτ⟩, hR⟩ := signalShift_sound _ hV1 hN1 hX1
  have hsk : (shiftList (P.cmds.map dropX)).map skel = P.cmds.map skel := by
    rw [map_skel_shiftList, map_skel_map_dropX]
  have hzero : ∀ c ∈ P.cmds.map dropX, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q),
      c = .M i p α s t → s = Signal.zero := by
    intro c hc i p α s t he
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    cases d with
    | M j q β u v =>
      simp only [dropX, Cmd.M.injEq] at he
      exact he.2.2.2.1.symm
    | N _ => cases he
    | E _ _ _ => cases he
    | X _ _ => cases he
    | Z _ _ => cases he
  have hind : IndependentMeas (withCmds P (shiftList (P.cmds.map dropX))) :=
    fun c hc i p α s t he =>
      ⟨xsig_shiftList _ hzero c hc i p α s t he, zsig_shiftList _ hX1 c hc i p α s t he⟩
  refine ⟨shiftList (P.cmds.map dropX), hV2, hN2, mxmyL_of_map_skel hsk hX, hind,
    ⟨τ, fun s => (hτ s).trans (branchMap_dropX P hX s)⟩, hR.trans (realize_dropX P hX),
    qdepth_le_two _ hV2 hN2 hind⟩

end

end QCertBench.CLIFFORDROUND
