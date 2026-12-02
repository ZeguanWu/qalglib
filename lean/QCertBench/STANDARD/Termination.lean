import QCertBench.STANDARD.Basic

/-!
# STANDARD: Theorem 2 (termination)

DKP07's proof of Theorem 2 (pp. 16–17) orders the `E` commands by rank, gives each its depth (its
position, counted in run order), gives each correction the depth `n − i`, and shows that the measure
`(d_E, d_C)` decreases lexicographically under every rule. Here the `E` depths are combined into one
number, `wE = Σ_E pos(E) · 2^{#E after it}` (`wE`, by the recursion `wE (c :: l) = wE l + 2^{#E in l} − 1`),
and the corrections give `dC = Σ_C #(commands from C to the end)` (`dC`). The cases are DKP07's:

* `EX` lowers `wE` by exactly `1` (the `E` moves one place forward and the `k` later `E`s one place
  back: `−2^k + (2^k − 1)`), `EZ` and the free commutation of an `E` lower it by `2^k`;
* `MX`, `MZ` remove a correction: `wE` does not grow and `dC` falls;
* the free commutation of a correction past a non-`E` keeps `wE` and lowers `dC`.

A prefix and a suffix keep these comparisons (`wE_append_*`, `dC_append_lt`), so every step lowers
`(wE, dC)` in `ℕ ×ₗ ℕ` (`listStep_lex`). Each list has finitely many one-step successors
(`finite_listStep`: a rule's right side is one of a few candidates, `cands`), so the reachable set
is finite by well-founded induction, as in DKP07's last paragraph ("finitely branching").
-/

namespace QCertBench.STANDARD

open QCertBench.PATTERN Relation

variable {Q : Type*} [DecidableEq Q]

/-! ## The measure -/

/-- `true` on the `E` commands. -/
def isEntB : Cmd Q → Bool
  | .E _ _ _ => true
  | _ => false

/-- `true` on the corrections. -/
def isCorrB : Cmd Q → Bool
  | .X _ _ => true
  | .Z _ _ => true
  | _ => false

/-- The number of `E` commands. -/
def numE (l : List (Cmd Q)) : ℕ :=
  l.countP isEntB

/-- `Σ_E pos(E) · 2^{#E after it}`, positions from `0`. -/
def wE : List (Cmd Q) → ℕ
  | [] => 0
  | _ :: l => wE l + (2 ^ numE l - 1)

/-- `Σ_C #(commands from C to the end)`. -/
def dC : List (Cmd Q) → ℕ
  | [] => 0
  | c :: l => dC l + (if isCorrB c then l.length + 1 else 0)

omit [DecidableEq Q] in
@[simp] lemma isEntB_N (i : Q) : isEntB (Cmd.N i) = false := rfl
omit [DecidableEq Q] in
@[simp] lemma isEntB_E (i j : Q) (h : i ≠ j) : isEntB (Cmd.E i j h) = true := rfl
omit [DecidableEq Q] in
@[simp] lemma isEntB_M (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q) :
    isEntB (Cmd.M i p α s t) = false := rfl
omit [DecidableEq Q] in
@[simp] lemma isEntB_X (i : Q) (s : Signal Q) : isEntB (Cmd.X i s) = false := rfl
omit [DecidableEq Q] in
@[simp] lemma isEntB_Z (i : Q) (s : Signal Q) : isEntB (Cmd.Z i s) = false := rfl
omit [DecidableEq Q] in
@[simp] lemma isCorrB_N (i : Q) : isCorrB (Cmd.N i) = false := rfl
omit [DecidableEq Q] in
@[simp] lemma isCorrB_E (i j : Q) (h : i ≠ j) : isCorrB (Cmd.E i j h) = false := rfl
omit [DecidableEq Q] in
@[simp] lemma isCorrB_M (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q) :
    isCorrB (Cmd.M i p α s t) = false := rfl
omit [DecidableEq Q] in
@[simp] lemma isCorrB_X (i : Q) (s : Signal Q) : isCorrB (Cmd.X i s) = true := rfl
omit [DecidableEq Q] in
@[simp] lemma isCorrB_Z (i : Q) (s : Signal Q) : isCorrB (Cmd.Z i s) = true := rfl

omit [DecidableEq Q] in
lemma isEntB_eq_false {a : Cmd Q} (h : ¬ IsEnt a) : isEntB a = false := by
  cases a <;> simp_all [IsEnt, isEntB]

omit [DecidableEq Q] in
lemma isCorrB_eq_false {a : Cmd Q} (h : ¬ IsCorr a) : isCorrB a = false := by
  cases a <;> simp_all [IsCorr, isCorrB]

omit [DecidableEq Q] in
lemma isEntB_of_isCorr {a : Cmd Q} (h : IsCorr a) : isEntB a = false := by
  cases a <;> simp_all [IsCorr, isEntB]

omit [DecidableEq Q] in
lemma numE_cons (c : Cmd Q) (l : List (Cmd Q)) :
    numE (c :: l) = numE l + (if isEntB c then 1 else 0) := by
  simp [numE, List.countP_cons]

omit [DecidableEq Q] in
lemma numE_append (l m : List (Cmd Q)) : numE (l ++ m) = numE l + numE m := by
  simp [numE, List.countP_append]

omit [DecidableEq Q] in
lemma wE_cons (c : Cmd Q) (l : List (Cmd Q)) : wE (c :: l) = wE l + (2 ^ numE l - 1) := rfl

omit [DecidableEq Q] in
lemma dC_cons (c : Cmd Q) (l : List (Cmd Q)) :
    dC (c :: l) = dC l + (if isCorrB c then l.length + 1 else 0) := rfl

/-! ## Prefixes keep the comparisons -/

omit [DecidableEq Q] in
lemma wE_append_lt : ∀ (pre : List (Cmd Q)) {m m' : List (Cmd Q)}, numE m' = numE m →
    wE m' < wE m → wE (pre ++ m') < wE (pre ++ m)
  | [], _, _, _, h => h
  | c :: pre, m, m', he, h => by
    simp only [List.cons_append, wE_cons, numE_append, he]
    have := wE_append_lt pre he h
    omega

omit [DecidableEq Q] in
lemma wE_append_eq : ∀ (pre : List (Cmd Q)) {m m' : List (Cmd Q)}, numE m' = numE m →
    wE m' = wE m → wE (pre ++ m') = wE (pre ++ m)
  | [], _, _, _, h => h
  | c :: pre, m, m', he, h => by
    simp only [List.cons_append, wE_cons, numE_append, he]
    rw [wE_append_eq pre he h]

omit [DecidableEq Q] in
lemma dC_append_lt : ∀ (pre : List (Cmd Q)) {m m' : List (Cmd Q)}, m'.length ≤ m.length →
    dC m' < dC m → dC (pre ++ m') < dC (pre ++ m)
  | [], _, _, _, h => h
  | c :: pre, m, m', hl, h => by
    simp only [List.cons_append, dC_cons, List.length_append]
    have := dC_append_lt pre hl h
    split_ifs <;> omega

/-! ## Each rule lowers the measure -/

/-- The comparison of the measures of `rhs ++ post` and `lhs ++ post` for a rule. -/
def Lower (m m' : List (Cmd Q)) : Prop :=
  numE m' = numE m ∧
    (wE m' < wE m ∨ (wE m' = wE m ∧ dC m' < dC m ∧ m'.length ≤ m.length))

lemma two_pow_pos' (k : ℕ) : 1 ≤ 2 ^ k := Nat.one_le_two_pow

lemma rule_lower {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) (post : List (Cmd Q)) :
    Lower (lhs ++ post) (rhs ++ post) := by
  have hk := two_pow_pos' (numE post)
  have hk2 : 2 ^ (numE post + 1) = 2 * 2 ^ numE post := by rw [pow_succ]; ring
  have hk3 : 2 ^ (numE post + 1) = 2 ^ numE post * 2 := pow_succ 2 (numE post)
  cases h with
  | ex₁ i j h s =>
    refine ⟨by simp [numE_cons], Or.inl ?_⟩
    simp [wE_cons, numE_cons]
    omega
  | ex₂ i j h s =>
    refine ⟨by simp [numE_cons], Or.inl ?_⟩
    simp [wE_cons, numE_cons]
    omega
  | ez₁ i j h s =>
    refine ⟨by simp [numE_cons], Or.inl ?_⟩
    simp [wE_cons, numE_cons]
    omega
  | ez₂ i j h s =>
    refine ⟨by simp [numE_cons], Or.inl ?_⟩
    simp [wE_cons, numE_cons]
    omega
  | mx i α s t r =>
    refine ⟨by simp [numE_cons], ?_⟩
    rcases Nat.eq_zero_or_pos (2 ^ numE post - 1) with h0 | h0
    · exact Or.inr ⟨by simp [wE_cons, numE_cons, h0], by simp [dC_cons], by simp⟩
    · exact Or.inl (by simp [wE_cons, numE_cons, h0])
  | mz i α s t r =>
    refine ⟨by simp [numE_cons], ?_⟩
    rcases Nat.eq_zero_or_pos (2 ^ numE post - 1) with h0 | h0
    · exact Or.inr ⟨by simp [wE_cons, numE_cons, h0], by simp [dC_cons], by simp⟩
    · exact Or.inl (by simp [wE_cons, numE_cons, h0])
  | commE a i j h ha hd =>
    have hae := isEntB_eq_false ha
    refine ⟨by simp [numE_cons, hae], Or.inl ?_⟩
    simp [wE_cons, numE_cons, hae]
    omega
  | commC c a hc ha hd =>
    have hce := isEntB_of_isCorr hc
    have hcc : isCorrB c = true := by cases c <;> simp_all [IsCorr]
    have hac := isCorrB_eq_false ha
    cases hae : isEntB a
    · refine ⟨by simp [numE_cons, hce, hae], Or.inr ⟨by simp [wE_cons, numE_cons, hce, hae], ?_, by simp⟩⟩
      simp [dC_cons, hcc, hac]
    · refine ⟨by simp [numE_cons, hce, hae], Or.inl ?_⟩
      simp [wE_cons, numE_cons, hce, hae]
      omega

/-- **Every rewrite step lowers `(wE, dC)` lexicographically.** -/
lemma listStep_lex {l l' : List (Cmd Q)} (h : ListStep l l') :
    Prod.Lex (· < ·) (· < ·) (wE l', dC l') (wE l, dC l) := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  obtain ⟨he, hw | ⟨hw, hd, hl⟩⟩ := rule_lower hr post
  · apply Prod.Lex.left
    simpa only [List.append_assoc] using wE_append_lt pre he hw
  · have h1 : wE (pre ++ rhs ++ post) = wE (pre ++ lhs ++ post) := by
      simpa only [List.append_assoc] using wE_append_eq pre he hw
    rw [h1]
    apply Prod.Lex.right
    simpa only [List.append_assoc] using dC_append_lt pre hl hd

/-- **Termination** (the first sentence of Theorem 2): no infinite sequence of rewrites. -/
theorem wellFounded_rewrites :
    WellFounded (fun P' P : Pattern Q => Rewrites P P') :=
  Subrelation.wf (fun {_ _} h => listStep_lex h.2.2.2)
    (InvImage.wf (fun P : Pattern Q => (wE P.cmds, dC P.cmds))
      (WellFounded.prod_lex wellFounded_lt wellFounded_lt))

/-! ## Finitely many successors -/

/-- The candidates for the right side of a rule with left side `[a, b]`. -/
def cands : Cmd Q → Cmd Q → List (List (Cmd Q))
  | .X i s, .E i' j h =>
      [[.E i' j h, .Z j s, .X i s], [.E i' j h, .Z i' s, .X i s], [.E i' j h, .X i s]]
  | .X i r, .M i' p α s t => [[.M i' p α (s + r) t], [.M i' p α s t, .X i r]]
  | .Z i r, .M i' p α s t => [[.M i' p α s (r + t)], [.M i' p α s t, .Z i r]]
  | a, b => [[b, a]]

lemma mem_cands {a b : Cmd Q} {rhs : List (Cmd Q)} (h : Rule [a, b] rhs) : rhs ∈ cands a b := by
  cases h with
  | ex₁ => simp [cands]
  | ex₂ => simp [cands]
  | ez₁ => simp [cands]
  | ez₂ => simp [cands]
  | mx => simp [cands]
  | mz => simp [cands]
  | commE a i j h ha hd => cases a <;> simp_all [cands, IsEnt]
  | commC c a hc ha hd =>
    cases a <;> cases b <;> simp_all [cands, IsCorr]

/-- The candidates at the head of a list. -/
def headCands : List (Cmd Q) → List (List (Cmd Q))
  | a :: b :: _ => cands a b
  | _ => []

lemma finite_listStep (l : List (Cmd Q)) : {l' | ListStep l l'}.Finite := by
  have hfin : (⋃ k ∈ Finset.range (l.length + 1),
      (fun r => l.take k ++ r ++ (l.drop k).drop 2) '' {r | r ∈ headCands (l.drop k)}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ =>
      Set.Finite.image _ (List.finite_toSet (headCands (l.drop k)))
  refine hfin.subset ?_
  rintro l' ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩
  obtain ⟨a, b, rfl⟩ := hr.lhs_eq
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_range]
  refine ⟨pre.length, by simp, rhs, ?_, ?_⟩
  · simpa [headCands, List.drop_append_of_le_length] using mem_cands hr
  · simp

/-- **Finitely many standard forms** (the second sentence of Theorem 2): from each pattern only
finitely many patterns are reachable. -/
theorem finite_rewritesStar (P : Pattern Q) : {P' | RewritesStar P P'}.Finite := by
  refine WellFounded.induction (C := fun P => ({P' | RewritesStar P P'} : Set (Pattern Q)).Finite)
    wellFounded_rewrites P ?_
  intro P ih
  have hsucc : {P₁ | Rewrites P P₁}.Finite :=
    ((finite_listStep P.cmds).image (withCmds P)).subset fun P₁ h =>
      ⟨P₁.cmds, (h : Rewrites P P₁).2.2.2, (h : Rewrites P P₁).eq_withCmds.symm⟩
  refine ((hsucc.biUnion fun P₁ h => ih P₁ h).insert P).subset ?_
  intro P' h
  rcases ReflTransGen.cases_head (show ReflTransGen Rewrites P P' from h) with rfl | ⟨P₁, h1, h2⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_biUnion h1 h2)

end QCertBench.STANDARD
