import QCertBench.STANDARD.Termination
import QCertBench.STANDARD.Newman

/-!
# STANDARD: Theorem 3, the unique standard pattern

DKP07's proof (p. 17): termination (Theorem 2) and local confluence give confluence by Newman's
lemma, and the standard form is then unique. Local confluence is checked on all ways two rewrite
steps of one list can meet (`localConf`, by induction on the list):

* both at the same position: the rules are deterministic (`rule_det`);
* at overlapping positions (a critical pair, `crit`): with the rules in run order the only overlaps
  are `[C, M, E]` and `[C, N, E]` (issue STANDARD-1), joined here;
* at disjoint positions: each step applies after the other.
-/

namespace QCertBench.STANDARD

open QCertBench.PATTERN Relation

variable {Q : Type*} [DecidableEq Q]

/-- A rule applied at a stated position. -/
lemma Rule.step_at {lhs rhs l l' : List (Cmd Q)} (h : Rule lhs rhs) (pre post : List (Cmd Q))
    (hl : l = pre ++ lhs ++ post) (hl' : l' = pre ++ rhs ++ post) : ListStep l l' :=
  ⟨pre, lhs, rhs, post, h, hl, hl'⟩

/-- **The rules are deterministic**: a left side has one right side. -/
lemma rule_det {l r₁ r₂ : List (Cmd Q)} (h₁ : Rule l r₁) (h₂ : Rule l r₂) : r₁ = r₂ := by
  cases h₁ <;> cases h₂ <;> simp_all [IsEnt, IsCorr, Cmd.qubits]

/-- A correction followed by `E_ij` is always the left side of a rule (`EX`, `EZ` or the free
commutation), whose right side is `E_ij` followed by corrections on the qubits involved. -/
lemma corr_E_step {c : Cmd Q} (hc : IsCorr c) (i j : Q) (h : i ≠ j) :
    ∃ τ, Rule [c, .E i j h] (.E i j h :: τ) ∧
      ∀ x ∈ τ, IsCorr x ∧ x.qubits ⊆ c.qubits ∪ {i, j} := by
  cases c with
  | X k s =>
    by_cases hki : k = i
    · subst hki
      refine ⟨[.Z j s, .X k s], Rule.ex₁ k j h s, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [IsCorr, Cmd.qubits, Finset.subset_iff]
    · by_cases hkj : k = j
      · subst hkj
        refine ⟨[.Z i s, .X k s], Rule.ex₂ i k h s, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [IsCorr, Cmd.qubits, Finset.subset_iff]
      · refine ⟨[.X k s], Rule.commE (.X k s) i j h (by simp [IsEnt])
          (by simp [Cmd.qubits, hki, hkj]), ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp [IsCorr, Cmd.qubits]
  | Z k s =>
    by_cases hki : k = i
    · subst hki
      refine ⟨[.Z k s], Rule.ez₁ k j h s, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp [IsCorr, Cmd.qubits]
    · by_cases hkj : k = j
      · subst hkj
        refine ⟨[.Z k s], Rule.ez₂ i k h s, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp [IsCorr, Cmd.qubits]
      · refine ⟨[.Z k s], Rule.commE (.Z k s) i j h (by simp [IsEnt])
          (by simp [Cmd.qubits, hki, hkj]), ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp [IsCorr, Cmd.qubits]
  | N _ => simp [IsCorr] at hc
  | E _ _ _ => simp [IsCorr] at hc
  | M _ _ _ _ _ => simp [IsCorr] at hc

/-- A non-correction moves in front of a block of corrections on other qubits. -/
lemma pass_corrs {b : Cmd Q} (hb : ¬ IsCorr b) : ∀ τ : List (Cmd Q),
    (∀ x ∈ τ, IsCorr x ∧ Disjoint x.qubits b.qubits) →
      ReflTransGen ListStep (τ ++ [b]) (b :: τ)
  | [], _ => .refl
  | x :: τ, h => by
    have hx := h x (by simp)
    have ih := pass_corrs hb τ fun y hy => h y (by simp [hy])
    refine (RewStar.cons x ih).tail ?_
    exact (Rule.commC x b hx.1 hb hx.2).step_at [] τ (by simp) (by simp)

/-- **The critical pairs** (issue STANDARD-1): two rules whose left sides overlap in one command
lead to a common list. -/
lemma crit {a b c : Cmd Q} {r₁ r₂ : List (Cmd Q)} (h₁ : Rule [a, b] r₁) (h₂ : Rule [b, c] r₂) :
    ∃ d, ReflTransGen ListStep (r₁ ++ [c]) d ∧ ReflTransGen ListStep (a :: r₂) d := by
  cases h₂ with
  | commE _ i j h hb hd =>
    cases h₁ with
    | mx k α s t r =>
      have hdM : Disjoint (Cmd.M k .XY α (s + r) t : Cmd Q).qubits {i, j} := by
        simpa [Cmd.qubits] using hd
      have hdX : Disjoint (Cmd.X k r : Cmd Q).qubits {i, j} := by simpa [Cmd.qubits] using hd
      refine ⟨[.E i j h, .M k .XY α (s + r) t], .single ?_,
        .tail (ReflTransGen.single (b := [.E i j h, .X k r, .M k .XY α s t]) ?_) ?_⟩
      · exact (Rule.commE _ i j h (by simp [IsEnt]) hdM).step_at [] [] (by simp) (by simp)
      · exact (Rule.commE _ i j h (by simp [IsEnt]) hdX).step_at [] [.M k .XY α s t]
          (by simp) (by simp)
      · exact (Rule.mx k α s t r).step_at [.E i j h] [] (by simp) (by simp)
    | mz k α s t r =>
      have hdM : Disjoint (Cmd.M k .XY α s (r + t) : Cmd Q).qubits {i, j} := by
        simpa [Cmd.qubits] using hd
      have hdZ : Disjoint (Cmd.Z k r : Cmd Q).qubits {i, j} := by simpa [Cmd.qubits] using hd
      refine ⟨[.E i j h, .M k .XY α s (r + t)], .single ?_,
        .tail (ReflTransGen.single (b := [.E i j h, .Z k r, .M k .XY α s t]) ?_) ?_⟩
      · exact (Rule.commE _ i j h (by simp [IsEnt]) hdM).step_at [] [] (by simp) (by simp)
      · exact (Rule.commE _ i j h (by simp [IsEnt]) hdZ).step_at [] [.M k .XY α s t]
          (by simp) (by simp)
      · exact (Rule.mz k α s t r).step_at [.E i j h] [] (by simp) (by simp)
    | commC _ _ hc hb' hd' =>
      obtain ⟨τ, hτ, hτc⟩ := corr_E_step hc i j h
      refine ⟨.E i j h :: b :: τ, .tail (ReflTransGen.single (b := b :: .E i j h :: τ) ?_) ?_,
        .head ?_ (RewStar.cons _ (pass_corrs hb' τ ?_))⟩
      · exact hτ.step_at [b] [] (by simp) (by simp)
      · exact (Rule.commE b i j h hb hd).step_at [] τ (by simp) (by simp)
      · exact hτ.step_at [] [b] (by simp) (by simp)
      · intro x hx
        obtain ⟨hxc, hxq⟩ := hτc x hx
        exact ⟨hxc, Disjoint.mono_left hxq (Finset.disjoint_union_left.2 ⟨hd', hd.symm⟩)⟩
    | ex₁ => exact (hb trivial).elim
    | ex₂ => exact (hb trivial).elim
    | ez₁ => exact (hb trivial).elim
    | ez₂ => exact (hb trivial).elim
    | commE => exact (hb trivial).elim
  | ex₁ => (cases h₁; simp_all [IsCorr])
  | ex₂ => (cases h₁; simp_all [IsCorr])
  | ez₁ => (cases h₁; simp_all [IsCorr])
  | ez₂ => (cases h₁; simp_all [IsCorr])
  | mx => (cases h₁; simp_all [IsCorr])
  | mz => (cases h₁; simp_all [IsCorr])
  | commC => cases h₁ <;> simp_all [IsCorr]

/-- A step at the head and a step further on meet again. -/
lemma head_inner {c b : Cmd Q} {post l₂ r₁ : List (Cmd Q)} (hr₁ : Rule [c, b] r₁)
    (hs : ListStep (b :: post) l₂) :
    ∃ d, ReflTransGen ListStep (r₁ ++ post) d ∧ ReflTransGen ListStep (c :: l₂) d := by
  rcases listStep_cons_iff.1 hs with ⟨c', post', r₂, rfl, hr₂, rfl⟩ | ⟨post₂, hp, rfl⟩
  · obtain ⟨d, h1, h2⟩ := crit hr₁ hr₂
    refine ⟨d ++ post', ?_, ?_⟩
    · simpa using RewStar.append_right post' h1
    · simpa using RewStar.append_right post' h2
  · exact ⟨r₁ ++ post₂, .single (hp.append_left r₁),
      .single (hr₁.step_at [] post₂ (by simp) (by simp))⟩

/-- **Local confluence** of the rewrite steps of command lists. -/
theorem localConf : ∀ (l l₁ l₂ : List (Cmd Q)), ListStep l l₁ → ListStep l l₂ →
    ∃ d, ReflTransGen ListStep l₁ d ∧ ReflTransGen ListStep l₂ d := by
  intro l
  induction l with
  | nil => intro l₁ l₂ h; exact absurd h (not_listStep_nil _)
  | cons c l ih =>
    intro l₁ l₂ h₁ h₂
    rcases listStep_cons_iff.1 h₁ with ⟨b, post, r₁, rfl, hr₁, rfl⟩ | ⟨l₁', hs₁, rfl⟩
    · rcases listStep_cons_iff.1 h₂ with ⟨b', post', r₂, he, hr₂, rfl⟩ | ⟨l₂', hs₂, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [rule_det hr₁ hr₂]
        exact ⟨_, .refl, .refl⟩
      · exact head_inner hr₁ hs₂
    · rcases listStep_cons_iff.1 h₂ with ⟨b', post', r₂, rfl, hr₂, rfl⟩ | ⟨l₂', hs₂, rfl⟩
      · obtain ⟨d, h1, h2⟩ := head_inner hr₂ hs₁
        exact ⟨d, h2, h1⟩
      · obtain ⟨d, h1, h2⟩ := ih l₁' l₂' hs₁ hs₂
        exact ⟨c :: d, RewStar.cons c h1, RewStar.cons c h2⟩

/-- Local confluence of the rewrite steps of patterns. -/
theorem localConf_rewrites (P P₁ P₂ : Pattern Q) (h₁ : Rewrites P P₁) (h₂ : Rewrites P P₂) :
    ∃ D, RewritesStar P₁ D ∧ RewritesStar P₂ D := by
  obtain ⟨d, hd₁, hd₂⟩ := localConf _ _ _ h₁.2.2.2 h₂.2.2.2
  refine ⟨withCmds P d, ?_, ?_⟩
  · have e := h₁.eq_withCmds
    rw [e]
    exact rewritesStar_withCmds hd₁
  · have e := h₂.eq_withCmds
    rw [e]
    exact rewritesStar_withCmds hd₂

end QCertBench.STANDARD
