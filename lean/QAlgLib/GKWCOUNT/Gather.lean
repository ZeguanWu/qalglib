import QAlgLib.GKWCOUNT.NormalForm

/-!
# GKWCOUNT, part 1: the CNOT circuit `D` of (102)–(105)

GKW24 p. 36: `C''(I ⊗ Z)C''† = I ⊗ Z(s)` (102). "Let `D` be an `(r + m)`-qubit CNOT circuit reversing this
mapping, i.e. `D Z(s) D†` equals the single-qubit `Z` gate on the last qubit." Then (105):
`C'''|φ'_λ⟩|0^{r+m}⟩ = (I ⊗ D)|ψ'_λ⟩|0^{r+m}⟩ = |ψ'_λ⟩|0^{r+m}⟩`, "where the second equality uses the fact
that `D` is a CNOT circuit".

Here the wires that carry `|0⟩` form a set `W` (the first `r` wires and the ancillas, route P1).
* `gather`: a non-identity string `Z(u)` supported on `W` goes to `Z_L`, for any `L ∈ W`, under
  conjugation by CNOTs whose controls lie in `W` (local step: GKW24 states that such a `D` exists).
* `cnotCtrl_fixes`: such a circuit fixes every state that each `Z_a`, `a ∈ W`, fixes (the second
  equality of (105)).
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI

noncomputable section

variable {N : ℕ}

/-- A state that `Z_a` fixes vanishes on the labels with `1` on wire `a`. -/
lemma zero_of_fixed_zAt {v : State N} {a : Fin N} (h : act (pauliString (zAt a)) v = v) {x : Qubits N}
    (hx : x a = 1) : v x = 0 := by
  have h1 := congrArg (fun w : State N => w x) h
  simp only [act_apply] at h1
  rw [Finset.sum_eq_single x] at h1
  · rw [pauliString_diag (zAt_ZI a), ite_eq_left rfl, Finset.prod_eq_single a] at h1
    · have hz : zAt a a = 3 := Function.update_self _ _ _
      rw [hz] at h1
      simp only [hx, and_self, ite_true] at h1
      have h2 : (2 : ℂ) * v x = 0 := by linear_combination -h1
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    · intro i _ hi
      have hz : zAt a i = 0 := Function.update_of_ne hi _ _
      simp [hz]
    · simp
  · intro y _ hy
    rw [pauliString_diag (zAt_ZI a), ite_eq_right (Ne.symm hy), zero_mul]
  · simp

lemma comp_pair_qubits {a b : Fin N} (hab : a ≠ b) (x : Qubits N) : x ∘ pair a b hab = ![x a, x b] := by
  funext i
  fin_cases i <;> rfl

/-- A CNOT whose control `a` carries `|0⟩` (that is, `Z_a` fixes the state) does nothing. -/
lemma cnot_fixes {v : State N} {a b : Fin N} (hab : a ≠ b)
    (h : act (pauliString (zAt a)) v = v) : act ((cI a b hab).eval cliffordMat) v = v := by
  ext x
  rw [act_apply]
  show ∑ y, embed (pair a b hab) (cliffordMat 2 .CNOT) x y * v y = v x
  -- for `y` with `y a = 0`, the entry is `[x = y]`
  have hentry : ∀ y : Qubits N, y a = 0 →
      embed (pair a b hab) (cliffordMat 2 .CNOT) x y = if x = y then 1 else 0 := by
    intro y hy
    rw [embed_apply, cnot_apply]
    have hlab : cnotLabel (y ∘ pair a b hab) = y ∘ pair a b hab := by
      rw [comp_pair_qubits, cnotLabel]
      simp [hy]
    rw [hlab]
    by_cases hxy : x = y
    · subst hxy
      simp [Agree.refl]
    · rw [ite_eq_right hxy]
      split_ifs with h1 h2
      · exact absurd (eq_of_agree_of_comp_eq h1 h2) hxy
      · rfl
      · rfl
  by_cases hxa : x a = 1
  · rw [zero_of_fixed_zAt h hxa]
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases fin2_cases (y a) with hya | hya
    · rw [hentry y hya]
      have hxy : x ≠ y := fun e => by
        rw [e, hya] at hxa
        exact absurd hxa (by decide)
      rw [ite_eq_right hxy, zero_mul]
    · rw [zero_of_fixed_zAt h hya, mul_zero]
  · rw [Finset.sum_eq_single x]
    · have hxa0 : x a = 0 := (fin2_cases (x a)).resolve_right hxa
      rw [hentry x hxa0, ite_eq_left rfl, one_mul]
    · intro y _ hyx
      rcases fin2_cases (y a) with hya | hya
      · rw [hentry y hya, ite_eq_right (Ne.symm hyx), zero_mul]
      · rw [zero_of_fixed_zAt h hya, mul_zero]
    · simp

/-- Every instruction of `D` is a CNOT whose control lies in `W`. -/
def CnotCtrl (W : Fin N → Prop) (D : Circuit CliffordGate N) : Prop :=
  ∀ i ∈ D, ∃ (a b : Fin N) (hab : a ≠ b), i = cI a b hab ∧ W a

lemma cnotCtrl_append {W : Fin N → Prop} {D D' : Circuit CliffordGate N} (h : CnotCtrl W D)
    (h' : CnotCtrl W D') : CnotCtrl W (D ++ D') :=
  fun i hi => (List.mem_append.1 hi).elim (h i) (h' i)

lemma cnotCtrl_single {W : Fin N → Prop} {a b : Fin N} (hab : a ≠ b) (ha : W a) :
    CnotCtrl W [cI a b hab] := by
  intro i hi
  rw [List.mem_singleton] at hi
  exact ⟨a, b, hab, hi, ha⟩

/-- **(105), second equality**: a CNOT circuit with its controls in `W` fixes every state that each
`Z_a`, `a ∈ W`, fixes. -/
lemma cnotCtrl_fixes {W : Fin N → Prop} {v : State N}
    (hv : ∀ a, W a → act (pauliString (zAt a)) v = v) :
    ∀ D : Circuit CliffordGate N, CnotCtrl W D → act (cliffordOp D) v = v
  | [], _ => by
    show act (1 : Op N) v = v
    exact act_one_apply v
  | i :: D, h => by
    obtain ⟨a, b, hab, rfl, ha⟩ := h i (by simp)
    have hD : CnotCtrl W D := fun j hj => h j (List.mem_cons_of_mem _ hj)
    show act (Circuit.eval cliffordMat D * (cI a b hab).eval cliffordMat) v = v
    rw [act_mul_apply, cnot_fixes hab (hv a ha), cnotCtrl_fixes hv D hD]

/-- `CNOT` from `a` to `L` removes `Z_a` when `Z_L` is present. -/
lemma maps_cnot_remove {a L : Fin N} (h : a ≠ L) {u : PauliIndex N} (ha : u a = 3) (hL : u L = 3) :
    Maps [cI a L h] u (Function.update u a 0) 1 := by
  rw [maps_singleton, cI_conj, ha, hL]
  have e1 : cnotS 3 3 = 1 := by simp [cnotS]
  have e2 : cnotA 3 3 = 0 := by decide
  have e3 : cnotB 3 3 = 3 := by decide
  have e4 : Function.update (Function.update u a 0) L 3 = Function.update u a 0 := by
    rw [Function.update_eq_self_iff, Function.update_of_ne (Ne.symm h), hL]
  rw [e1, e2, e3, e4]

/-- `CNOT` from `L` to `j` puts `Z` on `L` when `Z_j` is present and `L` is `I`. -/
lemma maps_cnot_add {L j : Fin N} (h : L ≠ j) {u : PauliIndex N} (hL : u L = 0) (hj : u j = 3) :
    Maps [cI L j h] u (Function.update u L 3) 1 := by
  rw [maps_singleton, cI_conj, hL, hj]
  have e1 : cnotS 0 3 = 1 := by simp [cnotS]
  have e2 : cnotA 0 3 = 3 := by decide
  have e3 : cnotB 0 3 = 3 := by decide
  have e4 : Function.update (Function.update u L 3) j 3 = Function.update u L 3 := by
    rw [Function.update_eq_self_iff, Function.update_of_ne (Ne.symm h), hj]
  rw [e1, e2, e3, e4]

lemma gather_at {W : Fin N → Prop} {L : Fin N} (T : Finset (Fin N)) :
    ∀ u : PauliIndex N, (∀ j, u j = 0 ∨ u j = 3) → u L = 3 →
      (∀ j, j ≠ L → u j ≠ 0 → j ∈ T) → (∀ j ∈ T, W j) →
      ∃ D : Circuit CliffordGate N, CnotCtrl W D ∧ Maps D u (zAt L) 1 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro u _ huL hT _
    refine ⟨[], fun i hi => by simp at hi, ?_⟩
    have : u = zAt L := by
      funext j
      by_cases hj : j = L
      · subst hj
        rw [huL, zAt, Function.update_self]
      · rw [zAt, Function.update_of_ne hj]
        by_contra hne
        exact absurd (hT j hj hne) (by simp)
    rw [this]
    exact Maps.nil _
  | insert a T haT ih =>
    intro u hu huL hT hW
    by_cases hcase : a ≠ L ∧ u a = 3
    · obtain ⟨haL, hua⟩ := hcase
      obtain ⟨D, hD, hM⟩ := ih (Function.update u a 0)
        (fun j => by
          by_cases hj : j = a
          · subst hj
            rw [Function.update_self]
            exact Or.inl rfl
          · rw [Function.update_of_ne hj]
            exact hu j)
        (by rw [Function.update_of_ne (Ne.symm haL)]; exact huL)
        (fun j hjL hj => by
          have hja : j ≠ a := fun e => by
            subst e
            exact hj (Function.update_self _ _ _)
          rw [Function.update_of_ne hja] at hj
          rcases Finset.mem_insert.1 (hT j hjL hj) with h | h
          · exact absurd h hja
          · exact h)
        (fun j hj => hW j (Finset.mem_insert_of_mem hj))
      refine ⟨[cI a L haL] ++ D,
        cnotCtrl_append (cnotCtrl_single haL (hW a (Finset.mem_insert_self a T))) hD, ?_⟩
      have := (maps_cnot_remove haL hua huL).append hM
      rwa [one_mul] at this
    · obtain ⟨D, hD, hM⟩ := ih u hu huL
        (fun j hjL hj => by
          rcases Finset.mem_insert.1 (hT j hjL hj) with h | h
          · subst h
            exfalso
            apply hcase
            refine ⟨hjL, ?_⟩
            rcases hu j with h0 | h3
            · exact absurd h0 hj
            · exact h3
          · exact h)
        (fun j hj => hW j (Finset.mem_insert_of_mem hj))
      exact ⟨D, hD, hM⟩

/-- **The CNOT circuit `D`** of (102)–(103): a non-identity string of `Z`s supported on `W` goes to `Z_L`,
for any `L ∈ W`, by CNOTs with their controls in `W`. -/
lemma gather {W : Fin N → Prop} {L : Fin N} (hWL : W L) (u : PauliIndex N)
    (hu : ∀ j, u j = 0 ∨ u j = 3) (huW : ∀ j, u j ≠ 0 → W j) (hne : ∃ j, u j ≠ 0) :
    ∃ D : Circuit CliffordGate N, CnotCtrl W D ∧ Maps D u (zAt L) 1 := by
  classical
  let T : Finset (Fin N) := Finset.univ.filter W
  have hTW : ∀ j ∈ T, W j := fun j hj => (Finset.mem_filter.1 hj).2
  rcases hu L with hL0 | hL3
  · obtain ⟨j₀, hj₀⟩ := hne
    have hj₀3 : u j₀ = 3 := (hu j₀).resolve_left hj₀
    have hLj : L ≠ j₀ := fun e => by
      rw [e] at hL0
      exact hj₀ hL0
    have hM1 := maps_cnot_add hLj hL0 hj₀3
    obtain ⟨D, hD, hM⟩ := gather_at (W := W) (L := L) T (Function.update u L 3)
      (fun j => by
        by_cases hj : j = L
        · subst hj
          rw [Function.update_self]
          exact Or.inr rfl
        · rw [Function.update_of_ne hj]
          exact hu j)
      (Function.update_self _ _ _)
      (fun j hjL hj => by
        rw [Function.update_of_ne hjL] at hj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huW j hj⟩)
      hTW
    refine ⟨[cI L j₀ hLj] ++ D, cnotCtrl_append (cnotCtrl_single hLj hWL) hD, ?_⟩
    have := hM1.append hM
    rwa [one_mul] at this
  · exact gather_at T u hu hL3
      (fun j _ hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, huW j hj⟩) hTW

end

end QAlgLib.GKWCOUNT
