import QAlgLib.GKWCOUNT.Stab

/-!
# GKWCOUNT, part 1: the normal form of `Stab({|φ_λ⟩})` (route P1)

GKW24 p. 36, proof of Lemma A.5: "Let `r = log |Stab({|φ_λ⟩})|`. Since `Stab({|φ_λ⟩})` is a commutative
subgroup of the Pauli group and does not contain `−I`, there exists a Clifford `C_φ` conjugating
`Stab({|φ_λ⟩})` to the group of `Z` operators on the last `r` qubits [CG97]".

[CG97] (Cleve–Gottesman, quant-ph/9607030) takes every generator with sign `+1`, so it does not cover this
step (route P1 in `items/GKWCOUNT/ITEM.md`). The step is proved here by the elimination of item PAULI
(`PAULI.clifford_step`, after AG04 §VI), run on the stabilizer group of a family instead of one state: as
long as some element of the group is not a string of `Z`s on the wires below `k`, one more element is moved
to `Z_k`. The `Z` operators end on the **first** `r` wires, as in PAULI.

Main results: `normal_form` (a Clifford circuit `C` and `r` such that `Z_j` fixes every `C|φ_λ⟩` for
`j < r` and every element of `Stab({C|φ_λ⟩})` is a string of `Z`s below `r`) and `card_famStab_normal`
(that group has `2^r` elements).
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI

noncomputable section

variable {n : ℕ} {ι : Type}

/-- **One elimination step** (PAULI's `clifford_step`, for a family): if `Z_j` fixes every `Φ_λ` for
`j < k` and some element of `Stab({Φ_λ})` is not a string of `Z`s below `k`, then `k < n` and a Clifford
circuit makes `Z_j` fix every state for `j ≤ k`. -/
lemma fam_step {Φ : ι → State n} (hΦ : ∀ i, ‖Φ i‖ = 1) (i₀ : ι) (k : ℕ)
    (hZ : ∀ j : Fin n, (j : ℕ) < k → ∀ i, act (pauliString (zAt j)) (Φ i) = Φ i)
    {U : UOp n} (hU : U ∈ famStab Φ) (hUne : ∀ b : Fin n → Fin 2, (U : Op n) ≠ pauliString (maskStr k b)) :
    k < n ∧ ∃ C : Circuit CliffordGate n, ∀ j : Fin n, (j : ℕ) < k + 1 → ∀ i,
      act (pauliString (zAt j)) (act (cliffordOp C) (Φ i)) = act (cliffordOp C) (Φ i) := by
  classical
  have h₀ := hΦ i₀
  have hZS : ∀ j : Fin n, (j : ℕ) < k → pU (zAt j) ∈ famStab Φ := fun j hj =>
    mem_famStab.2 ⟨pU_mem _, hZ j hj⟩
  obtain ⟨e, s, hUs⟩ := famStab_phase h₀ hU
  have hsign : ((-1 : ℂ) ^ (e : ℕ)) = 1 ∨ ((-1 : ℂ) ^ (e : ℕ)) = -1 := neg_one_pow_eq_or ℂ _
  -- `s` is `I` or `Z` on the wires below `k`
  have hs03 : ∀ j : Fin n, (j : ℕ) < k → s j = 0 ∨ s j = 3 := by
    intro j hj
    apply of_commute_z
    have hcomm := famStab_commute h₀ hU (hZS j hj)
    have h1 := congrArg (fun W : UOp n => (W : Op n)) hcomm
    simp only [coe_uMul, coe_pU, hUs, smul_mul_assoc, mul_smul_comm] at h1
    exact smul_cancel_sign hsign h1
  let t : PauliIndex n := fun j => if (j : ℕ) < k then s j else 0
  have htS : pU t ∈ famStab Φ := mask_mem hZS t
    (fun j hj => by
      have e : t j = s j := ite_eq_left hj
      rw [e]
      exact hs03 j hj)
    (fun j hj => ite_eq_right (not_lt.2 hj))
  let s' : PauliIndex n := fun j => if (j : ℕ) < k then 0 else s j
  have hmul : pauliString s * pauliString t = pauliString s' := by
    rw [pauliString_mul_prod, pauliString_eq s']
    congr 1
    funext j
    by_cases hj : (j : ℕ) < k
    · simp only [t, s', hj, ite_true]
      rw [pauliMat_mul_self, pauliMat_zero]
    · simp only [t, s', hj, ite_false]
      rw [pauliMat_zero, mul_one]
  have hU' : ((U * pU t : UOp n) : Op n) = ((-1 : ℂ) ^ (e : ℕ)) • pauliString s' := by
    rw [coe_uMul, coe_pU, hUs, smul_mul_assoc, hmul]
  have hU'mem : U * pU t ∈ famStab Φ := mul_mem hU htS
  have hlow : ∀ j : Fin n, (j : ℕ) < k → s' j = 0 := fun j hj => ite_eq_left hj
  have hne : ∃ j, s' j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hs0 : s' = fun _ => 0 := funext hall
    rw [hs0, pauliString_zero'] at hU'
    have hc1 : ((-1 : ℂ) ^ (e : ℕ)) = 1 := by
      rcases hsign with h | h
      · exact h
      · exfalso
        apply famStab_ne_neg h₀ hU'mem
        rw [hU', h]
        simp
    rw [hc1, one_smul] at hU'
    -- so `U = W_t`, a string of `Z`s below `k`
    apply hUne (fun j => if t j = 3 then 1 else 0)
    have hUeq : (U : Op n) = pauliString t := by
      have h1 : (U : Op n) * pauliString t = 1 := by simpa using hU'
      calc (U : Op n) = (U : Op n) * (pauliString t * pauliString t) := by
            rw [pauliString_mul_self, mul_one]
        _ = pauliString t := by rw [← mul_assoc, h1, one_mul]
    rw [hUeq]
    congr 1
    funext j
    by_cases hj : (j : ℕ) < k
    · have et : t j = s j := ite_eq_left hj
      have hj' : j < k := hj
      rcases hs03 j hj with h | h
      · simp [maskStr, et, h, hj']
      · simp [maskStr, et, h, hj']
    · have et : t j = 0 := ite_eq_right hj
      have hj' : ¬ j < k := hj
      simp [maskStr, et, hj']
  obtain ⟨j₁, hj₁⟩ := hne
  have hk : k < n := by
    have hkj : k ≤ (j₁ : ℕ) := not_lt.1 fun h => hj₁ (hlow j₁ h)
    exact lt_of_le_of_lt hkj j₁.2
  obtain ⟨C, hC, hCZ⟩ := exists_to_Z ⟨k, hk⟩ s' hlow ⟨j₁, hj₁⟩ hsign
  refine ⟨hk, C, fun j hj i => ?_⟩
  have hact : act (U * pU t : UOp n) (Φ i) = Φ i := (mem_famStab.1 hU'mem).2 i
  have hrw : ∀ A B : Op n, A = cliffordOp C * B * (cliffordOp C)ᴴ → act B (Φ i) = Φ i →
      act A (act (cliffordOp C) (Φ i)) = act (cliffordOp C) (Φ i) := by
    intro A B hAB hB
    have hunit : (cliffordOp C)ᴴ * cliffordOp C = 1 := mem_unitaryGroup_iff'.1 (cliffordOp_mem C)
    rw [hAB, ← act_mul_apply]
    have : cliffordOp C * B * (cliffordOp C)ᴴ * cliffordOp C = cliffordOp C * B := by
      rw [mul_assoc, hunit, mul_one]
    rw [this, act_mul_apply, hB]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | hjk
  · refine hrw _ _ ?_ (hZ j hjk i)
    have hm := Maps.of_onWires hC (zAt j)
      (fun m hm => Function.update_of_ne (fun h => absurd hm (by rw [h]; exact not_le.2 hjk)) _ _)
    rw [Maps, one_smul] at hm
    exact hm.symm
  · have hjk' : j = ⟨k, hk⟩ := Fin.ext hjk
    subst hjk'
    refine hrw _ ((-1 : ℂ) ^ (e : ℕ) • pauliString s') hCZ.symm ?_
    rw [← hU']
    exact hact

/-- **The normal form** (GKW24 p. 36, (99); route P1): for a non-empty family of unit vectors, a Clifford
circuit `C` and `r ≤ n` such that `Z_j` fixes every `C|φ_λ⟩` for `j < r`, and every element of
`Stab({C|φ_λ⟩})` is a string of `Z`s on the wires below `r`. -/
theorem normal_form {Φ : ι → State n} (hΦ : ∀ i, ‖Φ i‖ = 1) (i₀ : ι) :
    ∃ (r : ℕ) (C : Circuit CliffordGate n), r ≤ n ∧
      (∀ j : Fin n, (j : ℕ) < r → ∀ i,
        act (pauliString (zAt j)) (act (cliffordOp C) (Φ i)) = act (cliffordOp C) (Φ i)) ∧
      ∀ U ∈ famStab (fun i => act (cliffordOp C) (Φ i)), ∃ b : Fin n → Fin 2,
        (U : Op n) = pauliString (maskStr r b) := by
  classical
  let Q : ℕ → Prop := fun k => ∃ C : Circuit CliffordGate n, ∀ j : Fin n, (j : ℕ) < k → ∀ i,
    act (pauliString (zAt j)) (act (cliffordOp C) (Φ i)) = act (cliffordOp C) (Φ i)
  have hQ0 : Q 0 := ⟨[], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C, hC⟩ : Q (Nat.findGreatest Q n) := Nat.findGreatest_spec (Nat.zero_le n) hQ0
  refine ⟨Nat.findGreatest Q n, C, Nat.findGreatest_le n, hC, fun U hU => ?_⟩
  by_contra hne
  push Not at hne
  have hΦ' : ∀ i, ‖act (cliffordOp C) (Φ i)‖ = 1 := fun i => by
    rw [show cliffordOp C = ((uC C : UOp n) : Op n) from rfl, uOp_act_norm, hΦ]
  obtain ⟨hlt, C', hC'⟩ := fam_step hΦ' i₀ _ hC hU hne
  refine Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (Nat.succ_le_of_lt hlt) ⟨C ++ C', fun j hj i => ?_⟩
  have happ : cliffordOp (C ++ C') = cliffordOp C' * cliffordOp C := Circuit.eval_append cliffordMat C C'
  rw [happ, act_mul_apply]
  exact hC' j hj i

/-- The strings of `Z`s below `r`, from `b : Fin r → Fin 2`. -/
def maskOf {r : ℕ} (b : Fin r → Fin 2) : Fin n → Fin 2 :=
  fun j => if h : (j : ℕ) < r then b ⟨j, h⟩ else 0

/-- **In normal form, `|Stab| = 2^r`** (GKW24 p. 36: `r = log |Stab({|φ_λ⟩})|`). -/
lemma card_famStab_normal {Ψ : ι → State n} {r : ℕ} (hr : r ≤ n)
    (hZ : ∀ j : Fin n, (j : ℕ) < r → ∀ i, act (pauliString (zAt j)) (Ψ i) = Ψ i)
    (hmask : ∀ U ∈ famStab Ψ, ∃ b : Fin n → Fin 2, (U : Op n) = pauliString (maskStr r b)) :
    Nat.card (famStab Ψ) = 2 ^ r := by
  classical
  have hZS : ∀ j : Fin n, (j : ℕ) < r → pU (zAt j) ∈ famStab Ψ := fun j hj =>
    mem_famStab.2 ⟨pU_mem _, hZ j hj⟩
  have hmem : ∀ b : Fin n → Fin 2, pU (maskStr r b) ∈ famStab Ψ := fun b =>
    mask_mem hZS (maskStr r b)
      (fun j _ => by
        unfold maskStr
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl)
      (fun j hj => by
        unfold maskStr
        rw [ite_eq_right fun h => absurd h.1 (not_lt.2 hj)])
  let f : (Fin r → Fin 2) → famStab Ψ := fun b => ⟨pU (maskStr r (maskOf b)), hmem _⟩
  have hinj : Function.Injective f := by
    intro b b' h
    have h1 : pauliString (maskStr r (maskOf (n := n) b)) = pauliString (maskStr r (maskOf b')) :=
      congrArg (fun W : famStab Ψ => ((W : UOp n) : Op n)) h
    have h2 := linearIndependent_pauliString.injective h1
    funext i
    have h3 := congrFun h2 ⟨i, lt_of_lt_of_le i.2 hr⟩
    have hi : ((⟨i, lt_of_lt_of_le i.2 hr⟩ : Fin n) : ℕ) < r := i.2
    simp only [maskStr, maskOf, hi, true_and, dite_eq_left] at h3
    rcases fin2_cases (b i) with hb | hb <;> rcases fin2_cases (b' i) with hb' | hb' <;>
      simp [hb, hb'] at h3 ⊢
  have hsurj : Function.Surjective f := by
    intro U
    obtain ⟨b, hb⟩ := hmask U U.2
    refine ⟨fun i => b ⟨i, lt_of_lt_of_le i.2 hr⟩, Subtype.ext (uOp_ext ?_)⟩
    show pauliString (maskStr r (maskOf _)) = _
    rw [hb]
    congr 1
    funext j
    simp only [maskStr, maskOf]
    by_cases hj : (j : ℕ) < r
    · simp [hj]
    · simp [hj]
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end

end QAlgLib.GKWCOUNT
