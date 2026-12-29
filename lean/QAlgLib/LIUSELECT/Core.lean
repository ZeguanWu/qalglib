import QAlgLib.LIUSELECT.Step

/-!
# LIUSELECT, part 1: the select circuit for any table of integers (proof)

`core`: one constant `c₀`; for every address size `μ`, target size `κ`, precision `B`, sequence
`sq` of `L ≥ 1` steps (each diagonal, or conjugated on one target wire) and table `T` (for each
address `x`, step `s` and target basis state `y`, the integer that step `s` adds to the catalyst),
a Clifford+T circuit with at most `c₀ (√(r 2^μ) + r)` T gates and as many ancillas,
`r = L 2^κ (B + 1)` the number of table bits, that is exact given the catalyst for the branches
`realize B sq (T x)` (Eq. (C3)).

The circuit (Liu26 p. 18) loads the address's table with item `BOOLORCL`'s lookup
(`lookup_placed`), runs the steps (`Step`), and erases the table with the same lookup.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

/-- **The operator of the steps `sq` with the integers `tab`**: the steps in order, the first
applied first. -/
def realize (B : ℕ) {κ L : ℕ} (sq : Fin L → Option (Fin κ)) (tab : Fin L → Qubits κ → ℤ) :
    Op κ :=
  ((List.ofFn fun s => stepOp B (sq s) (tab s)).reverse).prod

/-- The number of table bits, `L 2^κ (B + 1)`. -/
def rr (L κ B : ℕ) : ℕ := L * (2 ^ κ * (B + 1))

lemma tCount_flatten_ofFn_le {N : ℕ} : ∀ {L : ℕ} (P : Fin L → Program N) (m : ℕ),
    (∀ s, tCount (P s) ≤ m) → tCount (List.ofFn P).flatten ≤ L * m
  | 0, P, m, _ => by simp [tCount_nil]
  | L + 1, P, m, h => by
    rw [List.ofFn_succ, List.flatten_cons, tCount_append]
    have h1 := tCount_flatten_ofFn_le (fun s => P s.succ) m (fun s => h s.succ)
    have h0 := h 0
    rw [add_mul, one_mul]
    omega

/-- **The select circuit for any table** (Liu26 p. 18, App. C2): load, steps, erase. -/
theorem core : ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ (μ κ B L : ℕ), 1 ≤ L → ∀ (sq : Fin L → Option (Fin κ))
    (T : Qubits μ → Fin L → Qubits κ → ℤ),
    ∃ (w : ℕ) (C : Program (((μ + κ) + w) + (B + 1))),
      (tCount C : ℝ) ≤ c₀ * (Real.sqrt ((rr L κ B : ℝ) * 2 ^ μ) + rr L κ B) ∧
      ((w + (B + 1) : ℕ) : ℝ) ≤ c₀ * (Real.sqrt ((rr L κ B : ℝ) * 2 ^ μ) + rr L κ B) ∧
      ExactGiven C (fun x => realize B sq (T x)) := by
  obtain ⟨cL, hcL, hlk⟩ := lookup_placed
  refine ⟨2 * cL + 200, by positivity, fun μ κ B L hL sq T => ?_⟩
  have hpk : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have hk1 : 2 ^ κ ≤ rr L κ B := by
    unfold rr
    calc 2 ^ κ = 1 * (2 ^ κ * 1) := by ring
      _ ≤ L * (2 ^ κ * (B + 1)) := Nat.mul_le_mul hL (Nat.mul_le_mul_left _ (by omega))
  have hb1 : B + 1 ≤ rr L κ B := by
    unfold rr
    calc B + 1 = 1 * (1 * (B + 1)) := by ring
      _ ≤ L * (2 ^ κ * (B + 1)) := Nat.mul_le_mul hL (Nat.mul_le_mul_right _ hpk)
  have hr1 : 1 ≤ rr L κ B := le_trans hpk hk1
  obtain ⟨AL, _, hAL, ℓ, hℓ, hlook⟩ := hlk μ (rr L κ B) hr1
  obtain ⟨AI, _, qI, hAI, hqI, iI⟩ := exists_indicator κ
  -- the indicator circuit on the target and the one-hot register
  have hwI : Function.Injective (Sum.elim (tw μ κ (wd L κ B AL AI) B)
      (Sum.elim (fun y' : Qubits κ => ww (L := L) (B := B) (AL := AL) (AI := AI) μ (indK y'))
        (fun a : AI => ww μ (iancK a)))) := by
    refine Function.Injective.sumElim (fun i i' h => by simpa using h)
      (Function.Injective.sumElim (fun a a' h => by simpa using h)
        (fun a a' h => by simpa using h) (fun a b => by simp)) ?_
    intro i b
    rcases b with b | b <;> simp [ww]
  obtain ⟨CI, hCIt, hCI⟩ := iI _ _ hwI
  have hIOK : IndOK (L := L) (B := B) (AL := AL) μ CI := fun u hu => hCI u hu
  -- the lookup of the table
  have hcard : Fintype.card (Fin L × Qubits κ × Fin (B + 1)) = rr L κ B := by
    simp [rr, Fintype.card_prod]
  let eT : Fin L × Qubits κ × Fin (B + 1) ≃ Fin (rr L κ B) := Fintype.equivFinOfCardEq hcard
  have hwL : Function.Injective (Sum.elim (aw μ κ (wd L κ B AL AI) B)
      (Sum.elim (fun j : Fin (rr L κ B) => ww (AL := AL) (AI := AI) μ (tabK (eT.symm j)))
        (fun a : AL => ww μ (lancK a)))) := by
    refine Function.Injective.sumElim (fun i i' h => by simpa using h)
      (Function.Injective.sumElim (fun j j' h => by simpa using h)
        (fun a a' h => by simpa using h) (fun a b => by simp)) ?_
    intro i b
    rcases b with b | b <;> simp [ww]
  obtain ⟨CL, hCLt, hCL⟩ := hlook (fun x j => tbits (T x) (eT.symm j)) _ _ hwL
  have hsum : ∀ x : Qubits μ, ∑ j, (Pi.single (ww (AL := AL) (AI := AI) μ (tabK (eT.symm j)))
      (tbits (T x) (eT.symm j)) : Qubits (((μ + κ) + wd L κ B AL AI) + (B + 1))) =
      ∑ p, Pi.single (ww μ (tabK p)) (tbits (T x) p) :=
    fun x => Fintype.sum_equiv eT.symm _ _ (fun j => rfl)
  have hload : ∀ (x : Qubits μ) (y : Qubits κ) (k : Qubits (B + 1)),
      act (progOp CL) (ket (lab x y (zc 0) k)) =
        ket (lab x y (zc (content (AL := AL) (AI := AI) (tbits (T x)) 0 0)) k) := by
    intro x y k
    have e0 : zc (0 : Wk L κ B AL AI → Fin 2) = zc (content 0 0 0) := by rw [content_zero]
    rw [e0]
    have h := hCL (lab x y (zc (content 0 0 0)) k) (fun a => by simp [content])
    simp only [Sum.elim_inl, Sum.elim_inr, lab_aw] at h
    rw [hsum x, lab_add_tab, zero_add] at h
    exact h
  have hunload : ∀ (x : Qubits μ) (y : Qubits κ) (k : Qubits (B + 1)),
      act (progOp CL) (ket (lab x y (zc (content (AL := AL) (AI := AI) (tbits (T x)) 0 0)) k)) =
        ket (lab x y (zc 0) k) := by
    intro x y k
    have h := hCL (lab x y (zc (content (tbits (T x)) 0 0)) k) (fun a => by simp [content])
    simp only [Sum.elim_inl, Sum.elim_inr, lab_aw] at h
    rw [hsum x, lab_add_tab, fun_add_self, content_zero] at h
    exact h
  -- the circuit
  let P : Fin L → Program (((μ + κ) + wd L κ B AL AI) + (B + 1)) :=
    fun s => stepProg μ CI (sq s) s
  refine ⟨wd L κ B AL AI, CL ++ (List.ofFn P).flatten ++ CL, ?_, ?_, ?_⟩
  · -- the T-count
    have hstep : ∀ s, tCount (P s) ≤ 2 * (qI * 7) + 2 * (2 ^ κ * (B + 1) * 7) + 56 * B := by
      intro s
      have h := tCount_stepProg_le μ CI (sq s) s
      rw [hCIt] at h
      exact h
    have h1 := tCount_flatten_ofFn_le P _ hstep
    have hle : L * (2 * (qI * 7) + 2 * (2 ^ κ * (B + 1) * 7) + 56 * B) ≤ 126 * rr L κ B := by
      have a1 : L * qI ≤ L * (4 * 2 ^ κ) := Nat.mul_le_mul_left _ hqI
      have a2 : L * 2 ^ κ ≤ rr L κ B := by
        unfold rr
        exact Nat.mul_le_mul_left _ (by nlinarith)
      have a3 : L * B ≤ rr L κ B := by
        unfold rr
        exact Nat.mul_le_mul_left _ (by nlinarith)
      have e : L * (2 * (qI * 7) + 2 * (2 ^ κ * (B + 1) * 7) + 56 * B) =
          14 * (L * qI) + 14 * rr L κ B + 56 * (L * B) := by
        unfold rr
        ring
      have e2 : L * (4 * 2 ^ κ) = 4 * (L * 2 ^ κ) := by ring
      omega
    have hT : tCount (CL ++ (List.ofFn P).flatten ++ CL) ≤ 2 * ℓ + 126 * rr L κ B := by
      rw [tCount_append, tCount_append, hCLt]
      omega
    have hS := Real.sqrt_nonneg ((rr L κ B : ℝ) * 2 ^ μ)
    have hR : (0 : ℝ) ≤ rr L κ B := Nat.cast_nonneg _
    have hTR : (tCount (CL ++ (List.ofFn P).flatten ++ CL) : ℝ) ≤ 2 * ℓ + 126 * rr L κ B := by
      exact_mod_cast hT
    nlinarith [hℓ, hcL]
  · -- the ancillas
    have hw : wd L κ B AL AI =
        rr L κ B + Fintype.card AL + 2 ^ κ + Fintype.card AI + (B + 1) + B := by
      simp only [wd, Wk, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
        rr]
      ring
    have hnat : wd L κ B AL AI + (B + 1) ≤ 7 * rr L κ B + Fintype.card AL := by
      rw [hw]
      omega
    have hS := Real.sqrt_nonneg ((rr L κ B : ℝ) * 2 ^ μ)
    have hR : (0 : ℝ) ≤ rr L κ B := Nat.cast_nonneg _
    have hW : ((wd L κ B AL AI + (B + 1) : ℕ) : ℝ) ≤ 7 * rr L κ B + Fintype.card AL := by
      exact_mod_cast hnat
    nlinarith [hAL, hcL]
  · -- exact given the catalyst
    intro x ψ
    show act (progOp (CL ++ (List.ofFn P).flatten ++ CL)) (big x ψ (zc 0) (catalyst B)) =
      big x (act (realize B sq (T x)) ψ) (zc 0) (catalyst B)
    have hst : Acts (List.ofFn P).flatten x (zc (content (AL := AL) (AI := AI) (tbits (T x)) 0 0))
        (realize B sq (T x)) := by
      have h := acts_flatten x (zc (content (AL := AL) (AI := AI) (tbits (T x)) 0 0))
        (List.ofFn fun s => (P s, stepOp B (sq s) (T x s))) (by
          intro p hp
          obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hp
          exact acts_stepProg x hIOK (T x) (sq s) s)
      simpa [List.map_ofFn, realize, Function.comp_def] using h
    rw [progOp_append, progOp_append, act_mul_apply'', act_mul_apply'',
      act_big_data _ x _ _ (hload x) ψ (catalyst B), hst ψ,
      act_big_data _ x _ _ (hunload x)]

end

end QAlgLib.LIUSELECT
