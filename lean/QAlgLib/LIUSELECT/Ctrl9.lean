import QAlgLib.LIUSELECT.Layout9
import QAlgLib.LIUSELECT.Main

/-!
# LIUSELECT, part 2: the circuit of a singly controlled query of Lemma 9 (proof)

Liu26 App. C3 (p. 19): "Use these slot unitaries in the circuit `U_K̃ = F_S Π SELECT̃ F_S` ... The
Hadamard layers and the address permutation are exact ... For a singly controlled query,
condition both `SELECT̃` and `Π` on the control qubit, leaving the two Hadamard layers
unconditional ... Including the control bit in the lookup addresses at most doubles the table
sizes."

The program, first gate first: the Hadamard layer on the slot register; part 1's select circuit
(`Core.core`) for the rounded multiplexer, with the integers `0` at control `0`; the flag flip at
control `1` and unused slots (`Work9.exactOp_flip9`); the address permutation at control `1`
(`Work9.exactOp_perm9`); the Hadamard layer again. The middle three run in the order
`(c, S, B)(F, T)` and are placed on the frozen order by `Layout9.eqC`.

The cost: the select circuit is bounded by `Main.cost_le` (part 1), the two lookups by Lemma 1
(`Lookup.lookup_placed`) with `r = 1` and `r = 1 + log₂(Dm)` output bits, which is
`O(√(Dm log(2Dm)))` as the paper's address-permutation bound.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-! ## The cost bounds -/

section Cost

/-- The bound of part 1's select circuit for `μ = log₂(Dm)` and `κ = 1 + log₂ b` is at most four
times `bound14`. -/
lemma bound11_le_bound14 (σ β τ B : ℕ) :
    bound11 (σ + β) (1 + τ) B ≤ 4 * bound14 σ β τ B := by
  have h1 : (2 : ℝ) ^ (1 + τ) = 2 * 2 ^ τ := by ring
  have h2 : (2 : ℝ) ^ (σ + β) * B = 2 ^ β * 2 ^ σ * B := by ring
  have hs := Real.sqrt_nonneg ((2 : ℝ) ^ β * 2 ^ σ * B)
  have hl := Real.sqrt_nonneg ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))
  have ht : (0 : ℝ) ≤ 2 ^ τ := by positivity
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have ha : (0 : ℝ) ≤ 2 ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * B) := mul_nonneg ht hs
  have hb : (0 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ 2 * B := mul_nonneg (pow_nonneg ht 2) hB
  unfold bound11 bound14
  rw [h1, h2]
  nlinarith

/-- `√(r 2^{1 + log₂(Dm)}) ≤ 2√(Dm log(2Dm))` and `r ≤ 2√(Dm log(2Dm))` for `r ≤ 1 + log₂(Dm)`. -/
lemma lookup_aux (σ β r : ℕ) (hr : r ≤ 1 + (σ + β)) :
    Real.sqrt ((r : ℝ) * 2 ^ (1 + (σ + β))) ≤
        2 * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ)) ∧
      (r : ℝ) ≤ 2 * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ)) := by
  have hX : (0 : ℝ) < 2 ^ β * 2 ^ σ := by positivity
  have hlog : Real.log (2 * 2 ^ β * 2 ^ σ) = ((1 + (σ + β) : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    congr 1
    ring
  have h2 : (2 : ℝ) * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ)) =
      Real.sqrt (4 * ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hl2 := Real.log_two_gt_d9
  have hr' : (r : ℝ) ≤ ((1 + (σ + β) : ℕ) : ℝ) := by exact_mod_cast hr
  have hn0 : (0 : ℝ) ≤ ((1 + (σ + β) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnX : ((1 + (σ + β) : ℕ) : ℝ) ≤ 2 ^ β * 2 ^ σ := by
    have h := Nat.lt_two_pow_self (n := σ + β)
    have h' : 1 + (σ + β) ≤ 2 ^ β * 2 ^ σ := by
      rw [← pow_add, add_comm β σ]
      omega
    exact_mod_cast h'
  have hm := mul_le_mul_of_nonneg_left hl2.le hn0
  rw [h2, hlog]
  constructor
  · apply Real.sqrt_le_sqrt
    have e : (r : ℝ) * 2 ^ (1 + (σ + β)) = (r * 2) * (2 ^ β * 2 ^ σ) := by ring
    rw [e]
    have e1 : (r : ℝ) * 2 ≤ 4 * (((1 + (σ + β) : ℕ) : ℝ) * Real.log 2) := by linarith
    calc (r : ℝ) * 2 * (2 ^ β * 2 ^ σ)
        ≤ 4 * (((1 + (σ + β) : ℕ) : ℝ) * Real.log 2) * (2 ^ β * 2 ^ σ) :=
          mul_le_mul_of_nonneg_right e1 hX.le
      _ = 4 * (2 ^ β * 2 ^ σ * (((1 + (σ + β) : ℕ) : ℝ) * Real.log 2)) := by ring
  · rw [← Real.sqrt_sq (Nat.cast_nonneg r)]
    apply Real.sqrt_le_sqrt
    have e2 : (r : ℝ) ^ 2 ≤ ((1 + (σ + β) : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) hr' 2
    have e3 : ((1 + (σ + β) : ℕ) : ℝ) ^ 2 ≤ ((1 + (σ + β) : ℕ) : ℝ) * (2 ^ β * 2 ^ σ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hnX hn0
    have e4 : (0 : ℝ) ≤ ((1 + (σ + β) : ℕ) : ℝ) * (2 ^ β * 2 ^ σ) := mul_nonneg hn0 hX.le
    nlinarith

/-- The bound of a lookup with `r ≤ 1 + log₂(Dm)` output bits is at most four times `bound14`. -/
lemma lookup_le_bound14 (σ β τ B r : ℕ) (hr : r ≤ 1 + (σ + β)) :
    Real.sqrt ((r : ℝ) * 2 ^ (1 + (σ + β))) + r ≤ 4 * bound14 σ β τ B := by
  obtain ⟨h1, h2⟩ := lookup_aux σ β r hr
  have ha : (0 : ℝ) ≤ 2 ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * B) := by positivity
  have hb : (0 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ 2 * B := by positivity
  unfold bound14
  linarith

lemma one_le_bound14 (σ β τ B : ℕ) (hB : 1 ≤ B) : 1 ≤ bound14 σ β τ B := by
  have ha : (0 : ℝ) ≤ 2 ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * B) := by positivity
  have hc := Real.sqrt_nonneg ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))
  have h1 : (1 : ℝ) ≤ 2 ^ τ := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ 2 := one_le_pow₀ h1
  have h3 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h4 : (1 : ℝ) ≤ ((2 : ℝ) ^ τ) ^ 2 * B := by nlinarith
  unfold bound14
  linarith

end Cost

/-! ## The placements of the two lookups -/

section Place

variable {σ β τ B wc : ℕ} {AP AF : Type} [Fintype AP] [Fintype AF]

/-- The wires of the flip lookup: the address, the flip bit, its ancillas. -/
def wF9 : Fin (1 + (σ + β)) ⊕ Fin 1 ⊕ AF →
    Fin ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)) :=
  Sum.elim aW9 (Sum.elim (fun _ => xW9 (Sum.inr (Sum.inl ()))) fun a => xW9 (Sum.inr (Sum.inr a)))

lemma wF9_inj :
    Function.Injective (wF9 (σ := σ) (β := β) (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF)) := by
  refine Function.Injective.sumElim (fun i i' h => by simpa using h)
    (Function.Injective.sumElim (fun i i' _ => Subsingleton.elim i i')
      (fun a a' h => by simpa using h) fun _ a => by simp) fun i b => ?_
  rcases b with _ | a
  · exact aW9_ne_xW9 i _
  · exact aW9_ne_xW9 i _

/-- The wires of the address lookup: the address, the register `R`, its ancillas. -/
def wP9 : Fin (1 + (σ + β)) ⊕ Fin (1 + (σ + β)) ⊕ AP →
    Fin ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)) :=
  Sum.elim aW9 (Sum.elim (fun j => xW9 (Sum.inl (Sum.inl j))) fun a => xW9 (Sum.inl (Sum.inr a)))

lemma wP9_inj :
    Function.Injective (wP9 (σ := σ) (β := β) (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF)) := by
  refine Function.Injective.sumElim (fun i i' h => by simpa using h)
    (Function.Injective.sumElim (fun j j' h => by simpa using h)
      (fun a a' h => by simpa using h) fun _ a => by simp) fun i b => ?_
  rcases b with _ | a
  · exact aW9_ne_xW9 i _
  · exact aW9_ne_xW9 i _

end Place

/-! ## The select operator of the controlled query -/

section Select

variable {σ β τ : ℕ}

/-- The integers of the controlled rounded multiplexer: those of the slot at control `1`, zero
at control `0`. -/
def tC9 (K : Op (β + τ)) (g : ℝ) (B : ℕ) (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2))
    (x : Qubits (1 + (σ + β))) : Fin (rL (1 + τ) B + rL (1 + τ) B) → Qubits (1 + τ) → ℤ :=
  if ctlOf x = 1 then t9 K g B row (uOf x) (jOf x) else 0

lemma relOp_core9 (K : Op (β + τ)) (g : ℝ) (B : ℕ)
    (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) :
    relOp (eqC σ β τ) (selOp fun x => realize B (dbl (rSq (1 + τ) B)) (tC9 K g B row x)) =
      controlled (selectOp fun u J => realize B (dbl (rSq (1 + τ) B)) (t9 K g B row u J)) :=
  relOp_selOp _ _ fun c u J => by
    by_cases h : c = 1 <;> simp [tC9, h, realize_zero]

/-- **The controlled query as the product of the five parts** (Hadamard layers unconditional,
Liu26 p. 19). -/
lemma controlled_uK9 (K : Op (β + τ)) (g : ℝ) (B : ℕ)
    (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) :
    controlled (uK (vt9 K g B row) (addrMap2 row)) =
      embed (Fin.natAddEmb 1) (layerS σ β τ) *
        ((controlled (permSB τ (addrMap2 row)) *
          (controlled (selectOp (flipV (τ := τ) row)) *
            controlled (selectOp fun u J => realize B (dbl (rSq (1 + τ) B)) (t9 K g B row u J)))) *
          embed (Fin.natAddEmb 1) (layerS σ β τ)) := by
  have hV : selectOp (vt9 K g B row) = selectOp (flipV (τ := τ) row) *
      selectOp fun u J => realize B (dbl (rSq (1 + τ) B)) (t9 K g B row u J) := by
    rw [selectOp_mul]
    congr 1
    funext u J
    exact vt9_eq K g B row u J
  rw [uK, mul_assoc (layerS σ β τ) (permSB τ (addrMap2 row)),
    QUBSIM.controlled_conj (layerS_mul_self σ β τ), hV, ← controlled_mul, ← controlled_mul]
  simp only [mul_assoc]

end Select

/-! ## The circuit -/

/-- **A singly controlled query of Lemma 9 is implemented exactly given the catalyst** with at
most `c₁ · bound14` T gates and ancillas (Liu26 p. 19). -/
theorem ctrl9 : ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ (σ β τ B : ℕ), 1 ≤ B → ∀ (K : Op (β + τ)) (g : ℝ)
    (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)), Kᴴ = K → SlotList2 K row →
    CostExactOp c₁ (bound14 σ β τ B) B (controlled (uK (vt9 K g B row) (addrMap2 row))) := by
  obtain ⟨c₀, hc₀, hcore⟩ := core
  obtain ⟨cL, hcL, hlk⟩ := lookup_placed
  refine ⟨48 * c₀ + 16 * cL + 5, by positivity, fun σ β τ B hB K g row hK hrow => ?_⟩
  obtain ⟨hL1, hL3, -⟩ := rSpec (1 + τ) B
  -- the select circuit of part 1
  obtain ⟨wc, Csel, hTsel, hWsel, hExsel⟩ := hcore (1 + (σ + β)) (1 + τ) B
    (rL (1 + τ) B + rL (1 + τ) B) (by omega) (dbl (rSq (1 + τ) B)) (tC9 K g B row)
  -- the two lookups (Lemma 1)
  obtain ⟨AF, _, hAF, ℓF, hℓF, hLF⟩ := hlk (1 + (σ + β)) 1 le_rfl
  obtain ⟨AP, _, hAP, ℓP, hℓP, hLP⟩ := hlk (1 + (σ + β)) (1 + (σ + β)) (by omega)
  obtain ⟨LF, hLFt, hLFm⟩ := hLF (fun x _ => flipBit row x) _
    (wF9 (σ := σ) (β := β) (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF)) wF9_inj
  obtain ⟨LP, hLPt, hLPm⟩ := hLP (piX (addrMap2 row)) _
    (wP9 (σ := σ) (β := β) (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF)) wP9_inj
  have hq : ∀ p, addrMap2 row (addrMap2 row p) = p := addrMap2_involutive hK hrow
  -- the three middle parts in the order `(c, S, B)(F, T)`
  have hS := exactOp_relabel (B := B) (Equiv.refl (Fin ((1 + (σ + β)) + (1 + τ))))
    (Fin.castAddEmb (Fintype.card (Wk9 σ β AP AF))) (exactOp_selOp hExsel)
  rw [relOp_refl] at hS
  have hF := exactOp_flip9 (σ := σ) (β := β) (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF)
    (flipBit row) LF fun Y hY => hLFm Y hY
  have hP := exactOp_perm9 (σ := σ) (β := β) (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF)
    (piX (addrMap2 row)) (piX_invol hq) LP fun Y hY => hLPm Y hY
  have hRel := exactOp_relabel (B := B) (eqC σ β τ) (Function.Embedding.refl _)
    (exactOp_append (exactOp_append hS hF) hP)
  rw [relOp_mul, relOp_mul, relOp_perm, relOp_flip, relOp_core9] at hRel
  -- the Hadamard layers
  have hH := exactOp_query (w := wc + Fintype.card (Wk9 σ β AP AF)) (B := B)
    (Circuit.mapWires (Fin.natAddEmb 1) (layerProg σ β τ))
  rw [progOp_mapWires, progOp_layerProg] at hH
  have hEx := exactOp_append (exactOp_append hH hRel) hH
  rw [← controlled_uK9] at hEx
  refine ⟨_, _, ?_, ?_, hEx⟩
  · -- the T count
    have hb14 := one_le_bound14 σ β τ B hB
    have e : tCount (Circuit.mapWires (qEmb (1 + ((σ + 1) + (β + τ)))
          (wc + Fintype.card (Wk9 σ β AP AF)) B)
          (Circuit.mapWires (Fin.natAddEmb 1) (layerProg σ β τ)) ++
        Circuit.mapWires (plE (eqC σ β τ) (Function.Embedding.refl _) B)
          (Circuit.mapWires (plE (Equiv.refl (Fin ((1 + (σ + β)) + (1 + τ))))
            (Fin.castAddEmb (Fintype.card (Wk9 σ β AP AF))) B) Csel ++
            (LF ++ ctCNOT (xW9 (Sum.inr (Sum.inl ()))) (tW9 (Fin.castAdd τ 0)) ++ LF) ++
            (LP ++ swapArr (fun i => xW9 (Sum.inl (Sum.inl i))) aW9 ++ LP)) ++
        Circuit.mapWires (qEmb (1 + ((σ + 1) + (β + τ))) (wc + Fintype.card (Wk9 σ β AP AF)) B)
          (Circuit.mapWires (Fin.natAddEmb 1) (layerProg σ β τ))) =
        tCount Csel + 2 * ℓF + 2 * ℓP := by
      simp only [tCount_append, tCount_mapWires, tCount_layerProg, tCount_ctCNOT, tCount_swapArr,
        hLFt, hLPt]
      ring
    rw [e]
    push_cast
    have h1 := cost_le c₀ hc₀ (σ + β) (1 + (σ + β)) (1 + τ) B (rL (1 + τ) B) (by omega) hB hL3
    have h2 := mul_le_mul_of_nonneg_left (bound11_le_bound14 σ β τ B)
      (by positivity : (0 : ℝ) ≤ 12 * c₀)
    have h3 := mul_le_mul_of_nonneg_left (lookup_le_bound14 σ β τ B 1 (by omega)) hcL
    have h4 := mul_le_mul_of_nonneg_left (lookup_le_bound14 σ β τ B (1 + (σ + β)) le_rfl) hcL
    have h5 : (0 : ℝ) ≤ c₀ * bound14 σ β τ B := mul_nonneg hc₀ (by linarith)
    have h6 : (0 : ℝ) ≤ cL * bound14 σ β τ B := mul_nonneg hcL (by linarith)
    nlinarith
  · -- the ancillas
    have hb14 := one_le_bound14 σ β τ B hB
    have hcard : Fintype.card (Wk9 σ β AP AF) =
        ((1 + (σ + β)) + Fintype.card AP) + (1 + Fintype.card AF) := by
      simp only [Wk9, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have e : ((wc + Fintype.card (Wk9 σ β AP AF) + (B + 1) : ℕ) : ℝ) =
        ((wc + (B + 1) : ℕ) : ℝ) + ((1 + (σ + β) : ℕ) : ℝ) + Fintype.card AP + 1 +
          Fintype.card AF := by
      rw [hcard]
      push_cast
      ring
    rw [e]
    have h1 := cost_le c₀ hc₀ (σ + β) (1 + (σ + β)) (1 + τ) B (rL (1 + τ) B) (by omega) hB hL3
    have h2 := mul_le_mul_of_nonneg_left (bound11_le_bound14 σ β τ B)
      (by positivity : (0 : ℝ) ≤ 12 * c₀)
    have h3 := mul_le_mul_of_nonneg_left (lookup_le_bound14 σ β τ B 1 (by omega)) hcL
    have h4 := mul_le_mul_of_nonneg_left (lookup_le_bound14 σ β τ B (1 + (σ + β)) le_rfl) hcL
    have h7 := lookup_le_bound14 σ β τ B (1 + (σ + β)) le_rfl
    have h8 := Real.sqrt_nonneg (((1 + (σ + β) : ℕ) : ℝ) * 2 ^ (1 + (σ + β)))
    have h5 : (0 : ℝ) ≤ c₀ * bound14 σ β τ B := mul_nonneg hc₀ (by linarith)
    have h6 : (0 : ℝ) ≤ cL * bound14 σ β τ B := mul_nonneg hcL (by linarith)
    nlinarith

end

end QAlgLib.LIUSELECT
