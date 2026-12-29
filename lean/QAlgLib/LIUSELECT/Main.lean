import QAlgLib.LIUSELECT.Decomp

/-!
# LIUSELECT, part 1: Lemma 11 and the statement (proof)

Liu26 Lemma 11 (pp. 17–18, App. C2): the rounded unitaries `Ṽ_x` of `Decomp.rounded` are realized
by the same steps for every `x`; the select circuit of `Core.core` applies them exactly given the
catalyst. All four circuits use the doubled step sequence `(s, s reversed)` (Liu26 p. 18: the
adjoint pairs use the angle lists `(θ_x, 0)` and `(0, −θ_x reversed)`):

* the branches `Ṽ_x`: table `(θ_x, 0)`;
* the inverse `Ṽ_x†`: table `(0, −θ_x reversed)`;
* the singly controlled version: the control bit is one more address bit, and the table of the
  branches with control `0` is all zero, which realizes the identity (Liu26 p. 18);
* branches that carry some `Ṽ_y†` in place of `Ṽ_x`: the table of each branch is chosen as above.

The cost: `2L₀ ≤ 6 · 2^κ` steps, so the select circuit has `O(d√(MB) + d²B)` T gates and ancillas
(`B ≥ κ + 2 ≥ 2`).
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The doubled step sequence: the steps, then the same steps in reverse order. -/
def dbl {κ L : ℕ} (sq : Fin L → Option (Fin κ)) : Fin (L + L) → Option (Fin κ) :=
  Fin.append sq (sq ∘ Fin.rev)

/-- The table of the branch `Ṽ`: `(θ, 0)`. -/
def plT {κ L : ℕ} (t : Fin L → Qubits κ → ℤ) : Fin (L + L) → Qubits κ → ℤ :=
  Fin.append t 0

/-- The table of the branch `Ṽ†`: `(0, −θ reversed)`. -/
def adT {κ L : ℕ} (t : Fin L → Qubits κ → ℤ) : Fin (L + L) → Qubits κ → ℤ :=
  Fin.append 0 (fun s => -t (Fin.rev s))

lemma realize_dbl_plT (B : ℕ) {κ L : ℕ} (sq : Fin L → Option (Fin κ)) (t : Fin L → Qubits κ → ℤ) :
    realize B (dbl sq) (plT t) = realize B sq t := by
  rw [dbl, plT, realize_append, realize_zero, Matrix.one_mul]

lemma realize_dbl_adT (B : ℕ) {κ L : ℕ} (sq : Fin L → Option (Fin κ)) (t : Fin L → Qubits κ → ℤ) :
    realize B (dbl sq) (adT t) = (realize B sq t)ᴴ := by
  rw [dbl, adT, realize_append, realize_zero, Matrix.mul_one, realize_rev_neg]

/-- **The cost bound**: with `L₀ ≤ 3 · 2^κ` steps, doubled, and `B ≥ 1`, the bound of `Core.core`
is at most `12 c₀ (d√(MB) + d²B)`, for an address of `μ` or `μ + 1` bits. -/
lemma cost_le (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (μ μ' κ B L0 : ℕ) (hμ : μ' ≤ μ + 1) (hB : 1 ≤ B)
    (hL0 : L0 ≤ 3 * 2 ^ κ) :
    c₀ * (Real.sqrt ((rr (L0 + L0) κ B : ℝ) * 2 ^ μ') + rr (L0 + L0) κ B) ≤
      12 * c₀ * bound11 μ κ B := by
  have hN : rr (L0 + L0) κ B ≤ 12 * (2 ^ κ) ^ 2 * B := by
    unfold rr
    calc (L0 + L0) * (2 ^ κ * (B + 1)) ≤ (6 * 2 ^ κ) * (2 ^ κ * (2 * B)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ = 12 * (2 ^ κ) ^ 2 * B := by ring
  have hrr : (rr (L0 + L0) κ B : ℝ) ≤ 12 * ((2 : ℝ) ^ κ) ^ 2 * B := by exact_mod_cast hN
  have h2 : (2 : ℝ) ^ μ' ≤ 2 * 2 ^ μ := by
    calc (2 : ℝ) ^ μ' ≤ 2 ^ (μ + 1) := pow_le_pow_right₀ (by norm_num) hμ
      _ = 2 * 2 ^ μ := by ring
  have hS : (0 : ℝ) ≤ 2 ^ μ * B := by positivity
  have hX : (0 : ℝ) ≤ 5 * ((2 : ℝ) ^ κ * Real.sqrt (2 ^ μ * B)) := by positivity
  have hsq : Real.sqrt ((rr (L0 + L0) κ B : ℝ) * 2 ^ μ') ≤
      5 * ((2 : ℝ) ^ κ * Real.sqrt (2 ^ μ * B)) := by
    calc Real.sqrt ((rr (L0 + L0) κ B : ℝ) * 2 ^ μ')
        ≤ Real.sqrt ((5 * ((2 : ℝ) ^ κ * Real.sqrt (2 ^ μ * B))) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have e : (5 * ((2 : ℝ) ^ κ * Real.sqrt (2 ^ μ * B))) ^ 2 =
              25 * ((2 : ℝ) ^ κ) ^ 2 * (2 ^ μ * B) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hS]
            ring
          rw [e]
          have hp : (0 : ℝ) ≤ ((2 : ℝ) ^ κ) ^ 2 * (2 ^ μ * B) := by positivity
          calc (rr (L0 + L0) κ B : ℝ) * 2 ^ μ' ≤ (12 * ((2 : ℝ) ^ κ) ^ 2 * B) * (2 * 2 ^ μ) :=
                mul_le_mul hrr h2 (by positivity) (by positivity)
            _ ≤ 25 * ((2 : ℝ) ^ κ) ^ 2 * (2 ^ μ * B) := by nlinarith
      _ = 5 * ((2 : ℝ) ^ κ * Real.sqrt (2 ^ μ * B)) := Real.sqrt_sq hX
  have ha : (0 : ℝ) ≤ (2 : ℝ) ^ κ * Real.sqrt (2 ^ μ * B) := by positivity
  have hb : (0 : ℝ) ≤ ((2 : ℝ) ^ κ) ^ 2 * B := by positivity
  unfold bound11
  calc c₀ * (Real.sqrt ((rr (L0 + L0) κ B : ℝ) * 2 ^ μ') + rr (L0 + L0) κ B)
      ≤ c₀ * (5 * ((2 : ℝ) ^ κ * Real.sqrt (2 ^ μ * B)) + 12 * ((2 : ℝ) ^ κ) ^ 2 * B) :=
        mul_le_mul_of_nonneg_left (add_le_add hsq hrr) hc₀
    _ ≤ 12 * c₀ * ((2 : ℝ) ^ κ * Real.sqrt ((2 : ℝ) ^ μ * B) + ((2 : ℝ) ^ κ) ^ 2 * B) := by
        nlinarith [mul_nonneg hc₀ ha, mul_nonneg hc₀ hb]

/-- **Liu26 Lemma 11** (proof of the frozen `Lemma11`). -/
theorem lemma11 : Lemma11 := by
  obtain ⟨c₀, hc₀, hcore⟩ := core
  refine ⟨12 * c₀, fun μ κ B hB V hV => ?_⟩
  obtain ⟨L0, sq, tab, hL1, hL3, herr⟩ := rounded κ B
  have hcost : ∀ μ', μ' ≤ μ + 1 → ∀ (T : Qubits μ' → Fin (L0 + L0) → Qubits κ → ℤ)
      (G : Qubits μ' → Op κ), (∀ x, realize B (dbl sq) (T x) = G x) →
      CostExact (12 * c₀) (bound11 μ κ B) μ' κ B G := by
    intro μ' hμ' T G hTG
    obtain ⟨w, C, hT, hA, hE⟩ := hcore μ' κ B (L0 + L0) (by omega) (dbl sq) T
    have hb := cost_le c₀ hc₀ μ μ' κ B L0 hμ' (by omega) hL3
    refine ⟨w, C, hT.trans hb, hA.trans hb, ?_⟩
    have e : (fun x => realize B (dbl sq) (T x)) = G := funext hTG
    rw [e] at hE
    exact hE
  refine ⟨fun x => realize B sq (tab (V x)), fun x => realize_mem B sq _,
    fun x => herr (V x) (hV x), ?_, ?_, ?_, ?_⟩
  · exact hcost μ (by omega) (fun x => plT (tab (V x))) _ (fun x => realize_dbl_plT B sq _)
  · exact hcost μ (by omega) (fun x => adT (tab (V x))) _ (fun x => realize_dbl_adT B sq _)
  · refine hcost (1 + μ) (by omega) (fun z => if z (Fin.castAdd μ 0) = 1 then
      plT (tab (V fun i => z (Fin.natAdd 1 i))) else 0) _ (fun z => ?_)
    simp only [ctrlBranch]
    split_ifs
    · exact realize_dbl_plT B sq _
    · exact realize_zero B _
  · intro s
    refine hcost μ (by omega) (fun x => Option.elim (s x) (plT (tab (V x)))
      fun y => adT (tab (V y))) _ (fun x => ?_)
    unfold mixBranch
    cases s x with
    | none => exact realize_dbl_plT B sq _
    | some y => exact realize_dbl_adT B sq _

/-- **The statement of part 1 of item `LIUSELECT`**: the catalyst (Liu26 Lemma 2 and the
catalyst product of p. 10) and Lemma 11. -/
theorem statement : Statement :=
  ⟨kickback, catalystProduct, lemma11⟩

end

end QAlgLib.LIUSELECT
