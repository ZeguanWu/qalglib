import QAlgLib.TANPROD.Monomials
import QAlgLib.TANPROD.Rot

/-!
# TANPROD: one factor `Ũ_i` (proof)

Tan25 (arXiv:2509.25702v1) pp. 8–9, Eq. (6) and step 3.

* `exists_coeff` (Eq. (6)): a Boolean function that depends only on the variables in `V` is a polynomial
  over `F₂` in these variables, `F(x) = ∑_{S ⊆ V} (∏_{p ∈ S} x_p) c_S`.
* `exists_factor` (step 3 for one `i`, with `q` the target qubit among the first `k`). On wires given by
  an injective map `w`: the first `k` data qubits, the part `g_{i,j,b}` of the register `|A⟩`, and clean
  ancillas.
  - (a) `X` on the ancilla of the monomial `1`, then one Toffoli gate for each monomial of degree at
    least `2` in the variables `x_p`, `p ≠ q` (the register `|B⟩`; monomials of degree `1` are read on
    the data qubits);
  - (b) one Toffoli gate for each `j` and each monomial: the bits `f_{i,j}(x)` of Eq. (6);
  - (c) `L` controlled-`H` and `L` controlled-`T` gates on the target qubit;
  - (d) the inverse of (a) and (b).

  At most `59 L 2^k` T gates.
-/

namespace QAlgLib.TANPROD

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

/-! ## Eq. (6) -/

/-- **A Boolean function of the variables in `V` is a polynomial over `F₂` in them.** -/
theorem exists_coeff {ι : Type*} [DecidableEq ι] (V : Finset ι) :
    ∀ F : (ι → Fin 2) → Fin 2, (∀ x x', (∀ i ∈ V, x i = x' i) → F x = F x') →
      ∃ c : Finset ι → Fin 2, ∀ x, F x = ∑ S ∈ V.powerset, (∏ p ∈ S, x p) * c S := by
  induction V using Finset.induction_on with
  | empty =>
    intro F hF
    refine ⟨fun _ => F 0, fun x => ?_⟩
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, one_mul]
    exact hF x 0 fun i hi => absurd hi (Finset.notMem_empty i)
  | insert a V ha ih =>
    intro F hF
    have h : ∀ b : Fin 2, ∀ x x' : ι → Fin 2, (∀ i ∈ V, x i = x' i) →
        F (Function.update x a b) = F (Function.update x' a b) := fun b x x' hx =>
      hF _ _ fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [Function.update_self, Function.update_self]
        · have hne : i ≠ a := fun e => ha (e ▸ hi)
          rw [Function.update_of_ne hne, Function.update_of_ne hne, hx i hi]
    obtain ⟨c₀, h₀⟩ := ih (fun x => F (Function.update x a 0)) (h 0)
    obtain ⟨c₁, h₁⟩ := ih (fun x => F (Function.update x a 1)) (h 1)
    -- `F(x) = F(x₀) + x_a (F(x₀) + F(x₁))`, where `x_a = 0` in `x₀` and `x_a = 1` in `x₁`
    refine ⟨fun S => if a ∈ S then c₀ (S.erase a) + c₁ (S.erase a) else c₀ S, fun x => ?_⟩
    rw [Finset.sum_powerset_insert ha]
    have e₀ : ∑ S ∈ V.powerset, (∏ p ∈ S, x p) *
        (if a ∈ S then c₀ (S.erase a) + c₁ (S.erase a) else c₀ S) =
          F (Function.update x a 0) := by
      refine (Finset.sum_congr rfl fun S hS => ?_).trans (h₀ x).symm
      rw [ite_eq_right fun h => ha (Finset.mem_powerset.1 hS h)]
    have e₁ : ∑ S ∈ V.powerset, (∏ p ∈ insert a S, x p) *
        (if a ∈ insert a S then c₀ ((insert a S).erase a) + c₁ ((insert a S).erase a)
          else c₀ (insert a S)) =
          x a * (F (Function.update x a 0) + F (Function.update x a 1)) := by
      have h₀' := h₀ x
      have h₁' := h₁ x
      rw [h₀', h₁', ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
      rw [ite_eq_left (Finset.mem_insert_self a S), Finset.erase_insert haS,
        Finset.prod_insert haS, ← mul_add, mul_assoc]
    rw [e₀, e₁]
    have hp : ∀ p q : Fin 2, p + (p + q) = q := by decide
    rcases BOOLORCL.fin2_cases (x a) with hx | hx
    · rw [hx, zero_mul, add_zero, ← hx, Function.update_eq_self]
    · rw [hx, one_mul, hp, ← hx, Function.update_eq_self]

/-! ## The wires -/

/-- The ancillas of step 3: the monomials (the register `|B⟩`), the bits `f_{i,j}`, and the ancilla of
the controlled-`T` gates. -/
abbrev FactorAnc (k L : ℕ) : Type := Finset (Fin k) ⊕ (Fin L × Fin 2) ⊕ Unit

/-- The wires of step 3: the first `k` data qubits, the bits `g_{i,j,b}` of the register `|A⟩`, and the
ancillas. -/
abbrev FactorWires (k L : ℕ) : Type :=
  Fin k ⊕ ((Fin L × Fin 2) × Finset (Fin k)) ⊕ FactorAnc k L

variable {k L N : ℕ}

/-- The wire of the monomial of `S`: a data qubit for one variable, an ancilla otherwise (for `S = ∅`,
the ancilla that holds `1`). -/
def bWire (w : FactorWires k L → Fin N) (S : Finset (Fin k)) : Fin N :=
  if h : ∃ p, S = {p} then w (.inl h.choose) else w (.inr (.inr (.inl S)))

lemma bWire_single (w : FactorWires k L → Fin N) (p : Fin k) : bWire w {p} = w (.inl p) := by
  have h : ∃ p', ({p} : Finset (Fin k)) = {p'} := ⟨p, rfl⟩
  rw [bWire, dite_eq_left h]
  congr 2
  exact (Finset.singleton_injective h.choose_spec).symm

lemma bWire_other (w : FactorWires k L → Fin N) {S : Finset (Fin k)} (h : ∀ p, S ≠ {p}) :
    bWire w S = w (.inr (.inr (.inl S))) := by
  rw [bWire, dite_eq_right]
  rintro ⟨p, hp⟩
  exact h p hp

lemma bWire_ne {w : FactorWires k L → Fin N} (hw : Function.Injective w) (S : Finset (Fin k))
    {v : FactorWires k L} (h1 : ∀ p, v ≠ .inl p) (h2 : v ≠ .inr (.inr (.inl S))) :
    bWire w S ≠ w v := by
  by_cases h : ∃ p, S = {p}
  · obtain ⟨p, rfl⟩ := h
    rw [bWire_single]
    exact hw.ne (h1 p).symm
  · rw [bWire_other w fun p e => h ⟨p, e⟩]
    exact hw.ne h2.symm

lemma bWire_injective {w : FactorWires k L → Fin N} (hw : Function.Injective w) :
    Function.Injective (bWire w) := by
  intro S T h
  by_cases hS : ∃ p, S = {p} <;> by_cases hT : ∃ p, T = {p}
  · obtain ⟨p, rfl⟩ := hS
    obtain ⟨q, rfl⟩ := hT
    rw [bWire_single, bWire_single] at h
    rw [Sum.inl.inj (hw h)]
  · obtain ⟨p, rfl⟩ := hS
    rw [bWire_single, bWire_other w fun q e => hT ⟨q, e⟩] at h
    exact absurd (hw h) (by simp)
  · obtain ⟨q, rfl⟩ := hT
    rw [bWire_single, bWire_other w fun q e => hS ⟨q, e⟩] at h
    exact absurd (hw h) (by simp)
  · rw [bWire_other w fun q e => hS ⟨q, e⟩, bWire_other w fun q e => hT ⟨q, e⟩] at h
    simpa using hw h

/-! ## Step 3 -/

/-- **Step 3 for one `i`**: a program with at most `59 L 2^k` T gates that applies to the target qubit
`q` the alternating word whose bits are `f_j = ∑_{S ∌ q} (∏_{p ∈ S} x_p) g_{j,S}`, with `x` read on the
data qubits and `g_{j,S}` on the register `|A⟩`, and that returns the ancillas to `|0⟩`. -/
theorem exists_factor (hL : 1 ≤ L) (q : Fin k) (w : FactorWires k L → Fin N)
    (hw : Function.Injective w) :
    ∃ C : Program N, tCount C ≤ 59 * (L * 2 ^ k) ∧
      ∀ y : Qubits N, (∀ a, y (w (.inr (.inr a))) = 0) →
        Rot C (w (.inl q)) y (altWord L fun j => ∑ S ∈ (Finset.univ.erase q).powerset,
          (∏ p ∈ S, y (w (.inl p))) * y (w (.inr (.inl (j, S))))) := by
  have ne : ∀ {u v}, u ≠ v → w u ≠ w v := fun h => hw.ne h
  -- the wires
  let t : Fin N := w (.inl q)
  let A : (Fin L × Fin 2) × Finset (Fin k) → Fin N := fun i => w (.inr (.inl i))
  let o : Fin N := w (.inr (.inr (.inl ∅)))
  let f : Fin L × Fin 2 → Fin N := fun j => w (.inr (.inr (.inr (.inl j))))
  let a₀ : Fin N := w (.inr (.inr (.inr (.inr ()))))
  let b : Finset (Fin k) → Fin N := bWire w
  have hb : Function.Injective b := bWire_injective hw
  have bA : ∀ S i, b S ≠ A i := fun S i => bWire_ne hw S (by simp) (by simp)
  have bf : ∀ S j, b S ≠ f j := fun S j => bWire_ne hw S (by simp) (by simp)
  have ba : ∀ S, b S ≠ a₀ := fun S => bWire_ne hw S (by simp) (by simp)
  have b1 : ∀ p, b {p} = w (.inl p) := bWire_single w
  -- (a) the monomials of degree at least 2 without `x_q`
  let F : Finset (Finset (Fin k)) := (Finset.univ.erase q).powerset.filter fun S => 2 ≤ S.card
  have hF : ∀ S ∈ F, 2 ≤ S.card := fun S hS => (Finset.mem_filter.1 hS).2
  have hFq : ∀ S ∈ F, q ∉ S := fun S hS h =>
    Finset.notMem_erase q _ (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1 h)
  have memF : ∀ {S : Finset (Fin k)}, q ∉ S → 2 ≤ S.card → S ∈ F := fun hq h2 =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun p hp =>
      Finset.mem_erase.2 ⟨fun e => hq (e ▸ hp), Finset.mem_univ p⟩, h2⟩
  have bbig : ∀ S ∈ F, b S = w (.inr (.inr (.inl S))) := fun S hS => bWire_other w fun p e => by
    have := hF S hS
    rw [e, Finset.card_singleton] at this
    omega
  obtain ⟨ws, hlen, hws⟩ := exists_toffolis (fun S T _ _ h => hb h) F hF
    fun S hS T hT h2 => memF (fun h => hFq S hS (hT h)) h2
  -- (b) the bits `f_j`
  let D : Program N := array fun i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S} =>
    ctToffoli (b i.2.1) (A (i.1, i.2.1)) (f i.1)
  let Cmp : Program N := ctX o ++ toffProg ws ++ D
  -- (c) the controlled gates, and (d) the inverse of (a) and (b)
  let Ctl : Program N := htProg t a₀ (List.ofFn fun l : Fin L => (f (l, 0), f (l, 1)))
  obtain ⟨Unc, hU1, hU2⟩ := exists_inverse Cmp
  refine ⟨Cmp ++ Ctl ++ Unc, ?_, fun y hy => ?_⟩
  · -- the count
    have hD : tCount D = L * 2 * Fintype.card {S : Finset (Fin k) // q ∉ S} * 7 := by
      rw [tCount_array _ 7 fun i => tCount_ctToffoli _ _ _]
      simp
    have h1 : tCount Cmp = F.card * 7 + L * 2 * Fintype.card {S : Finset (Fin k) // q ∉ S} * 7 := by
      rw [tCount_append, tCount_append, tCount_ctX, tCount_toffProg, hlen, hD, zero_add]
    have h2 : tCount Ctl = L * 17 := by rw [tCount_htProg, List.length_ofFn]
    have hF2 : F.card ≤ 2 ^ k := (Finset.card_le_univ F).trans (by simp)
    have hI2 : L * 2 * Fintype.card {S : Finset (Fin k) // q ∉ S} ≤ L * 2 * 2 ^ k :=
      Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
    have h3 : 2 ^ k ≤ L * 2 ^ k := Nat.le_mul_of_pos_left _ hL
    have h4 : L ≤ L * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
    have h5 : L * 2 * 2 ^ k = 2 * (L * 2 ^ k) := by ring
    rw [tCount_append, tCount_append, hU1, h1, h2]
    omega
  -- what (a) and (b) add to a register `z` with clean ancillas
  let pat : Qubits N → Qubits N := fun z => Pi.single o 1 + monSum b z F +
    ∑ i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S},
      Pi.single (f i.1) (mon b z i.2.1 * z (A (i.1, i.2.1)))
  have run : ∀ z : Qubits N, (∀ a, z (w (.inr (.inr a))) = 0) → Maps Cmp z (z + pat z) := by
    intro z hz
    set z₁ : Qubits N := z + Pi.single o 1 with hz₁
    have z₁1 : ∀ p, z₁ (b {p}) = z (b {p}) := fun p => by
      rw [hz₁, Pi.add_apply, b1, Pi.single_eq_of_ne (ne (by simp)), add_zero]
    have hmon : ∀ S, mon b z₁ S = mon b z S := fun S =>
      Finset.prod_congr rfl fun p _ => z₁1 p
    have hsum : monSum b z₁ F = monSum b z F :=
      Finset.sum_congr rfl fun S _ => by rw [hmon]
    have z₁F : ∀ S ∈ F, z₁ (b S) = 0 := fun S hS => by
      have hS0 : S ≠ ∅ := fun e => by
        have := hF S hS
        rw [e, Finset.card_empty] at this
        omega
      rw [hz₁, Pi.add_apply, bbig S hS, hz, Pi.single_eq_of_ne (ne (by simpa using hS0)), add_zero]
    have s1 : Maps (ctX o) z z₁ := maps_X o z
    have s2 : Maps (toffProg ws) z₁ (z₁ + monSum b z F) := by
      rw [← hsum, Maps, progOp_toffProg]
      exact hws z₁ z₁F
    set z₂ : Qubits N := z₁ + monSum b z F with hz₂
    -- the monomials without `x_q`, of every degree
    have z₂b : ∀ S, q ∉ S → z₂ (b S) = mon b z S := fun S hq => by
      by_cases h2 : 2 ≤ S.card
      · rw [hz₂, Pi.add_apply, z₁F S (memF hq h2), zero_add,
          monSum_apply_mem (fun S T _ _ h => hb h) z hF (memF hq h2)]
      · have hS0 : ∀ T ∈ F, b S ≠ b T := fun T hT e => h2 (hb e ▸ hF T hT)
        rw [hz₂, Pi.add_apply, monSum_apply_not z hS0, add_zero]
        rcases Finset.eq_empty_or_nonempty S with rfl | hne
        · have e : b ∅ = o := bWire_other w fun p => (Finset.singleton_ne_empty p).symm
          rw [e, hz₁, Pi.add_apply, Pi.single_eq_same, show z o = 0 from hz _, zero_add]
          rfl
        · have := Finset.card_pos.2 hne
          obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
          rw [z₁1, mon, Finset.prod_singleton]
    have z₂A : ∀ i, z₂ (A i) = z (A i) := fun i => by
      rw [hz₂, Pi.add_apply, monSum_apply_not z fun T _ => (bA T i).symm, hz₁, Pi.add_apply,
        Pi.single_eq_of_ne (ne (by simp)), add_zero, add_zero]
    have s3 := maps_toffArray (fun i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S} => b i.2.1)
      (fun i => A (i.1, i.2.1)) (fun i => f i.1) (fun i => bA _ _) (fun i j => bf _ _)
      (fun i j => ne (by simp)) z₂
    have e3 : ∑ i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S},
        (Pi.single (f i.1) (z₂ (b i.2.1) * z₂ (A (i.1, i.2.1))) : Qubits N) =
        ∑ i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S},
          Pi.single (f i.1) (mon b z i.2.1 * z (A (i.1, i.2.1))) :=
      Finset.sum_congr rfl fun i _ => by rw [z₂b _ i.2.2, z₂A]
    rw [e3] at s3
    have s := (s1.append s2).append s3
    have e : z₂ + ∑ i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S},
        (Pi.single (f i.1) (mon b z i.2.1 * z (A (i.1, i.2.1))) : Qubits N) = z + pat z := by
      rw [hz₂, hz₁, add_assoc, add_assoc, ← add_assoc (Pi.single o 1 : Qubits N)]
    rw [e] at s
    exact s
  -- it does not read the target qubit, and does not change it
  have hmon : ∀ (z : Qubits N) (c : Fin 2) (S : Finset (Fin k)), q ∉ S →
      mon b (Function.update z t c) S = mon b z S := fun z c S hq =>
    Finset.prod_congr rfl fun p hp => by
      rw [b1]
      exact Function.update_of_ne (ne fun e => hq (by rw [← Sum.inl.inj e]; exact hp)) _ _
  have hpat : ∀ (z : Qubits N) (c : Fin 2), pat (Function.update z t c) = pat z := fun z c => by
    have e1 : monSum b (Function.update z t c) F = monSum b z F :=
      Finset.sum_congr rfl fun S hS => by rw [hmon z c S (hFq S hS)]
    show _ + monSum b (Function.update z t c) F + _ = _ + monSum b z F + _
    rw [e1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmon z c _ i.2.2, Function.update_of_ne (ne (by simp))]
  have hpt : ∀ z, pat z t = 0 := fun z => by
    show (Pi.single o 1 + monSum b z F + ∑ i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S},
      Pi.single (f i.1) (mon b z i.2.1 * z (A (i.1, i.2.1))) : Qubits N) t = 0
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne (ne (by simp)),
      monSum_apply_not z fun S hS => by rw [bbig S hS]; exact ne (by simp), Finset.sum_apply,
      Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (ne (by simp)) _, add_zero, add_zero]
  have hc : ∀ c, Maps Cmp (Function.update y t c) (Function.update (y + pat y) t c) := fun c => by
    have h := run (Function.update y t c) fun a => by
      rw [Function.update_of_ne (ne (by simp))]
      exact hy a
    rw [hpat] at h
    have e : Function.update y t c + pat y = Function.update (y + pat y) t c := by
      funext v
      by_cases hv : v = t
      · subst hv
        rw [Pi.add_apply, Function.update_self, Function.update_self, hpt, add_zero]
      · rw [Pi.add_apply, Function.update_of_ne hv, Function.update_of_ne hv, Pi.add_apply]
    rwa [e] at h
  -- the bits `f_j` after (b)
  have ha : (y + pat y) a₀ = 0 := by
    show y a₀ + (Pi.single o 1 + monSum b y F + ∑ i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S},
      Pi.single (f i.1) (mon b y i.2.1 * y (A (i.1, i.2.1))) : Qubits N) a₀ = 0
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne (ne (by simp)),
      monSum_apply_not y fun S _ => (ba S).symm, Finset.sum_apply,
      Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (ne (by simp)) _, add_zero, add_zero,
      add_zero]
    exact hy _
  have hf : ∀ j, (y + pat y) (f j) = ∑ S ∈ (Finset.univ.erase q).powerset,
      (∏ p ∈ S, y (w (.inl p))) * y (w (.inr (.inl (j, S)))) := fun j => by
    show y (f j) + (Pi.single o 1 + monSum b y F +
      ∑ i : (Fin L × Fin 2) × {S : Finset (Fin k) // q ∉ S},
        Pi.single (f i.1) (mon b y i.2.1 * y (A (i.1, i.2.1))) : Qubits N) (f j) = _
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne (ne (by simp)),
      monSum_apply_not y fun S _ => (bf S j).symm, Finset.sum_apply, show y (f j) = 0 from hy _,
      zero_add, zero_add, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.sum_subtype (p := fun S : Finset (Fin k) => q ∉ S) _ fun S => by
        rw [Finset.mem_powerset]
        exact ⟨fun h hq => Finset.notMem_erase q _ (h hq), fun hq p hp =>
          Finset.mem_erase.2 ⟨fun e => hq (e ▸ hp), Finset.mem_univ p⟩⟩]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Pi.single_eq_same, mon]
      simp only [b1]
      rfl
    · intro j' _ hj
      exact Finset.sum_eq_zero fun S _ => Pi.single_eq_of_ne (ne (by simpa using hj.symm)) _
    · simp
  have h := remark42 hc hU2 (rot_htProg (ne (by simp)) f (fun j => ne (by simp))
    (fun j => ne (by simp)) (y + pat y) ha)
  simp only [hf] at h
  exact h

end

end QAlgLib.TANPROD
