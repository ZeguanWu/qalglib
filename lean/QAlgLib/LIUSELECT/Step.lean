import QAlgLib.LIUSELECT.Adder
import QAlgLib.LIUSELECT.Lookup

/-!
# LIUSELECT, part 1: one step of the select circuit (proof)

Liu26 p. 18 applies each rounded rotation by phase kickback: the rotation's integer, loaded from
the table, is added to the catalyst register, conditioned on the target. This module builds one
such step on the four registers of `Frame`.

* The work register (`Wk`) holds the loaded table (one bit per step, target basis state and
  digit), the lookup's ancillas, a one-hot copy of the target, the indicator's ancillas, the
  addend and the carries. `content tb I A` is its content: table bits `tb`, one-hot register
  `I`, addend `A`, and zeros elsewhere.
* **A diagonal step** (`diagProg`) computes the one-hot copy of the target (item `BOOLORCL`'s
  indicator circuit), selects the step's table entry for that target into the addend with
  Toffoli gates, adds the addend to the catalyst modulo `2^{B+1}` (`addProg`), and uncomputes
  the addend and the one-hot copy. On the branch `y` it adds `T s y` to the catalyst
  (`maps_diagProg`), so it acts on the target as `diag(e^{2πi T(s, y)/2^{B+1}})`
  (`acts_diagProg`).
* **A conjugated step** (`conjProg`) puts `S†` and `H` before and `H` and `S` after a diagonal
  step on one target wire (`acts_conjProg`).

The table stores, for each step and each target basis state, the integer that the step adds; the
source stores the angles and conditions the additions on the target qubit. This representation
choice is recorded in `ITEM.md`.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

/-! ## Lists of Toffoli gates -/

/-- **A list of Toffoli gates whose targets are never controls** XORs the products of the
controls into the targets. -/
lemma actsBy_toffList {N : ℕ} : ∀ l : List (Fin N × Fin N × Fin N),
    (∀ p ∈ l, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) →
    (∀ p ∈ l, ∀ q ∈ l, q.2.2 ≠ p.1 ∧ q.2.2 ≠ p.2.1) →
    ActsBy (l.flatMap fun p => ctToffoli p.1 p.2.1 p.2.2)
      (fun u => u + (l.map fun p => (Pi.single p.2.2 (u p.1 * u p.2.1) : Qubits N)).sum)
  | [], _, _ => actsBy_nil.congr fun u => by simp
  | p :: l, hd, ht => by
    have hp := hd p List.mem_cons_self
    have ih := actsBy_toffList l (fun q hq => hd q (List.mem_cons_of_mem _ hq))
      (fun q hq r hr => ht q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))
    rw [List.flatMap_cons]
    refine ((actsBy_ctToffoli hp.1 hp.2.1 hp.2.2).append ih).congr fun u => ?_
    have e : (l.map fun q => (Pi.single q.2.2
        (Function.update u p.2.2 (u p.2.2 + u p.1 * u p.2.1) q.1 *
          Function.update u p.2.2 (u p.2.2 + u p.1 * u p.2.1) q.2.1) : Qubits N)) =
        l.map fun q => (Pi.single q.2.2 (u q.1 * u q.2.1) : Qubits N) := by
      refine List.map_congr_left fun q hq => ?_
      have h1 := ht q (List.mem_cons_of_mem _ hq) p List.mem_cons_self
      rw [Function.update_of_ne h1.1.symm, Function.update_of_ne h1.2.symm]
    rw [e, update_eq_add_single, List.map_cons, List.sum_cons, add_assoc]

lemma tCount_flatMap_toff {N : ℕ} : ∀ l : List (Fin N × Fin N × Fin N),
    tCount (l.flatMap fun p => ctToffoli p.1 p.2.1 p.2.2) = l.length * 7
  | [] => by simp [tCount_nil]
  | p :: l => by
    rw [List.flatMap_cons, tCount_append, tCount_ctToffoli, tCount_flatMap_toff l,
      List.length_cons]
    ring

lemma fun_add_self {α : Type*} (f : α → Fin 2) : f + f = 0 := by
  funext a
  have : ∀ b : Fin 2, b + b = 0 := by decide
  exact this _

/-! ## Digits -/

lemma regVal_comp_rev {n : ℕ} (k : Qubits n) : ADDERS.regVal (k ∘ Fin.rev) = toNat k := by
  unfold ADDERS.regVal CIRCUIT.toNat
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.val_rev]
  have := i.isLt
  congr 2
  omega

/-- **The digits of `a mod 2^{B+1}`**, the least significant first. -/
def dig (B : ℕ) (a : ℤ) : Fin (B + 1) → Fin 2 :=
  natLab (B + 1) (a % 2 ^ (B + 1)).toNat ∘ Fin.rev

lemma regVal_dig (B : ℕ) (a : ℤ) : (ADDERS.regVal (dig B a) : ℤ) = a % 2 ^ (B + 1) := by
  rw [dig, regVal_comp_rev, toNat_natLab]
  have h0 : 0 ≤ a % 2 ^ (B + 1) := Int.emod_nonneg _ (by positivity)
  have e : ((a % 2 ^ (B + 1)).toNat : ℤ) = a % 2 ^ (B + 1) := Int.toNat_of_nonneg h0
  rw [Int.natCast_mod, e, Nat.cast_pow, Nat.cast_ofNat, Int.emod_emod_of_dvd _ dvd_rfl]

/-! ## The wires of the four registers -/

section Wires

variable (μ κ w B : ℕ)

/-- Address wire `i`. -/
def aw (i : Fin μ) : Fin (((μ + κ) + w) + (B + 1)) :=
  Fin.castAdd (B + 1) (Fin.castAdd w (Fin.castAdd κ i))

/-- Target wire `i`. -/
def tw (i : Fin κ) : Fin (((μ + κ) + w) + (B + 1)) :=
  Fin.castAdd (B + 1) (Fin.castAdd w (Fin.natAdd μ i))

/-- Work wire `j`. -/
def kw (j : Fin w) : Fin (((μ + κ) + w) + (B + 1)) :=
  Fin.castAdd (B + 1) (Fin.natAdd (μ + κ) j)

/-- Catalyst wire `i` (the most significant digit first). -/
def cw (i : Fin (B + 1)) : Fin (((μ + κ) + w) + (B + 1)) :=
  Fin.natAdd ((μ + κ) + w) i

variable {μ κ w B}

@[simp] lemma val_aw (i : Fin μ) : (aw μ κ w B i : ℕ) = i := rfl
@[simp] lemma val_tw (i : Fin κ) : (tw μ κ w B i : ℕ) = μ + i := rfl
@[simp] lemma val_kw (j : Fin w) : (kw μ κ w B j : ℕ) = μ + κ + j := rfl
@[simp] lemma val_cw (i : Fin (B + 1)) : (cw μ κ w B i : ℕ) = μ + κ + w + i := rfl

@[simp] lemma aw_ne_tw (i : Fin μ) (j : Fin κ) : aw μ κ w B i ≠ tw μ κ w B j := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma tw_ne_aw (i : Fin μ) (j : Fin κ) : tw μ κ w B j ≠ aw μ κ w B i := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma aw_ne_kw (i : Fin μ) (j : Fin w) : aw μ κ w B i ≠ kw μ κ w B j := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma kw_ne_aw (i : Fin μ) (j : Fin w) : kw μ κ w B j ≠ aw μ κ w B i := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma aw_ne_cw (i : Fin μ) (j : Fin (B + 1)) : aw μ κ w B i ≠ cw μ κ w B j := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma cw_ne_aw (i : Fin μ) (j : Fin (B + 1)) : cw μ κ w B j ≠ aw μ κ w B i := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma tw_ne_kw (i : Fin κ) (j : Fin w) : tw μ κ w B i ≠ kw μ κ w B j := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma kw_ne_tw (i : Fin κ) (j : Fin w) : kw μ κ w B j ≠ tw μ κ w B i := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma tw_ne_cw (i : Fin κ) (j : Fin (B + 1)) : tw μ κ w B i ≠ cw μ κ w B j := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma cw_ne_tw (i : Fin κ) (j : Fin (B + 1)) : cw μ κ w B j ≠ tw μ κ w B i := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma kw_ne_cw (i : Fin w) (j : Fin (B + 1)) : kw μ κ w B i ≠ cw μ κ w B j := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega
@[simp] lemma cw_ne_kw (i : Fin w) (j : Fin (B + 1)) : cw μ κ w B j ≠ kw μ κ w B i := fun h => by
  have := congrArg Fin.val h; have := i.isLt; simp at *; omega

@[simp] lemma aw_inj {i i' : Fin μ} : aw μ κ w B i = aw μ κ w B i' ↔ i = i' :=
  ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩
@[simp] lemma tw_inj {i i' : Fin κ} : tw μ κ w B i = tw μ κ w B i' ↔ i = i' :=
  ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩
@[simp] lemma kw_inj {i i' : Fin w} : kw μ κ w B i = kw μ κ w B i' ↔ i = i' :=
  ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩
@[simp] lemma cw_inj {i i' : Fin (B + 1)} : cw μ κ w B i = cw μ κ w B i' ↔ i = i' :=
  ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩

variable (x : Qubits μ) (y : Qubits κ) (z : Qubits w) (k : Qubits (B + 1))

@[simp] lemma lab_aw (i : Fin μ) : lab x y z k (aw μ κ w B i) = x i := by simp [lab, aw]
@[simp] lemma lab_tw (i : Fin κ) : lab x y z k (tw μ κ w B i) = y i := by simp [lab, tw]
@[simp] lemma lab_kw (j : Fin w) : lab x y z k (kw μ κ w B j) = z j := by simp [lab, kw]
@[simp] lemma lab_cw (i : Fin (B + 1)) : lab x y z k (cw μ κ w B i) = k i := by simp [lab, cw]

lemma wire_cases (v : Fin (((μ + κ) + w) + (B + 1))) :
    (∃ i, v = aw μ κ w B i) ∨ (∃ i, v = tw μ κ w B i) ∨ (∃ j, v = kw μ κ w B j) ∨
      ∃ i, v = cw μ κ w B i := by
  induction v using Fin.addCases with
  | left v =>
    induction v using Fin.addCases with
    | left v =>
      induction v using Fin.addCases with
      | left i => exact Or.inl ⟨i, rfl⟩
      | right i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | right j => exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  | right i => exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))

/-- The target register's embedding is `tw`. -/
lemma tgtEmb_apply (i : Fin κ) : tgtEmb μ κ w B i = tw μ κ w B i := rfl

end Wires

/-! ## The work register -/

/-- **The work register** (Liu26 p. 18): the loaded table (one bit per step, target basis state
and digit of the addend), the lookup's ancillas, a one-hot copy of the target, the indicator's
ancillas, the addend and the carries. -/
abbrev Wk (L κ B : ℕ) (AL AI : Type) : Type :=
  (Fin L × Qubits κ × Fin (B + 1)) ⊕ AL ⊕ Qubits κ ⊕ AI ⊕ Fin (B + 1) ⊕ Fin B

section Work

variable {L κ B : ℕ} {AL AI : Type}

/-- The table bit of step `s`, target basis state `y'` and digit `b`. -/
abbrev tabK (p : Fin L × Qubits κ × Fin (B + 1)) : Wk L κ B AL AI := Sum.inl p
/-- A lookup ancilla. -/
abbrev lancK (a : AL) : Wk L κ B AL AI := Sum.inr (Sum.inl a)
/-- The one-hot register's qubit for the target basis state `y'`. -/
abbrev indK (y' : Qubits κ) : Wk L κ B AL AI := Sum.inr (Sum.inr (Sum.inl y'))
/-- An indicator ancilla. -/
abbrev iancK (a : AI) : Wk L κ B AL AI := Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))
/-- Digit `b` of the addend. -/
abbrev addK (b : Fin (B + 1)) : Wk L κ B AL AI :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))
/-- Carry `j`. -/
abbrev carK (j : Fin B) : Wk L κ B AL AI := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))

/-- **The work content**: table bits `tb`, one-hot register `I`, addend `A`, and zeros on the
ancillas and the carries. -/
def content (tb : Fin L × Qubits κ × Fin (B + 1) → Fin 2) (I : Qubits κ → Fin 2)
    (A : Fin (B + 1) → Fin 2) : Wk L κ B AL AI → Fin 2
  | Sum.inl p => tb p
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl y')) => I y'
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))) => A b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 0

lemma content_zero :
    content (AL := AL) (AI := AI) (0 : Fin L × Qubits κ × Fin (B + 1) → Fin 2) 0 0 = 0 := by
  funext a
  rcases a with p | a | y' | a | b | j <;> rfl

/-- **The table bits** of the integers `T s y'`: digit `b` of `T s y' mod 2^{B+1}`. -/
def tbits (T : Fin L → Qubits κ → ℤ) : Fin L × Qubits κ × Fin (B + 1) → Fin 2 :=
  fun p => dig B (T p.1 p.2.1) p.2.2

variable [Fintype AL] [Fintype AI]

/-- The number of work qubits. -/
abbrev wd (L κ B : ℕ) (AL AI : Type) [Fintype AL] [Fintype AI] : ℕ :=
  Fintype.card (Wk L κ B AL AI)

open Classical in
/-- An enumeration of the work qubits. -/
def eW : Wk L κ B AL AI ≃ Fin (wd L κ B AL AI) :=
  Fintype.equivFin _

/-- The work content `D` as a label of the work register. -/
def zc (D : Wk L κ B AL AI → Fin 2) : Qubits (wd L κ B AL AI) :=
  D ∘ eW.symm

@[simp] lemma zc_eW (D : Wk L κ B AL AI → Fin 2) (a : Wk L κ B AL AI) : zc D (eW a) = D a := by
  simp [zc]

lemma zc_zero : zc (0 : Wk L κ B AL AI → Fin 2) = 0 := rfl

/-- The wire of the work qubit `a`. -/
def ww (μ : ℕ) (a : Wk L κ B AL AI) : Fin (((μ + κ) + wd L κ B AL AI) + (B + 1)) :=
  kw μ κ _ B (eW a)

@[simp] lemma ww_inj (μ : ℕ) {a a' : Wk L κ B AL AI} : ww μ a = ww μ a' ↔ a = a' := by
  simp [ww]

variable {μ : ℕ} (x : Qubits μ) (y : Qubits κ) (k : Qubits (B + 1))

@[simp] lemma lab_ww (D : Wk L κ B AL AI → Fin 2) (a : Wk L κ B AL AI) :
    lab x y (zc D) k (ww μ a) = D a := by
  simp [ww]

/-! ## Changes of the work content -/

lemma lab_add_ind (tb : Fin L × Qubits κ × Fin (B + 1) → Fin 2) (I : Qubits κ → Fin 2)
    (A : Fin (B + 1) → Fin 2) (y' : Qubits κ) :
    lab x y (zc (content (AL := AL) (AI := AI) tb I A)) k + Pi.single (ww μ (indK y')) 1 =
      lab x y (zc (content tb (I + Pi.single y' 1) A)) k := by
  funext v
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
  · simp [ww]
  · simp [ww]
  · obtain ⟨a, rfl⟩ := eW.surjective j
    rcases a with p | a | y'' | a | b | j <;> simp [ww, content, Pi.single_apply]
  · simp [ww]

lemma lab_add_add (tb : Fin L × Qubits κ × Fin (B + 1) → Fin 2) (I : Qubits κ → Fin 2)
    (A : Fin (B + 1) → Fin 2) (c : Qubits κ × Fin (B + 1) → Fin 2) :
    lab x y (zc (content (AL := AL) (AI := AI) tb I A)) k +
        ∑ p : Qubits κ × Fin (B + 1), Pi.single (ww μ (addK p.2)) (c p) =
      lab x y (zc (content tb I (A + fun b => ∑ y', c (y', b)))) k := by
  funext v
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
  · simp [ww, Finset.sum_apply]
  · simp [ww, Finset.sum_apply]
  · obtain ⟨a, rfl⟩ := eW.surjective j
    rcases a with p | a | y'' | a | b | j <;>
      simp [ww, content, Finset.sum_apply, Pi.single_apply, Fintype.sum_prod_type]
  · simp [ww, Finset.sum_apply]

lemma lab_add_tab (tb : Fin L × Qubits κ × Fin (B + 1) → Fin 2) (I : Qubits κ → Fin 2)
    (A : Fin (B + 1) → Fin 2) (g : Fin L × Qubits κ × Fin (B + 1) → Fin 2) :
    lab x y (zc (content (AL := AL) (AI := AI) tb I A)) k +
        ∑ p, Pi.single (ww μ (tabK p)) (g p) =
      lab x y (zc (content (tb + g) I A)) k := by
  funext v
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
  · simp [ww, Finset.sum_apply]
  · simp [ww, Finset.sum_apply]
  · obtain ⟨a, rfl⟩ := eW.surjective j
    rcases a with p | a | y'' | a | b | j <;>
      simp [ww, content, Finset.sum_apply, Pi.single_apply]
  · simp [ww, Finset.sum_apply]

/-! ## The selection -/

/-- **The selection for step `s`** (Liu26 p. 18, "selection O(dB) Toffolis"): a Toffoli gate
with controls `ind(y')` and `tab(s, y', b)` and target `add(b)`, for each `y'` and `b`. -/
def selProg (μ : ℕ) (s : Fin L) : Program (((μ + κ) + wd L κ B AL AI) + (B + 1)) :=
  ((Finset.univ : Finset (Qubits κ × Fin (B + 1))).toList.map fun p =>
    (ww (AL := AL) (AI := AI) μ (indK p.1), ww μ (tabK (s, p.1, p.2)), ww μ (addK p.2))).flatMap
    fun q => ctToffoli q.1 q.2.1 q.2.2

lemma tCount_selProg (μ : ℕ) (s : Fin L) :
    tCount (selProg (κ := κ) (AL := AL) (AI := AI) (B := B) μ s) = 2 ^ κ * (B + 1) * 7 := by
  rw [selProg, tCount_flatMap_toff, List.length_map, Finset.length_toList, Finset.card_univ]
  simp [Fintype.card_prod]

lemma maps_selProg (s : Fin L) (tb : Fin L × Qubits κ × Fin (B + 1) → Fin 2)
    (I : Qubits κ → Fin 2) (A : Fin (B + 1) → Fin 2) :
    Maps (selProg (AL := AL) (AI := AI) μ s) (lab x y (zc (content tb I A)) k)
      (lab x y (zc (content tb I (A + fun b => ∑ y', I y' * tb (s, y', b)))) k) := by
  have h := actsBy_toffList ((Finset.univ : Finset (Qubits κ × Fin (B + 1))).toList.map fun p =>
    (ww (AL := AL) (AI := AI) μ (indK p.1), ww μ (tabK (s, p.1, p.2)), ww μ (addK p.2)))
    (by
      intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
      simp)
    (by
      intro q hq q' hq'
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
      obtain ⟨p', _, rfl⟩ := List.mem_map.1 hq'
      simp)
    (lab x y (zc (content tb I A)) k)
  rw [Maps, selProg, h]
  beta_reduce
  rw [List.map_map, Finset.sum_map_toList,
    ← lab_add_add x y k tb I A (fun p => I p.1 * tb (s, p.1, p.2))]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [content]

/-! ## The modular adder -/

/-- **The step's modular adder**: the addend into the catalyst register (whose least significant
digit is its last wire). -/
def addP (μ : ℕ) : Program (((μ + κ) + wd L κ B AL AI) + (B + 1)) :=
  addProg (fun b => ww (AL := AL) (AI := AI) μ (addK b)) (fun i => cw μ κ _ B (Fin.rev i))
    (fun j => ww μ (carK j))

lemma tCount_addP_le (μ : ℕ) : tCount (addP (L := L) (κ := κ) (B := B) (AL := AL) (AI := AI) μ) ≤
    56 * B :=
  tCount_addProg_le _ _ _

lemma maps_addP (tb : Fin L × Qubits κ × Fin (B + 1) → Fin 2) (I : Qubits κ → Fin 2) (a : ℤ) :
    Maps (addP (AL := AL) (AI := AI) μ) (lab x y (zc (content tb I (dig B a))) k)
      (lab x y (zc (content tb I (dig B a))) (addLab B a k)) := by
  obtain ⟨u', hm, hoff, hval⟩ := maps_addProg (fun b => ww (AL := AL) (AI := AI) μ (addK b))
    (fun i => cw μ κ _ B (Fin.rev i)) (fun j => ww μ (carK j))
    (fun b b' h => by simpa using h) (fun i i' h => by simpa using h)
    (fun j j' h => by simpa using h)
    (fun i j => by simp [ww]) (fun i j => by simp) (fun i j => by simp [ww])
    (lab x y (zc (content tb I (dig B a))) k) (fun j => by simp [content])
  have hk : (fun i => u' (cw μ κ _ B i)) = addLab B a k := by
    apply toNat_injective
    have h1 : ADDERS.regVal (u' ∘ fun i => cw μ κ _ B (Fin.rev i)) =
        toNat (fun i => u' (cw μ κ _ B i)) := regVal_comp_rev (fun i => u' (cw μ κ _ B i))
    have h2 : (lab x y (zc (content (AL := AL) (AI := AI) tb I (dig B a))) k ∘
        fun b => ww μ (addK b)) = dig B a := by
      funext b
      simp [content]
    have h3 : (lab x y (zc (content (AL := AL) (AI := AI) tb I (dig B a))) k ∘
        fun i => cw μ κ _ B (Fin.rev i)) = k ∘ Fin.rev := by
      funext i
      simp
    rw [h1, h2, h3, regVal_comp_rev] at hval
    have e1 : (toNat (fun i => u' (cw μ κ _ B i)) : ℤ) = ((toNat k : ℤ) + a) % 2 ^ (B + 1) := by
      rw [hval, Int.natCast_mod, Nat.cast_add, regVal_dig, Nat.cast_pow, Nat.cast_ofNat,
        Int.emod_add_emod, add_comm]
    exact_mod_cast e1.trans (toNat_addLab B a k).symm
  have hu' : u' = lab x y (zc (content tb I (dig B a))) (addLab B a k) := by
    funext v
    rcases wire_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩
    · rw [hoff _ fun i' => by simp]
      simp
    · rw [hoff _ fun i' => by simp]
      simp
    · rw [hoff _ fun i' => by simp]
      simp
    · rw [lab_cw]
      exact congrFun hk i
  rw [hu'] at hm
  exact hm

/-! ## The diagonal step -/

/-- **`CI` is the indicator circuit** on the target and the one-hot register (item `BOOLORCL`'s
`IndicatorCircuit` on these wires): with clean ancillas it flips the one-hot qubit of the
target's basis state. -/
def IndOK (μ : ℕ) (CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1))) : Prop :=
  ∀ u : Qubits (((μ + κ) + wd L κ B AL AI) + (B + 1)), (∀ a : AI, u (ww μ (iancK a)) = 0) →
    Maps CI u (u + Pi.single (ww μ (indK fun i => u (tw μ κ _ B i))) 1)

/-- **The diagonal step `s`**: indicator, selection, modular addition, selection, indicator. -/
def diagProg (μ : ℕ) (CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1))) (s : Fin L) :
    Program (((μ + κ) + wd L κ B AL AI) + (B + 1)) :=
  CI ++ selProg μ s ++ addP μ ++ selProg μ s ++ CI

lemma tCount_diagProg_le (μ : ℕ) (CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1)))
    (s : Fin L) :
    tCount (diagProg μ CI s) ≤ 2 * tCount CI + 2 * (2 ^ κ * (B + 1) * 7) + 56 * B := by
  have h := tCount_addP_le (L := L) (κ := κ) (B := B) (AL := AL) (AI := AI) μ
  simp only [diagProg, tCount_append, tCount_selProg]
  omega

/-- **On the branch `y`, the diagonal step `s` adds `T s y` to the catalyst** and returns the
work register. -/
theorem maps_diagProg {CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1))} (hCI : IndOK μ CI)
    (T : Fin L → Qubits κ → ℤ) (s : Fin L) :
    Maps (diagProg μ CI s) (lab x y (zc (content (tbits T) 0 0)) k)
      (lab x y (zc (content (tbits T) 0 0)) (addLab B (T s y) k)) := by
  have hind : ∀ (I : Qubits κ → Fin 2) (A : Fin (B + 1) → Fin 2) (k' : Qubits (B + 1)),
      Maps CI (lab x y (zc (content (tbits T) I A)) k')
        (lab x y (zc (content (tbits T) (I + Pi.single y 1) A)) k') := by
    intro I A k'
    have hy : (fun i => lab x y (zc (content (AL := AL) (AI := AI) (tbits T) I A)) k'
        (tw μ κ _ B i)) = y := by
      funext i
      simp
    have h := hCI (lab x y (zc (content (tbits T) I A)) k') (fun a => by simp [content])
    rw [hy, lab_add_ind] at h
    exact h
  have hsel : ∀ (A : Fin (B + 1) → Fin 2) (k' : Qubits (B + 1)),
      Maps (selProg (AL := AL) (AI := AI) μ s)
        (lab x y (zc (content (tbits T) (Pi.single y 1) A)) k')
        (lab x y (zc (content (tbits T) (Pi.single y 1) (A + dig B (T s y)))) k') := by
    intro A k'
    have h := maps_selProg (AL := AL) (AI := AI) x y k' s (tbits T) (Pi.single y 1) A
    have e : (fun b : Fin (B + 1) =>
        ∑ y' : Qubits κ, (Pi.single y 1 : Qubits κ → Fin 2) y' * tbits T (s, y', b)) =
        dig B (T s y) := by
      funext b
      simp [tbits, Pi.single_apply]
    rw [e] at h
    exact h
  have h1 := hind 0 0 k
  rw [zero_add] at h1
  have h2 := hsel 0 k
  rw [zero_add] at h2
  have h3 := maps_addP (AL := AL) (AI := AI) x y k (tbits T) (Pi.single y 1) (T s y)
  have h4 := hsel (dig B (T s y)) (addLab B (T s y) k)
  rw [fun_add_self] at h4
  have h5 := hind (Pi.single y 1) 0 (addLab B (T s y) k)
  rw [fun_add_self] at h5
  exact (((h1.append h2).append h3).append h4).append h5

/-- **The diagonal step acts on the target as `diag(e^{2πi T(s, y)/2^{B+1}})`**, given the
loaded table and the catalyst. -/
theorem acts_diagProg {CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1))} (hCI : IndOK μ CI)
    (T : Fin L → Qubits κ → ℤ) (s : Fin L) :
    Acts (diagProg μ CI s) x (zc (content (tbits T) 0 0))
      (Matrix.diagonal fun y => phz B (T s y)) :=
  fun ψ => act_big_phase _ x _ (T s) (fun y k => maps_diagProg x y k hCI T s) ψ

/-! ## The conjugated step -/

/-- `S†` then `H` on target wire `t`: the circuit before a conjugated step. -/
def preC {κ : ℕ} (t : Fin κ) : Program κ := ctSdg t ++ ct1 .H t

/-- `H` then `S` on target wire `t`: the circuit after a conjugated step. -/
def postC {κ : ℕ} (t : Fin κ) : Program κ := ct1 .H t ++ ct1 .S t

lemma tCount_preC {κ : ℕ} (t : Fin κ) : tCount (preC t) = 0 := by
  simp [preC, ctSdg, tCount_append, tCount_ct1, isT]

lemma tCount_postC {κ : ℕ} (t : Fin κ) : tCount (postC t) = 0 := by
  simp [postC, tCount_append, tCount_ct1, isT]

/-- **The conjugated step `s` on target wire `t`.** -/
def conjProg (μ : ℕ) (CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1))) (t : Fin κ)
    (s : Fin L) : Program (((μ + κ) + wd L κ B AL AI) + (B + 1)) :=
  Circuit.mapWires (tgtEmb μ κ _ B) (preC t) ++ diagProg μ CI s ++
    Circuit.mapWires (tgtEmb μ κ _ B) (postC t)

theorem acts_conjProg {CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1))} (hCI : IndOK μ CI)
    (T : Fin L → Qubits κ → ℤ) (t : Fin κ) (s : Fin L) :
    Acts (conjProg μ CI t s) x (zc (content (tbits T) 0 0))
      (progOp (postC t) * (Matrix.diagonal (fun y => phz B (T s y)) * progOp (preC t))) :=
  ((acts_tgt (preC t) x _).append (acts_diagProg x hCI T s)).append (acts_tgt (postC t) x _)

/-! ## Steps -/

/-- **The operator of a step**: `diag(e^{2πi a(y)/2^{B+1}})` (`o = none`), or that diagonal
conjugated by `S H` on target wire `t` (`o = some t`). -/
def stepOp (B : ℕ) {κ : ℕ} : Option (Fin κ) → (Qubits κ → ℤ) → Op κ
  | none, a => Matrix.diagonal fun y => phz B (a y)
  | some t, a => progOp (postC t) * (Matrix.diagonal (fun y => phz B (a y)) * progOp (preC t))

/-- **The program of a step.** -/
def stepProg (μ : ℕ) (CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1))) :
    Option (Fin κ) → Fin L → Program (((μ + κ) + wd L κ B AL AI) + (B + 1))
  | none, s => diagProg μ CI s
  | some t, s => conjProg μ CI t s

theorem acts_stepProg {CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1))} (hCI : IndOK μ CI)
    (T : Fin L → Qubits κ → ℤ) (o : Option (Fin κ)) (s : Fin L) :
    Acts (stepProg μ CI o s) x (zc (content (tbits T) 0 0)) (stepOp B o (T s)) := by
  cases o with
  | none => exact acts_diagProg x hCI T s
  | some t => exact acts_conjProg x hCI T t s

lemma tCount_stepProg_le (μ : ℕ) (CI : Program (((μ + κ) + wd L κ B AL AI) + (B + 1)))
    (o : Option (Fin κ)) (s : Fin L) :
    tCount (stepProg μ CI o s) ≤ 2 * tCount CI + 2 * (2 ^ κ * (B + 1) * 7) + 56 * B := by
  cases o with
  | none => exact tCount_diagProg_le μ CI s
  | some t =>
    simp only [stepProg, conjProg, tCount_append, tCount_mapWires, tCount_preC, tCount_postC,
      zero_add, add_zero]
    exact tCount_diagProg_le μ CI s

end Work

end

end QAlgLib.LIUSELECT
