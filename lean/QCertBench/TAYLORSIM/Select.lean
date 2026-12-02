import QCertBench.TAYLORSIM.Statement
import QCertBench.CIRCUIT.Basic
import QCertBench.CIRCUIT.Gates
import QCertBench.CIRCUIT.Circuits
import QCertBench.DENSITY.Basic
import QCertBench.LCUEXACT.Basic
import QCertBench.BLOCKENC.Basic
import QCertBench.AA.Basic
import QCertBench.UNCOMPUTE.Basic

/-!
# TAYLORSIM: the index register and `select(V)`, BCCKS15 (7) and p. 4

* `BlockDiag S V G`: `V|x⟩|y⟩ = |x⟩G_x|y⟩` for every index label `x ∈ S`; products (`BlockDiag.mul`), and the
  block of LCUEXACT's `(B† ⊗ I)V(B ⊗ I)` (`block_lcuOp_blockDiag`);
* the index register of one segment, `1 + (K + K⌈log₂ L⌉)` qubits: the rotation qubit, the unary register
  `u₁ … u_K` and the label registers `ℓ₁ … ℓ_K`, located through the equivalence `pe`; its labels split as
  `(r, u, ℓ)` (`mk`, `sum_labels`);
* the instructions: the controlled call of `select(H)` on `u_i`, `ℓ_i` and the system (`blockDiag_call`), and
  one-qubit diagonal gates (`blockDiag_diag`);
* `selProg`: the sign on the rotation qubit, then for `i = K, …, 1` the phase `(−i)^{u_i}` and the call, so that
  on `|r⟩|u⟩|ℓ⟩` it applies `(−1)^r (−iH_{ℓ₁})^{u₁}⋯(−iH_{ℓ_K})^{u_K}` (`blockDiag_selProg`), with `K` controlled
  calls (`calls_selProg`).
-/

namespace QCertBench.TAYLORSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-! ## Block-diagonal operators -/

section BlockDiag

variable {a n : ℕ}

/-- `V` acts on `|x⟩ ⊗ ·` as `G x`, for every index label `x` in `S`. -/
def BlockDiag (S : Qubits a → Prop) (V : Op (a + n)) (G : Qubits a → Op n) : Prop :=
  ∀ x x' y y', S x' → V (Fin.append x y) (Fin.append x' y') = if x = x' then G x' y y' else 0

lemma BlockDiag.mul {S : Qubits a → Prop} {V V' : Op (a + n)} {G G' : Qubits a → Op n}
    (h : BlockDiag S V G) (h' : BlockDiag S V' G') : BlockDiag S (V * V') (fun x => G x * G' x) := by
  intro x x' y y' hx'
  rw [mul_apply, DENSITY.sum_qubits_add, Finset.sum_eq_single x']
  · rw [Finset.sum_congr rfl fun y'' _ => by rw [h x x' y y'' hx', h' x' x' y'' y' hx', if_pos rfl]]
    by_cases hxx : x = x'
    · simp only [hxx, if_true, mul_apply]
    · simp only [hxx, if_false, zero_mul, Finset.sum_const_zero]
  · intro x'' _ hx''
    refine Finset.sum_eq_zero fun y'' _ => ?_
    rw [h' x'' x' y'' y' hx', if_neg hx'', mul_zero]
  · simp

lemma blockDiag_one (S : Qubits a → Prop) : BlockDiag (n := n) S 1 (fun _ => 1) := by
  intro x x' y y' _
  simp only [one_apply, DENSITY.append_inj]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]

lemma blockDiag_prod {S : Qubits a → Prop} {ι : Type*} (V : ι → Op (a + n)) (G : ι → Qubits a → Op n)
    (h : ∀ i, BlockDiag S (V i) (G i)) :
    ∀ l : List ι, BlockDiag S (l.map V).prod (fun x => (l.map fun i => G i x).prod)
  | [] => by simpa using blockDiag_one (n := n) S
  | i :: l => by simpa using (h i).mul (blockDiag_prod V G h l)

lemma blockDiag_congr {S : Qubits a → Prop} {V : Op (a + n)} {G G' : Qubits a → Op n}
    (h : BlockDiag S V G) (hG : ∀ x, S x → G x = G' x) : BlockDiag S V G' := by
  intro x x' y y' hx'
  rw [h x x' y y' hx', hG x' hx']

/-- `star z * w * z = ‖z‖² w`. -/
lemma star_mul_mul_self (z w : ℂ) : star z * w * z = ((‖z‖ ^ 2 : ℝ) : ℂ) * w := by
  have : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_comm (star z) w, mul_assoc, this, mul_comm]

/-- **The block of `(B† ⊗ I)V(B ⊗ I)`** for a block-diagonal `V`: `∑_x |⟨x|B|0⟩|² G_x`, when every label in
the support of `B|0⟩` is in `S`. -/
lemma block_lcuOp_blockDiag {S : Qubits a → Prop} {V : Op (a + n)} {G : Qubits a → Op n}
    (hV : BlockDiag S V G) (B : Op a) (hS : ∀ x, act B (ket 0) x ≠ 0 → S x) :
    BLOCKENC.block (LCUEXACT.lcuOp B V) =
      ∑ x, ((‖act B (ket 0) x‖ ^ 2 : ℝ) : ℂ) • G x := by
  rw [LCUEXACT.block_lcuOp]
  ext y y'
  rw [LCUEXACT.ancIn_conj_apply, Matrix.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hv : act B (ket 0) x' = 0
  · simp [hv]
  · rw [Finset.sum_eq_single x']
    · rw [hV x' x' y y' (hS x' hv), if_pos rfl, star_mul_mul_self]
    · intro x _ hx
      rw [hV x x' y y' (hS x' hv), if_neg hx]
      ring
    · simp

end BlockDiag

/-! ## The index register of a segment -/

section Layout

variable (K d n : ℕ)

/-- The slots of the index register: the rotation qubit, the unary qubits `u_i`, the label wires `(i, j)`. -/
abbrev Slot : Type := Fin 1 ⊕ (Fin K ⊕ Fin K × Fin d)

/-- The number of index qubits, `1 + (K + K d)`. -/
abbrev anc : ℕ := 1 + (K + K * d)

/-- The position of each slot. -/
def pe : Slot K d ≃ Fin (anc K d) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- The position of each wire of a segment: index slots, then the system. -/
def we : Slot K d ⊕ Fin n ≃ Fin (anc K d + n) :=
  (Equiv.sumCongr (pe K d) (Equiv.refl _)).trans finSumFinEquiv

variable {K d n}

lemma append_we_inl (x : Qubits (anc K d)) (y : Qubits n) (s : Slot K d) :
    Fin.append x y (we K d n (Sum.inl s)) = x (pe K d s) := by
  simp [we]

lemma append_we_inr (x : Qubits (anc K d)) (y : Qubits n) (j : Fin n) :
    Fin.append x y (we K d n (Sum.inr j)) = y j := by
  simp [we]

/-- The rotation bit of an index label. -/
def rb (x : Qubits (anc K d)) : Fin 2 :=
  x (pe K d (Sum.inl 0))

/-- The unary bits. -/
def ub (x : Qubits (anc K d)) (i : Fin K) : Fin 2 :=
  x (pe K d (Sum.inr (Sum.inl i)))

/-- The label registers. -/
def lb (x : Qubits (anc K d)) (i : Fin K) : Qubits d :=
  fun j => x (pe K d (Sum.inr (Sum.inr (i, j))))

/-- The index label with rotation bit `r`, unary bits `u` and labels `ℓ`. -/
def mk (r : Fin 2) (u : Fin K → Fin 2) (ℓ : Fin K → Qubits d) : Qubits (anc K d) := fun p =>
  match (pe K d).symm p with
  | Sum.inl _ => r
  | Sum.inr (Sum.inl i) => u i
  | Sum.inr (Sum.inr q) => ℓ q.1 q.2

@[simp] lemma rb_mk (r : Fin 2) (u : Fin K → Fin 2) (ℓ : Fin K → Qubits d) : rb (mk r u ℓ) = r := by
  simp [rb, mk]

@[simp] lemma ub_mk (r : Fin 2) (u : Fin K → Fin 2) (ℓ : Fin K → Qubits d) : ub (mk r u ℓ) = u := by
  funext i
  simp [ub, mk]

@[simp] lemma lb_mk (r : Fin 2) (u : Fin K → Fin 2) (ℓ : Fin K → Qubits d) : lb (mk r u ℓ) = ℓ := by
  funext i j
  simp [lb, mk]

lemma mk_rb (x : Qubits (anc K d)) : mk (rb x) (ub x) (lb x) = x := by
  funext p
  obtain ⟨s, rfl⟩ := (pe K d).surjective p
  simp only [mk, Equiv.symm_apply_apply]
  rcases s with s | s | ⟨i, j⟩
  · rw [Fin.fin_one_eq_zero s]
    rfl
  · rfl
  · rfl

/-- Index labels are triples `(r, u, ℓ)`. -/
def labEquiv : Qubits (anc K d) ≃ Fin 2 × (Fin K → Fin 2) × (Fin K → Qubits d) where
  toFun x := (rb x, ub x, lb x)
  invFun p := mk p.1 p.2.1 p.2.2
  left_inv := mk_rb
  right_inv p := by simp

lemma sum_labels {M : Type*} [AddCommMonoid M] (F : Qubits (anc K d) → M) :
    ∑ x, F x = ∑ r, ∑ u, ∑ ℓ, F (mk r u ℓ) := by
  rw [← (labEquiv (K := K) (d := d)).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

end Layout

/-! ## Wires -/

section Wires

variable {K d n : ℕ}

/-- The slots of the call `i`: `u_i`, the label register `ℓ_i`, the system. -/
def callSlot (i : Fin K) : Fin (1 + (d + n)) → Slot K d ⊕ Fin n :=
  Fin.append (fun _ => Sum.inl (Sum.inr (Sum.inl i)))
    (Fin.append (fun j => Sum.inl (Sum.inr (Sum.inr (i, j)))) Sum.inr)

/-- A left inverse of `callSlot i`. -/
def callBack : Slot K d ⊕ Fin n → Fin (1 + (d + n))
  | Sum.inr j => Fin.natAdd 1 (Fin.natAdd d j)
  | Sum.inl (Sum.inr (Sum.inr q)) => Fin.natAdd 1 (Fin.castAdd n q.2)
  | Sum.inl _ => Fin.castAdd (d + n) 0

lemma callBack_callSlot (i : Fin K) (k : Fin (1 + (d + n))) : callBack (callSlot i k) = k := by
  induction k using Fin.addCases with
  | left k =>
    simp only [callSlot, Fin.append_left, callBack]
    rw [Fin.fin_one_eq_zero k]
  | right k =>
    induction k using Fin.addCases with
    | left j => simp [callSlot, callBack]
    | right j => simp [callSlot, callBack]

lemma callSlot_cases (i : Fin K) (k : Fin (1 + (d + n))) :
    callSlot i k = Sum.inl (Sum.inr (Sum.inl i)) ∨
      (∃ j, callSlot i k = Sum.inl (Sum.inr (Sum.inr (i, j)))) ∨ ∃ j, callSlot i k = Sum.inr j := by
  induction k using Fin.addCases with
  | left k => exact Or.inl (by simp [callSlot])
  | right k =>
    induction k using Fin.addCases with
    | left j => exact Or.inr (Or.inl ⟨j, by simp [callSlot]⟩)
    | right j => exact Or.inr (Or.inr ⟨j, by simp [callSlot]⟩)

/-- The wires of the call `i`: control `u_i`, then `ℓ_i`, then the system. -/
def wCall (i : Fin K) : Fin (1 + (d + n)) ↪ Fin (anc K d + n) :=
  ⟨we K d n ∘ callSlot i, (we K d n).injective.comp
    (Function.LeftInverse.injective (callBack_callSlot i))⟩

lemma wCall_apply (i : Fin K) (k : Fin (1 + (d + n))) : wCall i k = we K d n (callSlot i k) :=
  rfl

/-- The single wire of the slot `s`. -/
def wOne (s : Slot K d) : Fin 1 ↪ Fin (anc K d + n) :=
  ⟨fun _ => we K d n (Sum.inl s), fun a b _ => Subsingleton.elim a b⟩

lemma not_mem_call {i : Fin K} {s : Slot K d} (h1 : s ≠ Sum.inr (Sum.inl i))
    (h2 : ∀ j, s ≠ Sum.inr (Sum.inr (i, j))) (k : Fin (1 + (d + n))) :
    wCall i k ≠ we K d n (Sum.inl s) := by
  intro hk
  have h := (we K d n).injective hk
  rcases callSlot_cases i k with h' | ⟨j, h'⟩ | ⟨j, h'⟩ <;> rw [h'] at h
  · exact h1 (Sum.inl.inj h).symm
  · exact h2 j (Sum.inl.inj h).symm
  · exact Sum.inr_ne_inl h

lemma agree_call_self (i : Fin K) (x : Qubits (anc K d)) (y y' : Qubits n) :
    Agree (wCall i) (Fin.append x y) (Fin.append x y') := by
  intro q hq
  obtain ⟨t, rfl⟩ := (we K d n).surjective q
  rcases t with s | j
  · rw [append_we_inl, append_we_inl]
  · exact absurd (by simp [wCall_apply, callSlot]) (hq (Fin.natAdd 1 (Fin.natAdd d j)))

lemma eq_of_agree_call {i : Fin K} {x x' : Qubits (anc K d)} {y y' : Qubits n}
    (h : Agree (wCall i) (Fin.append x y) (Fin.append x' y')) (hu : ub x i = ub x' i)
    (hl : lb x i = lb x' i) : x = x' := by
  funext p
  obtain ⟨s, rfl⟩ := (pe K d).surjective p
  by_cases hs1 : s = Sum.inr (Sum.inl i)
  · subst hs1
    exact hu
  by_cases hs2 : ∃ j, s = Sum.inr (Sum.inr (i, j))
  · obtain ⟨j, rfl⟩ := hs2
    exact congrFun hl j
  push_neg at hs2
  have := h (we K d n (Sum.inl s)) (not_mem_call hs1 hs2)
  rwa [append_we_inl, append_we_inl] at this

lemma comp_wCall (i : Fin K) (x : Qubits (anc K d)) (y : Qubits n) :
    (Fin.append x y) ∘ (wCall i) = Fin.append ![ub x i] (Fin.append (lb x i) y) := by
  funext k
  simp only [Function.comp_apply, wCall_apply]
  induction k using Fin.addCases with
  | left k =>
    rw [Fin.fin_one_eq_zero k]
    simp [callSlot, append_we_inl, ub]
  | right k =>
    induction k using Fin.addCases with
    | left j => simp [callSlot, append_we_inl, lb]
    | right j => simp [callSlot, append_we_inr]

lemma comp_wOne (s : Slot K d) (x : Qubits (anc K d)) (y : Qubits n) :
    (Fin.append x y) ∘ (wOne s) = ![x (pe K d s)] := by
  funext k
  rw [Fin.fin_one_eq_zero k]
  show Fin.append x y (we K d n (Sum.inl s)) = ![x (pe K d s)] 0
  rw [append_we_inl]
  rfl

lemma agree_one {s : Slot K d} {x x' : Qubits (anc K d)} {y y' : Qubits n}
    (h : Agree (wOne s) (Fin.append x y) (Fin.append x' y')) (hs : x (pe K d s) = x' (pe K d s)) :
    x = x' ∧ y = y' := by
  have hout : ∀ t, t ≠ Sum.inl s → Fin.append x y (we K d n t) = Fin.append x' y' (we K d n t) := by
    intro t ht
    refine h _ fun k hk => ht ?_
    exact ((we K d n).injective hk).symm
  refine ⟨funext fun p => ?_, funext fun j => ?_⟩
  · obtain ⟨u, rfl⟩ := (pe K d).surjective p
    by_cases hu : u = s
    · subst hu
      exact hs
    · have := hout (Sum.inl u) (fun h' => hu (Sum.inl.inj h'))
      rwa [append_we_inl, append_we_inl] at this
  · have := hout (Sum.inr j) Sum.inr_ne_inl
    rwa [append_we_inr, append_we_inr] at this

end Wires

/-! ## The instructions as block-diagonal operators -/

section Instr

variable {K d n L : ℕ}

/-- What `select(H)` applies on the label `ℓ`: `H_ℓ` for `ℓ < L`, and `𝟙` otherwise. -/
def hsel (Hs : Fin L → Op n) (ℓ : Qubits d) : Op n :=
  if h : toNat ℓ < L then Hs ⟨toNat ℓ, h⟩ else 1

/-- Every label register holds a label `< L`. -/
def Valid (L : ℕ) (x : Qubits (anc K d)) : Prop :=
  ∀ i, toNat (lb x i) < L

lemma entry_eq_act {k : ℕ} (U : Op k) (z z' : Qubits k) : U z z' = (act U (ket z')) z := by
  rw [act_ket]

/-- The entries of a controlled operator. -/
lemma controlled_entry {k : ℕ} (U : Op k) (c c' : Fin 2) (w w' : Qubits k) :
    controlled U (Fin.append ![c] w) (Fin.append ![c'] w') = if c = c' then (U ^ (c' : ℕ)) w w' else 0 := by
  rw [entry_eq_act (controlled U), ← tensor_ket, act_controlled_tensor, LCUEXACT.tensor_append, ket_apply,
    ← entry_eq_act (U ^ (c' : ℕ))]
  by_cases h : c = c'
  · subst h
    simp
  · have h' : (![c] : Qubits 1) ≠ ![c'] := fun e => h (by simpa using congrFun e 0)
    simp [h, h']

/-- The entries of `select(H)` on a valid label. -/
lemma selectH_entry {Hs : Fin L → Op n} {O : Op (d + n)} (hO : IsSelectH Hs O) (ℓ ℓ' : Qubits d)
    (hℓ' : toNat ℓ' < L) (y y' : Qubits n) :
    O (Fin.append ℓ y) (Fin.append ℓ' y') = if ℓ = ℓ' then hsel Hs ℓ' y y' else 0 := by
  rw [entry_eq_act O, ← tensor_ket, hO.2 ℓ' hℓ' (ket y'), LCUEXACT.tensor_append, ket_apply,
    ← entry_eq_act (Hs ⟨toNat ℓ', hℓ'⟩), hsel, dif_pos hℓ']
  by_cases h : ℓ = ℓ' <;> simp [h]

lemma selectH_pow_entry {Hs : Fin L → Op n} {O : Op (d + n)} (hO : IsSelectH Hs O) (c : Fin 2)
    (ℓ ℓ' : Qubits d) (hℓ' : toNat ℓ' < L) (y y' : Qubits n) :
    (O ^ (c : ℕ)) (Fin.append ℓ y) (Fin.append ℓ' y') =
      if ℓ = ℓ' then (hsel Hs ℓ' ^ (c : ℕ)) y y' else 0 := by
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, pow_zero, one_apply, DENSITY.append_inj]
    by_cases h : ℓ = ℓ' <;> by_cases hy : y = y' <;> simp [h, hy]
  · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, pow_one]
    exact selectH_entry hO ℓ ℓ' hℓ' y y'

/-- **The controlled call `i`**: on valid labels it applies `H_{ℓ_i}^{u_i}`. -/
lemma blockDiag_call {Hs : Fin L → Op n} {O : Op (d + n)} (hO : IsSelectH Hs O) (i : Fin K) :
    BlockDiag (Valid L) (embed (wCall i) (controlled O))
      (fun x => hsel Hs (lb x i) ^ (ub x i : ℕ)) := by
  intro x x' y y' hx'
  rw [embed_apply]
  by_cases hxx : x = x'
  · subst hxx
    rw [if_pos (agree_call_self i x y y'), if_pos rfl, comp_wCall, comp_wCall, controlled_entry, if_pos rfl,
      selectH_pow_entry hO _ _ _ (hx' i), if_pos rfl]
  · rw [if_neg hxx]
    split_ifs with hag
    · rw [comp_wCall, comp_wCall, controlled_entry]
      split_ifs with hu
      · rw [selectH_pow_entry hO _ _ _ (hx' i)]
        split_ifs with hl
        · exact absurd (eq_of_agree_call hag hu hl) hxx
        · rfl
      · rfl
    · rfl

/-- **A one-qubit diagonal gate on the slot `s`.** -/
lemma blockDiag_diag (s : Slot K d) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ c c', c ≠ c' → A c c' = 0) :
    BlockDiag (n := n) (fun _ => True) (embed (wOne s) (op1 A))
      (fun x => A (x (pe K d s)) (x (pe K d s)) • (1 : Op n)) := by
  intro x x' y y' _
  simp only [embed_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
  by_cases hag : Agree (wOne s) (Fin.append x y) (Fin.append x' y')
  · rw [if_pos hag, comp_wOne, comp_wOne, op1_apply]
    by_cases hs : x (pe K d s) = x' (pe K d s)
    · obtain ⟨rfl, rfl⟩ := agree_one hag hs
      simp
    · rw [hA _ _ hs]
      have hxx : x ≠ x' := fun h => hs (by rw [h])
      simp [hxx]
  · rw [if_neg hag]
    by_cases hxx : x = x'
    · subst hxx
      have hy : y ≠ y' := fun h => hag (by subst h; exact Agree.refl _ _)
      simp [hy]
    · simp [hxx]

lemma phaseMat_offdiag (φ : ℝ) : ∀ c c' : Fin 2, c ≠ c' → phaseMat φ c c' = 0 := by
  intro c c' h
  fin_cases c <;> fin_cases c' <;> simp_all [phaseMat]

end Instr

/-! ## The program `select(V)` -/

section Program

variable {K d n L : ℕ}

/-- Programs of a segment, calling `select(H)` on `d + n` qubits. -/
abbrev Prog (d n N : ℕ) : Type :=
  Program Box (size d n) access N

/-- The controlled call `i`. -/
def callInstr (i : Fin K) : Instr (QSym Box (size d n) access) (anc K d + n) :=
  ⟨Sum.inr ⟨.selH, BoxSym.ctrl rfl⟩, wCall i⟩

/-- The phase gate `R_φ` on the slot `s`. -/
def phaseInstr (s : Slot K d) (φ : ℝ) : Instr (QSym Box (size d n) access) (anc K d + n) :=
  ⟨Sum.inl (Gate.phase φ), wOne s⟩

/-- One step of `select(V)`: the phase `(−i)^{u_i}`, then the controlled call `i`. -/
def stepProg (i : Fin K) : Prog d n (anc K d + n) :=
  [phaseInstr (Sum.inr (Sum.inl i)) (-(Real.pi / 2)), callInstr i]

/-- **`select(V)`** with the sign on the rotation qubit: `R_π` on the rotation qubit, then the steps
`K, …, 1`. -/
def selProg (K d n : ℕ) : Prog d n (anc K d + n) :=
  phaseInstr (Sum.inl 0) Real.pi :: (List.ofFn fun i : Fin K => stepProg (n := n) i).reverse.flatten

lemma eval_reverse_flatten {N : ℕ} (U : ∀ i, Op (size d n i)) :
    ∀ l : List (Prog d n N), Program.eval U l.reverse.flatten = (l.map (Program.eval U)).prod
  | [] => rfl
  | P :: l => by
    rw [List.reverse_cons, List.flatten_append, AA.Program.eval_append, eval_reverse_flatten U l]
    simp [List.flatten]

lemma calls_reverse_flatten {N : ℕ} (i : Box) (c : Call) :
    ∀ l : List (Prog d n N), Program.calls i c l.reverse.flatten = (l.map (Program.calls i c)).sum
  | [] => rfl
  | P :: l => by
    rw [List.reverse_cons, List.flatten_append, UNCOMPUTE.calls_append, calls_reverse_flatten i c l]
    simp [List.flatten, add_comm]

lemma queries_reverse_flatten {N : ℕ} :
    ∀ l : List (Prog d n N), Program.queries l.reverse.flatten = (l.map Program.queries).sum
  | [] => rfl
  | P :: l => by
    rw [List.reverse_cons, List.flatten_append, UNCOMPUTE.queries_append, queries_reverse_flatten l]
    simp [List.flatten, add_comm]

/-- The phase of a step: `(−i)^u`. -/
def pc (c : Fin 2) : ℂ :=
  phaseMat (-(Real.pi / 2)) c c

/-- What one step applies on a valid label: `H_ℓ^u (−i)^u`. -/
def stepOp (Hs : Fin L → Op n) (c : Fin 2) (ℓ : Qubits d) : Op n :=
  hsel Hs ℓ ^ (c : ℕ) * (pc c • 1)

/-- The sign `(−1)^r` of the rotation qubit. -/
def sgn (r : Fin 2) : ℂ :=
  phaseMat Real.pi r r

lemma eval_stepProg {Hs : Fin L → Op n} {O : Op (d + n)} (i : Fin K) :
    Program.eval (boxes O) (stepProg (n := n) i) =
      embed (wCall i) (controlled O) * embed (wOne (Sum.inr (Sum.inl i))) (op1 (phaseMat (-(Real.pi / 2)))) := by
  show (1 : Op (anc K d + n)) * _ * _ = _
  rw [Matrix.one_mul]
  rfl

lemma blockDiag_stepProg {Hs : Fin L → Op n} {O : Op (d + n)} (hO : IsSelectH Hs O) (i : Fin K) :
    BlockDiag (Valid L) (Program.eval (boxes O) (stepProg (n := n) i))
      (fun x => stepOp Hs (ub x i) (lb x i)) := by
  rw [eval_stepProg (Hs := Hs)]
  have h2 : BlockDiag (Valid L)
      (embed (wOne (n := n) (K := K) (d := d) (Sum.inr (Sum.inl i))) (op1 (phaseMat (-(Real.pi / 2)))))
      (fun x => pc (ub x i) • (1 : Op n)) := by
    have := blockDiag_diag (n := n) (K := K) (d := d) (Sum.inr (Sum.inl i)) (phaseMat (-(Real.pi / 2)))
      (phaseMat_offdiag _)
    intro x x' y y' _
    exact this x x' y y' trivial
  exact (blockDiag_call hO i).mul h2

/-- **`select(V)`**: on `|r⟩|u⟩|ℓ⟩` with valid labels it applies
`(−1)^r ∏_i H_{ℓ_i}^{u_i}(−i)^{u_i}`, `i = 1` leftmost. -/
theorem blockDiag_selProg {Hs : Fin L → Op n} {O : Op (d + n)} (hO : IsSelectH Hs O) :
    BlockDiag (Valid L) (Program.eval (boxes O) (selProg K d n))
      (fun x => (List.ofFn fun i : Fin K => stepOp Hs (ub x i) (lb x i)).prod * (sgn (rb x) • 1)) := by
  have h1 := blockDiag_prod (S := Valid L) (fun i : Fin K => Program.eval (boxes O) (stepProg (n := n) i))
    (fun i x => stepOp Hs (ub x i) (lb x i)) (fun i => blockDiag_stepProg hO i) (List.ofFn id)
  have h2 : BlockDiag (Valid L)
      (embed (wOne (n := n) (K := K) (d := d) (Sum.inl (0 : Fin 1))) (op1 (phaseMat Real.pi)))
      (fun x => sgn (rb x) • (1 : Op n)) := by
    have := blockDiag_diag (n := n) (K := K) (d := d) (Sum.inl 0) (phaseMat Real.pi) (phaseMat_offdiag _)
    intro x x' y y' _
    exact this x x' y y' trivial
  have h3 := h1.mul h2
  have he : Program.eval (boxes O) (selProg K d n) =
      ((List.ofFn id).map fun i : Fin K => Program.eval (boxes O) (stepProg (n := n) i)).prod *
        embed (wOne (n := n) (K := K) (d := d) (Sum.inl (0 : Fin 1))) (op1 (phaseMat Real.pi)) := by
    rw [selProg, AA.Program.eval_cons, eval_reverse_flatten, List.map_ofFn, List.map_ofFn]
    rfl
  rw [he]
  refine blockDiag_congr h3 fun x _ => ?_
  simp [List.map_ofFn]

lemma calls_stepProg (i : Fin K) (c : Call) :
    Program.calls Box.selH c (stepProg (n := n) (d := d) i) = if c = .ctrl then 1 else 0 := by
  cases c <;> rfl

lemma calls_selProg (c : Call) :
    Program.calls Box.selH c (selProg K d n) = if c = .ctrl then K else 0 := by
  rw [selProg, show Program.calls Box.selH c (phaseInstr (n := n) (K := K) (d := d) (Sum.inl 0) Real.pi ::
      (List.ofFn fun i : Fin K => stepProg (n := n) i).reverse.flatten) =
      Program.calls Box.selH c (List.ofFn fun i : Fin K => stepProg (n := n) i).reverse.flatten from rfl,
    calls_reverse_flatten, List.map_ofFn]
  simp only [Function.comp_def, calls_stepProg, List.sum_ofFn]
  split_ifs <;> simp

lemma queries_selProg : Program.queries (selProg K d n) = K := by
  rw [selProg, show Program.queries (phaseInstr (n := n) (K := K) (d := d) (Sum.inl 0) Real.pi ::
      (List.ofFn fun i : Fin K => stepProg (n := n) i).reverse.flatten) =
      Program.queries (List.ofFn fun i : Fin K => stepProg (n := n) i).reverse.flatten from rfl,
    queries_reverse_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.sum_ofFn]
  have : ∀ i : Fin K, Program.queries (stepProg (n := n) (d := d) i) = 1 := fun i => rfl
  simp [this]

end Program

end

end QCertBench.TAYLORSIM
