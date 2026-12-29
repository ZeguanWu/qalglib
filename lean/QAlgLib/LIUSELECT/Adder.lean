import QAlgLib.LIUSELECT.Frame
import QAlgLib.ADDERS.Ripple
import QAlgLib.BOOLORCL.Indicator

/-!
# LIUSELECT, part 1: the modular adder (proof)

Liu26 p. 18 adds integers modulo `2^{B+1}` to the catalyst register with "`O(B)`" gates, citing
[45] (Cuccaro et al.). The item uses item `ADDERS`'s ripple-carry adder (Vedral–Barenco–Ekert),
which adds a `B`-digit number into a `(B + 1)`-digit register modulo `2^{B+1}` with at most `8B`
gates `X`, `CNOT` and Toffoli and clean carries, and one more `CNOT` for the top digit of the
addend. The claim used is the same: exact addition modulo `2^{B+1}` with `O(B)` gates.

Item `ADDERS`'s circuits are over `CIRCUIT`'s gate symbols; `transl` writes each `X`, `CNOT` and
Toffoli instruction as a Clifford+T program (`ctX`, `ctCNOT`, `ctToffoli` of item `CTMODEL`), with
the same action on basis states (`act_transl`) and at most `7` T gates each.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

/-! ## From `X`, `CNOT` and Toffoli instructions to Clifford+T programs -/

/-- A Clifford+T program for an instruction of arity `1`, `2` or `3` (read as `X`, `CNOT` or
Toffoli; item `ARITH`'s gate set), and the empty program otherwise. -/
def instrProg {M : ℕ} : Instr Gate M → Program M
  | @Instr.mk _ _ 1 _ w => ctX (w 0)
  | @Instr.mk _ _ 2 _ w => ctCNOT (w 0) (w 1)
  | @Instr.mk _ _ 3 _ w => ctToffoli (w 0) (w 1) (w 2)
  | _ => []

lemma tCount_instrProg_le {M : ℕ} (i : Instr Gate M) : tCount (instrProg i) ≤ 7 := by
  rcases i with ⟨g, w⟩
  rename_i k
  match k, g, w with
  | 0, _, _ => simp [instrProg, tCount_nil]
  | 1, _, w => simp [instrProg, tCount_ctX]
  | 2, _, w => simp [instrProg, tCount_ctCNOT]
  | 3, _, w => simp [instrProg, tCount_ctToffoli]
  | k + 4, _, _ => simp [instrProg, tCount_nil]

lemma fin2_sub_eq_add (v : Fin 2) : 1 - v = v + 1 := by
  fin_cases v <;> decide

lemma act_instrProg {M : ℕ} (i : Instr Gate M) (hi : ARITH.InGateSet i) (y : Qubits M) :
    ∃ y', act (progOp (instrProg i)) (ket y) = ket y' ∧
      act (i.eval fun _ s => s.mat) (ket y) = ket y' := by
  rcases i with ⟨g, w⟩
  rename_i k
  rcases hi with h | h | h
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq hg
    have hw : w = AA.wire (w 0) := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    refine ⟨y + Pi.single (w 0) 1, maps_X (w 0) y, ?_⟩
    have e := ARITH.act_xC (w 0) y
    rw [ARITH.xC, Circuit.eval_cons, Circuit.eval_nil, one_mul, ← hw, fin2_sub_eq_add,
      update_eq_add_single] at e
    exact e
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq hg
    have h01 : w 0 ≠ w 1 := fun e => by simpa using w.injective e
    have hp : instrProg (⟨Gate.CNOT, w⟩ : Instr Gate M) = ctCNOT (w 0) (w 1) := rfl
    refine ⟨y + Pi.single (w 1) (y (w 0)), by rw [hp]; exact maps_CNOT h01 y, ?_⟩
    have hw : (⟨![w 0, w 1], ARITH.injective_vec2 h01⟩ : Fin 2 ↪ Fin M) = w := by
      ext i
      fin_cases i <;> rfl
    have e := ARITH.act_cnotC h01 y
    simp only [ARITH.cnotC, h01, ↓reduceDIte] at e
    rw [Circuit.eval_cons, Circuit.eval_nil, one_mul, hw, update_eq_add_single] at e
    exact e
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq hg
    have h01 : w 0 ≠ w 1 := fun e => by simpa using w.injective e
    have h02 : w 0 ≠ w 2 := fun e => by simpa using w.injective e
    have h12 : w 1 ≠ w 2 := fun e => by simpa using w.injective e
    refine ⟨Function.update y (w 2) (y (w 2) + y (w 0) * y (w 1)),
      actsBy_ctToffoli h01 h02 h12 y, ?_⟩
    have hw : (⟨![w 0, w 1, w 2], ARITH.injective_vec3 h01 h02 h12⟩ : Fin 3 ↪ Fin M) = w := by
      ext i
      fin_cases i <;> rfl
    have e := ARITH.act_toffC h01 h02 h12 y
    simp only [ARITH.toffC, ne_eq, h01, h02, h12, not_false_eq_true, and_self,
      ↓reduceDIte] at e
    rw [Circuit.eval_cons, Circuit.eval_nil, one_mul, hw] at e
    exact e

/-- The Clifford+T program of a circuit of `X`, `CNOT` and Toffoli instructions. -/
def transl {M : ℕ} (C : Circuit Gate M) : Program M :=
  C.flatMap instrProg

lemma act_transl {M : ℕ} : ∀ C : Circuit Gate M, (∀ i ∈ C, ARITH.InGateSet i) →
    ∀ y : Qubits M, act (progOp (transl C)) (ket y) = act (Circuit.eval (fun _ s => s.mat) C) (ket y)
  | [], _, y => by
    rw [transl, List.flatMap_nil, progOp_nil, Circuit.eval_nil]
  | i :: C, h, y => by
    obtain ⟨y', h1, h2⟩ := act_instrProg i (h i List.mem_cons_self) y
    have ih := act_transl C (fun j hj => h j (List.mem_cons_of_mem i hj)) y'
    rw [transl, List.flatMap_cons, progOp_append, act_mul_apply'', h1, ← transl, ih,
      Circuit.eval_cons, act_mul_apply'', h2]

lemma tCount_transl_le {M : ℕ} : ∀ C : Circuit Gate M, tCount (transl C) ≤ 7 * C.length
  | [] => by simp [transl, tCount_nil]
  | i :: C => by
    have ih := tCount_transl_le C
    have hi := tCount_instrProg_le i
    rw [transl, List.flatMap_cons, tCount_append, ← transl, List.length_cons]
    omega

/-! ## Adding modulo `2^{B+1}` -/

/-- Flipping the top digit by `t` adds `t · 2^B` modulo `2^{B+1}`. -/
lemma regVal_add_single_last {B : ℕ} (f : Fin (B + 1) → Fin 2) (t : Fin 2) :
    ADDERS.regVal (f + Pi.single (Fin.last B) t) =
      (ADDERS.regVal f + (t : ℕ) * 2 ^ B) % 2 ^ (B + 1) := by
  have hlo : (f + Pi.single (Fin.last B) t) ∘ Fin.castSucc = f ∘ Fin.castSucc := by
    funext i
    simp [(Fin.castSucc_lt_last i).ne]
  rw [ADDERS.regVal_castSucc, ADDERS.regVal_castSucc f, hlo]
  have hl := ADDERS.regVal_lt (f ∘ Fin.castSucc)
  rw [Pi.add_apply, Pi.single_eq_same, Fin.val_add]
  generalize ADDERS.regVal (f ∘ Fin.castSucc) = lo at hl ⊢
  generalize ((f (Fin.last B) : Fin 2) : ℕ) = a
  generalize ((t : Fin 2) : ℕ) = b
  have h2 : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
  have hm := Nat.mod_add_div (a + b) 2
  have e : lo + a * 2 ^ B + b * 2 ^ B =
      (lo + (a + b) % 2 * 2 ^ B) + 2 ^ (B + 1) * ((a + b) / 2) := by
    rw [h2]
    calc lo + a * 2 ^ B + b * 2 ^ B = lo + 2 ^ B * (a + b) := by ring
      _ = lo + 2 ^ B * ((a + b) % 2 + 2 * ((a + b) / 2)) := by rw [hm]
      _ = _ := by ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a := lo + (a + b) % 2 * 2 ^ B)]
  rw [h2]
  have h1 : (a + b) % 2 ≤ 1 := by omega
  have : (a + b) % 2 * 2 ^ B ≤ 2 ^ B := by
    calc (a + b) % 2 * 2 ^ B ≤ 1 * 2 ^ B := Nat.mul_le_mul_right _ h1
      _ = 2 ^ B := one_mul _
  omega

/-- **The modular adder** on the wires `A` (the addend, least significant digit first), `R` (the
register, least significant digit first) and `c` (`B` clean carries). -/
def addProg {M B : ℕ} (A R : Fin (B + 1) → Fin M) (c : Fin B → Fin M) : Program M :=
  transl (ADDERS.adderOn B (A ∘ Fin.castSucc) R c) ++ ctCNOT (A (Fin.last B)) (R (Fin.last B))

lemma tCount_addProg_le {M B : ℕ} (A R : Fin (B + 1) → Fin M) (c : Fin B → Fin M) :
    tCount (addProg A R c) ≤ 56 * B := by
  rw [addProg, tCount_append, tCount_ctCNOT, add_zero]
  have h1 := tCount_transl_le (ADDERS.adderOn B (A ∘ Fin.castSucc) R c)
  have h2 := ADDERS.length_adderOn_le B (A ∘ Fin.castSucc) R c
  omega

/-- **The modular adder adds the addend to the register modulo `2^{B+1}`**, changes no wire
outside the register, and returns the carries. -/
theorem maps_addProg {M B : ℕ} (A R : Fin (B + 1) → Fin M) (c : Fin B → Fin M)
    (hA : Function.Injective A) (hR : Function.Injective R) (hc : Function.Injective c)
    (hAR : ∀ i j, A i ≠ R j) (hAc : ∀ i j, A i ≠ c j) (hRc : ∀ i j, R i ≠ c j)
    (y : Qubits M) (hy : ∀ j, y (c j) = 0) :
    ∃ y', Maps (addProg A R c) y y' ∧ (∀ v, (∀ i, R i ≠ v) → y' v = y v) ∧
      ADDERS.regVal (y' ∘ R) = (ADDERS.regVal (y ∘ A) + ADDERS.regVal (y ∘ R)) % 2 ^ (B + 1) := by
  have hD : ADDERS.Distinct (A ∘ Fin.castSucc) R c :=
    { injA := hA.comp (Fin.castSucc_injective B)
      injB := hR
      injC := hc
      ab := fun i j => hAR _ _
      ac := fun i j => hAc _ _
      bc := hRc }
  obtain ⟨y₁, e₁, o₁, v₁⟩ := ADDERS.act_adderOn B (A ∘ Fin.castSucc) R c hD y hy
  have hne : A (Fin.last B) ≠ R (Fin.last B) := hAR _ _
  refine ⟨y₁ + Pi.single (R (Fin.last B)) (y₁ (A (Fin.last B))), ?_, ?_, ?_⟩
  · have e := act_transl (ADDERS.adderOn B (A ∘ Fin.castSucc) R c)
      (ADDERS.inGateSet_of_mem_adderOn B _ R c) y
    rw [e₁] at e
    exact Maps.append e (maps_CNOT hne y₁)
  · intro v hv
    have hne : v ≠ R (Fin.last B) := fun h => hv _ h.symm
    rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
    exact o₁ v hv
  · have hAl : y₁ (A (Fin.last B)) = y (A (Fin.last B)) := o₁ _ fun i => (hAR _ i).symm
    have hcomp : (y₁ + Pi.single (R (Fin.last B)) (y₁ (A (Fin.last B)))) ∘ R =
        (y₁ ∘ R) + Pi.single (Fin.last B) (y (A (Fin.last B))) := by
      funext i
      simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply, hR.eq_iff, hAl]
    rw [hcomp, regVal_add_single_last, v₁, Nat.mod_add_mod, ADDERS.regVal_castSucc (y ∘ A)]
    have hc' : (y ∘ A) ∘ Fin.castSucc = y ∘ A ∘ Fin.castSucc := rfl
    rw [hc']
    simp only [Function.comp_apply]
    congr 1
    ring

end

end QAlgLib.LIUSELECT
