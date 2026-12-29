import QAlgLib.TANPROD.Sanity
import QAlgLib.BOOLORCL.Indicator

/-!
# TANPROD: rotating one wire of a basis state (proof)

Tan25 (arXiv:2509.25702v1) Remark 4.2 (p. 8): to apply `R̃_{i,x}` to the target qubit, compute the bits
`f_{i,j}(x)` of its word into ancillas, apply "`L` controlled-Hadamard and `L` controlled-T gates, each
of which is controlled on the corresponding qubit with state `|f_{i,j}(x)⟩`", and uncompute.

* `Rot C t y A`: the program `C` applies the `2 × 2` matrix `A` to wire `t` of the basis state `|y⟩`.
* `rot_ctCH`, `rot_ctrlT`: controlled-`H` (2 T gates) and controlled-`T` (15 T gates and one clean
  ancilla), item `CTMODEL`'s programs (issue USYN-12).
* `altWord L u = H^{u(1,0)} T^{u(1,1)} H^{u(2,0)} T^{u(2,1)} ⋯`: the alternating word with bits `u`;
  `rot_htProg`: the controlled gates apply the word whose bits are in the register.
* `exists_inverse`: every program has an inverse program with the same T-count.
* `remark42`: compute, rotate, uncompute.
* `exactImpl_of_rot`: such a program as an exact implementation.
-/

namespace QAlgLib.TANPROD

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

variable {N : ℕ}

/-- **`C` applies `A` to wire `t` of `|y⟩`**: `|b⟩` on wire `t` goes to `A|b⟩`, and the other wires
keep the bits of `y`. -/
def Rot (C : Program N) (t : Fin N) (y : Qubits N) (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ b, act (progOp C) (ket (Function.update y t b)) =
    ∑ b', A b' b • ket (Function.update y t b')

lemma Rot.nil (t : Fin N) (y : Qubits N) : Rot ([] : Program N) t y 1 := fun b => by
  have h : ∑ b', (1 : Matrix (Fin 2) (Fin 2) ℂ) b' b • ket (Function.update y t b') =
      ket (Function.update y t b) := by
    rw [Finset.sum_eq_single b]
    · rw [Matrix.one_apply_eq, one_smul]
    · intro b' _ hb
      rw [Matrix.one_apply_ne hb, zero_smul]
    · simp
  rw [progOp_nil, act_one, h]
  rfl

lemma Rot.append {C₁ C₂ : Program N} {t : Fin N} {y : Qubits N} {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : Rot C₁ t y A₁) (h₂ : Rot C₂ t y A₂) : Rot (C₁ ++ C₂) t y (A₂ * A₁) := fun b => by
  rw [progOp_append, AA.act_mul_apply, h₁ b, map_sum]
  simp only [map_smul, h₂ _, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b'' _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [mul_comm]

/-! ## Controlled gates -/

/-- The action of item `EXACTUNIV`'s `fib` on a basis state. -/
lemma act_fib_ket (t : Fin N) (F : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) (y : Qubits N) :
    act (EXACTUNIV.fib t F) (ket y) =
      ∑ b, F (Function.update y t 0) b (y t) • ket (Function.update y t b) := by
  ext x
  rw [act_ket]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply, EXACTUNIV.fib_apply]
  by_cases h : EXACTUNIV.AgreeOff t x y
  · rw [ite_eq_left h, Finset.sum_eq_single (x t)]
    · rw [ite_eq_left (EXACTUNIV.eq_update_of_agree h), mul_one]
    · intro b _ hb
      rw [ite_eq_right, mul_zero]
      intro hx
      apply hb
      rw [hx, Function.update_self]
    · simp
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact h (EXACTUNIV.agreeOff_update t y b)

/-- **Controlled-`H`**: `H` on wire `t` if the control bit is `1`. -/
lemma rot_ctCH {c t : Fin N} (h : c ≠ t) (y : Qubits N) :
    Rot (ctCH c t) t y (if y c = 1 then hadamardMat else 1) := fun b => by
  have e : progOp (ctCH c t) = EXACTUNIV.fib t (fun y => if y c = 1 then hadamardMat else 1) :=
    (progOp_ctCH h).trans (EXACTUNIV.embed_w2_controlled h hadamardMat)
  rw [e, act_fib_ket]
  simp only [Function.update_self, Function.update_idem, Function.update_of_ne h]

lemma tCount_ctCH (c t : Fin N) : tCount (ctCH c t) = 2 := by
  simp [ctCH, ctA, ctAdg, ctCZ, ctTdg, ctSdg, tCount_append, tCount_ct1, tCount_ctCNOT, isT]

/-- **Controlled-`T`** with control `c`, target `t` and clean ancilla `a`: item `CTMODEL`'s `ctCT` on
any three wires. -/
def ctrlT (c t a : Fin N) : Program N :=
  ctToffoli c t a ++ ct1 .T a ++ ctToffoli c t a

lemma tCount_ctrlT (c t a : Fin N) : tCount (ctrlT c t a) = 15 := by
  simp [ctrlT, tCount_append, tCount_ctToffoli, tCount_ct1, isT]

lemma act_ctrlT {c t a : Fin N} (hct : c ≠ t) (hca : c ≠ a) (hta : t ≠ a) (y : Qubits N) :
    act (progOp (ctrlT c t a)) (ket y) = MBU.pv (Real.pi / 4) (y a + y c * y t) • ket y := by
  have hp : ∀ p q : Fin 2, p + q + q = p := by decide
  rw [ctrlT, progOp_append, progOp_append, AA.act_mul_apply, AA.act_mul_apply, progOp_ctToffoli,
    MCGATE.act_ncToffoli_ket hct hca hta, progOp_ct1_gateOp, toGate_T, MBU.act_T_wire, map_smul,
    MCGATE.act_ncToffoli_ket hct hca hta]
  simp only [Function.update_self, Function.update_of_ne hca, Function.update_of_ne hta,
    Function.update_idem, hp, Function.update_eq_self]

/-- **Controlled-`T`**: `T` on wire `t` if the control bit is `1`. -/
lemma rot_ctrlT {c t a : Fin N} (hct : c ≠ t) (hca : c ≠ a) (hta : t ≠ a) (y : Qubits N)
    (ha : y a = 0) : Rot (ctrlT c t a) t y (if y c = 1 then phaseMat (Real.pi / 4) else 1) :=
  fun b => by
  rw [act_ctrlT hct hca hta, Function.update_of_ne hta.symm, Function.update_of_ne hct,
    Function.update_self, ha, zero_add, Fin.sum_univ_two]
  rcases BOOLORCL.fin2_cases (y c) with hc | hc <;>
    rcases BOOLORCL.fin2_cases b with rfl | rfl <;> simp [hc, MBU.pv, phaseMat]

/-! ## Alternating words -/

/-- **The alternating word** `H^{u(1,0)} T^{u(1,1)} ⋯ H^{u(L,0)} T^{u(L,1)}` with bits `u`. -/
def altWord (L : ℕ) (u : Fin L × Fin 2 → Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun l : Fin L => (if u (l, 0) = 1 then hadamardMat else 1) *
    (if u (l, 1) = 1 then phaseMat (Real.pi / 4) else 1)).prod

/-- Controlled-`T` and controlled-`H` gates on wire `t` for the pairs of control wires of the list
(first for `H`, second for `T`); the last pair acts first. -/
def htProg (t a : Fin N) : List (Fin N × Fin N) → Program N
  | [] => []
  | p :: l => htProg t a l ++ (ctrlT p.2 t a ++ ctCH p.1 t)

lemma tCount_htProg (t a : Fin N) : ∀ l : List (Fin N × Fin N), tCount (htProg t a l) = l.length * 17
  | [] => by simp [htProg, tCount_nil]
  | p :: l => by
    rw [htProg, tCount_append, tCount_append, tCount_htProg t a l, tCount_ctrlT, tCount_ctCH,
      List.length_cons]
    ring

lemma rot_htProg_list {t a : Fin N} (hta : t ≠ a) (y : Qubits N) (ha : y a = 0) :
    ∀ l : List (Fin N × Fin N), (∀ p ∈ l, p.1 ≠ t ∧ p.2 ≠ t ∧ p.2 ≠ a) →
      Rot (htProg t a l) t y (l.map fun p => (if y p.1 = 1 then hadamardMat else 1) *
        (if y p.2 = 1 then phaseMat (Real.pi / 4) else 1)).prod
  | [], _ => Rot.nil t y
  | p :: l, h => by
    obtain ⟨h1, h2, h3⟩ := h p List.mem_cons_self
    exact (rot_htProg_list hta y ha l fun p' hp' => h p' (List.mem_cons_of_mem _ hp')).append
      ((rot_ctrlT h2 h3 hta y ha).append (rot_ctCH h1 y))

/-- **Step 3(c)**: `L` controlled-`H` and `L` controlled-`T` gates apply to wire `t` the alternating
word whose bits are on the wires `f`. -/
lemma rot_htProg {t a : Fin N} (hta : t ≠ a) {L : ℕ} (f : Fin L × Fin 2 → Fin N)
    (hft : ∀ j, f j ≠ t) (hfa : ∀ j, f j ≠ a) (y : Qubits N) (ha : y a = 0) :
    Rot (htProg t a (List.ofFn fun l : Fin L => (f (l, 0), f (l, 1)))) t y
      (altWord L fun j => y (f j)) := by
  have h := rot_htProg_list hta y ha (List.ofFn fun l : Fin L => (f (l, 0), f (l, 1))) fun p hp => by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hft _, hft _, hfa _⟩
  rw [List.map_ofFn] at h
  exact h

/-! ## Uncomputing -/

lemma wire_eq (w : Fin 1 ↪ Fin N) : w = AA.wire (w 0) := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

/-- The inverse of a single letter: `H` and `CNOT` are their own inverses, `S⁻¹ = S³`, `T⁻¹ = S³T`. -/
lemma exists_inverse_letter (g : Instr CTGate N) :
    ∃ D : Program N, tCount D = tCount [g] ∧ progOp D * progOp [g] = 1 := by
  obtain ⟨c, w⟩ := g
  cases c with
  | H =>
    rw [wire_eq w]
    refine ⟨ct1 .H (w 0), rfl, ?_⟩
    show progOp (ct1 .H (w 0)) * progOp (ct1 .H (w 0)) = 1
    rw [progOp_H, wire_mul, hadamardMat_mul_self, op1_one, embed_one]
  | S =>
    rw [wire_eq w]
    refine ⟨ctSdg (w 0), by simp [ctSdg, tCount, ct1, Circuit.count, isT], ?_⟩
    show progOp (ctSdg (w 0)) * progOp (ct1 .S (w 0)) = 1
    rw [progOp_ctSdg, progOp_S, wire_mul, phaseMat_mul, neg_add_cancel, EXACTUNIV.phaseMat_zero,
      op1_one, embed_one]
  | T =>
    rw [wire_eq w]
    refine ⟨ctTdg (w 0), by simp [ctTdg, ctSdg, tCount, ct1, Circuit.count, isT], ?_⟩
    show progOp (ctTdg (w 0)) * progOp (ct1 .T (w 0)) = 1
    rw [progOp_ctTdg, progOp_T, wire_mul, phaseMat_mul, neg_add_cancel, EXACTUNIV.phaseMat_zero,
      op1_one, embed_one]
  | CNOT =>
    have hne : w 0 ≠ w 1 := w.injective.ne (by decide)
    have e : ([⟨CTGate.CNOT, w⟩] : Program N) = ctCNOT (w 0) (w 1) := by
      rw [ctCNOT, dite_eq_right hne]
      congr 2
      ext i
      fin_cases i <;> rfl
    refine ⟨[⟨CTGate.CNOT, w⟩], rfl, op_ext_of_ket fun y => ?_⟩
    have hp : ∀ p q : Fin 2, p + q + q = p := by decide
    rw [e, AA.act_mul_apply, act_ctCNOT hne, act_ctCNOT hne, act_one]
    simp only [Function.update_self, Function.update_of_ne hne, Function.update_idem, hp,
      Function.update_eq_self]
    rfl

/-- **Every program has an inverse program with the same T-count.** -/
lemma exists_inverse : ∀ C : Program N,
    ∃ D : Program N, tCount D = tCount C ∧ progOp D * progOp C = 1
  | [] => ⟨[], rfl, by rw [progOp_nil, one_mul]⟩
  | g :: C => by
    obtain ⟨D, h1, h2⟩ := exists_inverse C
    obtain ⟨E, h3, h4⟩ := exists_inverse_letter g
    refine ⟨D ++ E, ?_, ?_⟩
    · rw [show g :: C = [g] ++ C from rfl, tCount_append, tCount_append, h1, h3, add_comm]
    · rw [show g :: C = [g] ++ C from rfl, progOp_append, progOp_append]
      calc progOp E * progOp D * (progOp C * progOp [g])
          = progOp E * (progOp D * progOp C) * progOp [g] := by simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one, h4]

/-- **Compute, rotate, uncompute** (Tan25 Remark 4.2): if `Cmp` changes the other wires of `y` into
those of `y'`, whatever is on wire `t`, and `Ctl` applies `A` to wire `t` of `y'`, then `Cmp`, `Ctl`
and the inverse of `Cmp` apply `A` to wire `t` of `y` and leave the other wires as they were. -/
theorem remark42 {Cmp Ctl Unc : Program N} {t : Fin N} {y y' : Qubits N}
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hc : ∀ b, Maps Cmp (Function.update y t b) (Function.update y' t b))
    (hu : progOp Unc * progOp Cmp = 1) (hA : Rot Ctl t y' A) : Rot (Cmp ++ Ctl ++ Unc) t y A := by
  have hu' : ∀ b, act (progOp Unc) (ket (Function.update y' t b)) = ket (Function.update y t b) :=
    fun b => by
    rw [← show act (progOp Cmp) (ket (Function.update y t b)) = _ from hc b, ← AA.act_mul_apply, hu,
      act_one]
    rfl
  intro b
  rw [progOp_append, progOp_append, AA.act_mul_apply, AA.act_mul_apply,
    show act (progOp Cmp) (ket (Function.update y t b)) = _ from hc b, hA b, map_sum]
  exact Finset.sum_congr rfl fun b' _ => by rw [map_smul, hu' b']

/-! ## As an exact implementation -/

lemma append_update_left {n M : ℕ} (x : Qubits n) (z : Qubits M) (t : Fin n) (b : Fin 2) :
    Fin.append (Function.update x t b) z =
      Function.update (Fin.append x z) (Fin.castAdd M t) b := by
  funext u
  refine Fin.addCases (fun i => ?_) (fun j => ?_) u
  · rw [Fin.append_left]
    by_cases h : i = t
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h,
        Function.update_of_ne (fun e => h (Fin.castAdd_injective _ _ e)), Fin.append_left]
  · rw [Fin.append_right, Function.update_of_ne (castAdd_ne_natAdd t j).symm, Fin.append_right]

lemma tensor_sum_left {n M : ℕ} (c : Fin 2 → ℂ) (u : Fin 2 → State n) (v : State M) :
    tensor (∑ b, c b • u b) v = ∑ b, c b • tensor (u b) v := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, tensor_add_left, tensor_smul_left, tensor_smul_left]

/-- **A program that applies `G(z)` to wire `t` of every `|z⟩|0^M⟩`** implements `fib t G` exactly,
with `M` clean ancillas. -/
lemma exactImpl_of_rot {n M : ℕ} {C : Program (n + M)} {t : Fin n}
    {G : Qubits n → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ z : Qubits n, Rot C (Fin.castAdd M t) (Fin.append z 0) (G (Function.update z t 0))) :
    ExactImpl C (EXACTUNIV.fib t G) := by
  apply MCGATE.cleanImpl_of_ket
  intro x
  have h := hG x (x t)
  rw [← append_update_left, Function.update_eq_self] at h
  refine h.trans ?_
  rw [act_fib_ket, tensor_sum_left]
  exact Finset.sum_congr rfl fun b _ => by rw [tensor_ket, append_update_left]

end

end QAlgLib.TANPROD
