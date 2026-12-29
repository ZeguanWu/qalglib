import QAlgLib.LIUUSYN.Place
import QAlgLib.LIUUSYN.Catalyst
import QAlgLib.EXACTAMP.Rotations
import QAlgLib.LIUQSVTSIM.Sanity

/-!
# LIUUSYN, part 1: compiling a QSVT circuit into Clifford+T (under the flagged hypothesis)

`segmentCompile : FLAGGED.SingleQubitCliffordTApprox → SegmentCompile` (App. E2, p. 24: each of
the `N_rot` rotations is synthesized to operator-norm error `ε/(8N_rot)` by Eq. (3), the errors
adding by gate telescoping, and the changes of basis, address permutations and zero-ancilla
reflections have exact Clifford+T implementations; the queries are the rounded encodings, exact
given the catalyst; Lemma 3, p. 4: the circuit's Clifford and Toffoli gates and single-qubit
rotations; p. 3: errors add under composition). The paper gives no T cost for a Toffoli gate; item
CTMODEL's exact circuit with 7 T gates is a routine step of this item (corrected 2026-12-14: an
earlier version of this header quoted p. 24 with a sentence that is not in v1).

The circuit is compiled instruction by instruction (`compile_instr`):
* a query (`U_A`, `U_A†` or a controlled one) by the given program, placed on the instruction's
  wires with its work qubits among the clean work qubits (`exactOp_place`); exact given the
  catalyst, at most `q` T gates;
* `H`, `S`, `S†`, `X` and `CNOT` by item CTMODEL's exact words with no T gate, the Toffoli gate by
  item CTMODEL's exact circuit with 7 T gates (`toffoliExact_claim`);
* a rotation `e^{−iφσ_z} ∈ SU(2)` by the flagged hypothesis (Eq. (3)): a word of at most
  `c₀ log₂(2/η)` `H` and `T` gates with a phase `ω^j`, within `η` (`EXACTAMP.exists_wordProg`).
The errors add along the circuit (`approxOp_append`, `compile_circuit`): each program is unitary
and each instruction's operator has norm at most one.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open QAlgLib.LIUSELECT (ExactOp inSt exactOp_query qEmb norm_catalyst)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Errors given the catalyst -/

/-- The program `V` on `N` data wires, `w` work wires and the `B + 1` catalyst wires implements
`G` to error `e` given the catalyst: `‖V(x ⊗ |0^w⟩ ⊗ |Ψ⟩) − Gx ⊗ |0^w⟩ ⊗ |Ψ⟩‖ ≤ e‖x‖`. -/
def ApproxOp {N w B : ℕ} (V : Program ((N + w) + (B + 1))) (G : Op N) (e : ℝ) : Prop :=
  ∀ x : State N, ‖act (progOp V) (inSt w B x) - inSt w B (act G x)‖ ≤ e * ‖x‖

lemma act_sub_apply {N : ℕ} (A A' : Op N) (v : State N) : act (A - A') v = act A v - act A' v := by
  simp only [act, map_sub, _root_.sub_apply]

section Approx

variable {N w B : ℕ}

lemma norm_inSt (x : State N) : ‖inSt w B x‖ = ‖x‖ := by
  rw [inSt, norm_tensor, norm_tensor, norm_ket, norm_catalyst, mul_one, mul_one]

lemma inSt_sub (x y : State N) : inSt w B x - inSt w B y = inSt w B (x - y) := by
  unfold inSt
  rw [tensor_sub_left', tensor_sub_left']

/-- An exact program for `G'` implements `G` to error `‖G' − G‖`. -/
lemma approxOp_of_exactOp {V : Program ((N + w) + (B + 1))} {G' G : Op N} {e : ℝ}
    (hV : ExactOp V G') (hG : ‖G' - G‖ ≤ e) : ApproxOp V G e := by
  intro x
  rw [show act (progOp V) (inSt w B x) = inSt w B (act G' x) from hV x, inSt_sub, norm_inSt,
    ← act_sub_apply]
  calc ‖act (G' - G) x‖ ≤ ‖G' - G‖ * ‖x‖ := norm_act_le' _ _
    _ ≤ e * ‖x‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)

lemma approxOp_of_exactOp_eq {V : Program ((N + w) + (B + 1))} {G G' : Op N}
    (hV : ExactOp V G) (hG : G = G') : ApproxOp V G' 0 :=
  approxOp_of_exactOp hV (by rw [hG, sub_self, norm_zero])

lemma approxOp_nil : ApproxOp ([] : Program ((N + w) + (B + 1))) (1 : Op N) 0 := by
  intro x
  rw [progOp_nil, act_one_apply, act_one_apply, sub_self, norm_zero, zero_mul]

/-- **Errors add** (Liu26 p. 3), for a unitary second program and a first operator of norm at
most one. -/
lemma approxOp_append {V₁ V₂ : Program ((N + w) + (B + 1))} {G₁ G₂ : Op N} {e₁ e₂ : ℝ}
    (h₁ : ApproxOp V₁ G₁ e₁) (h₂ : ApproxOp V₂ G₂ e₂) (hG₁ : ‖G₁‖ ≤ 1) (he₂ : 0 ≤ e₂) :
    ApproxOp (V₁ ++ V₂) (G₂ * G₁) (e₁ + e₂) := by
  intro x
  rw [progOp_append, act_mul_apply, act_mul_apply]
  have hsplit : act (progOp V₂) (act (progOp V₁) (inSt w B x)) - inSt w B (act G₂ (act G₁ x)) =
      act (progOp V₂) (act (progOp V₁) (inSt w B x) - inSt w B (act G₁ x)) +
        (act (progOp V₂) (inSt w B (act G₁ x)) - inSt w B (act G₂ (act G₁ x))) := by
    rw [map_sub]
    abel
  rw [hsplit]
  have hGx : ‖act G₁ x‖ ≤ ‖x‖ := by
    calc ‖act G₁ x‖ ≤ ‖G₁‖ * ‖x‖ := norm_act_le' _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hG₁ (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  calc _ ≤ ‖act (progOp V₂) (act (progOp V₁) (inSt w B x) - inSt w B (act G₁ x))‖ +
        ‖act (progOp V₂) (inSt w B (act G₁ x)) - inSt w B (act G₂ (act G₁ x))‖ :=
        norm_add_le _ _
    _ ≤ e₁ * ‖x‖ + e₂ * ‖act G₁ x‖ := by
        rw [norm_act_of_unitary (progOp_mem_unitaryGroup V₂)]
        exact add_le_add (h₁ x) (h₂ _)
    _ ≤ e₁ * ‖x‖ + e₂ * ‖x‖ := by
        have := mul_le_mul_of_nonneg_left hGx he₂
        linarith
    _ = (e₁ + e₂) * ‖x‖ := by ring

end Approx

/-! ## Counting -/

/-- `1` for `true`, `0` for `false`. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma ind_true : ind true = 1 := rfl

@[simp] lemma ind_false : ind false = 0 := rfl

lemma ind_nonneg (b : Bool) : 0 ≤ ind b := by
  cases b
  · exact le_rfl
  · exact zero_le_one

lemma count_cons_real {G : ℕ → Type} {N : ℕ} (p : ∀ k, G k → Bool) (i : Instr G N)
    (S : Circuit G N) :
    (Circuit.count p (i :: S) : ℝ) = Circuit.count p S + ind (p i.arity i.gate) := by
  unfold ind
  simp only [Circuit.count, List.countP_cons]
  split_ifs <;> simp

/-- The constant of the compiled circuit: `7` T gates per Toffoli gate, `|c₀|` per `log₂(2/η)`
for a rotation. -/
def cc (c₀ : ℝ) : ℝ := 7 + |c₀|

lemma cc_nonneg (c₀ : ℝ) : 0 ≤ cc c₀ := by
  unfold cc
  positivity

lemma seven_le_cc (c₀ : ℝ) : 7 ≤ cc c₀ := by
  unfold cc
  linarith [abs_nonneg c₀]

lemma le_cc (c₀ : ℝ) : c₀ ≤ cc c₀ := by
  unfold cc
  linarith [le_abs_self c₀]

/-! ## Gates on given wires -/

lemma wire_eq {N : ℕ} (e : Fin 1 ↪ Fin N) : AA.wire (e 0) = e :=
  Function.Embedding.ext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

lemma vec2_eq {N : ℕ} (e : Fin (1 + 1) ↪ Fin N) (h : e 0 ≠ e 1) :
    (⟨![e 0, e 1], ARITH.injective_vec2 h⟩ : Fin 2 ↪ Fin N) = e :=
  Function.Embedding.ext fun i => by fin_cases i <;> rfl

lemma vec3_eq {N : ℕ} (e : Fin (1 + (1 + 1)) ↪ Fin N) (h01 : e 0 ≠ e 1) (h02 : e 0 ≠ e 2)
    (h12 : e 1 ≠ e 2) :
    (⟨![e 0, e 1, e 2], ARITH.injective_vec3 h01 h02 h12⟩ : Fin 3 ↪ Fin N) = e :=
  Function.Embedding.ext fun i => by fin_cases i <;> rfl

lemma phase_neg_eq_rzMat (φ : ℝ) : QSPCHAR.phase (-φ) = EXACTAMP.rzMat φ := by
  unfold QSPCHAR.phase EXACTAMP.rzMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neg_mul]

lemma phase_neg_mem (φ : ℝ) : QSPCHAR.phase (-φ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [phase_neg_eq_rzMat]
  exact EXACTAMP.rzMat_mem φ

lemma tCount_ctSdg' {N : ℕ} (t : Fin N) : tCount (ctSdg t) = 0 :=
  rfl

/-! ## One instruction -/

/-- A program on the data wires that is exact for `G` with no T gate implements `G` given the
catalyst, at a cost covered by one Clifford or Toffoli gate. -/
lemma clifford_case {n m w B q : ℕ} {c₀ η : ℝ} (P : Program (n + m)) (G : Op (n + m))
    (hP : progOp P = G) (hT : (tCount P : ℝ) ≤ cc c₀) :
    ∃ V : Program (((n + m) + w) + (B + 1)),
      (tCount V : ℝ) ≤ q * ind false + cc c₀ * ind true + cc c₀ * Real.logb 2 (2 / η) * ind false ∧
        ApproxOp V G (η * ind false) := by
  refine ⟨Circuit.mapWires (qEmb (n + m) w B) P, ?_, ?_⟩
  · rw [tCount_mapWires, ind_true, ind_false]
    linarith
  · rw [ind_false, mul_zero]
    exact approxOp_of_exactOp_eq (exactOp_query P) hP


section Instr

variable {c₀ : ℝ}
  (hc : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ R ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ (wd : List Bool) (j : ℕ),
        (wd.length : ℝ) ≤ c₀ * Real.logb 2 (2 / ε) ∧
          FLAGGED.omega ^ j • FLAGGED.htWord wd ∈ specialUnitaryGroup (Fin 2) ℂ ∧
          ‖R - FLAGGED.omega ^ j • FLAGGED.htWord wd‖ ≤ ε)
  {a n m : ℕ} {U : Op (a + n)}
  {B w w₁ w₂ w₃ w₄ q : ℕ} {C₁ : Program (((a + n) + w₁) + (B + 1))}
  {C₂ : Program (((a + n) + w₂) + (B + 1))} {C₃ : Program (((1 + (a + n)) + w₃) + (B + 1))}
  {C₄ : Program (((1 + (a + n)) + w₄) + (B + 1))}
  (h₁ : w₁ ≤ w) (h₂ : w₂ ≤ w) (h₃ : w₃ ≤ w) (h₄ : w₄ ≤ w)
  (e₁ : ExactOp C₁ U) (e₂ : ExactOp C₂ Uᴴ) (e₃ : ExactOp C₃ (controlled U))
  (e₄ : ExactOp C₄ (controlled Uᴴ))
  (t₁ : tCount C₁ ≤ q) (t₂ : tCount C₂ ≤ q) (t₃ : tCount C₃ ≤ q) (t₄ : tCount C₄ ≤ q)
  {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
include hc h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ t₁ t₂ t₃ t₄ hη0 hη1

/-- **One instruction** compiled into Clifford+T. -/
theorem compile_instr (i : Instr (LIUQSVTSIM.Sym a n) (n + m)) :
    ∃ V : Program (((n + m) + w) + (B + 1)),
      (tCount V : ℝ) ≤ q * ind (LIUQSVTSIM.Sym.isQuery i.arity i.gate) +
          cc c₀ * ind (LIUQSVTSIM.Sym.isCliffordToffoli i.arity i.gate) +
          cc c₀ * Real.logb 2 (2 / η) * ind (LIUQSVTSIM.Sym.isRotation i.arity i.gate) ∧
        ApproxOp V (i.eval (LIUQSVTSIM.Sym.mat U))
          (η * ind (LIUQSVTSIM.Sym.isRotation i.arity i.gate)) := by
  have hcc := cc_nonneg c₀
  have h7 := seven_le_cc c₀
  have hL : 0 ≤ Real.logb 2 (2 / η) := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ hη0]
    linarith
  cases i with
  | mk g e =>
    cases g with
    | U =>
      refine ⟨Circuit.mapWires (plE' e (Fin.castLEEmb h₁) B) C₁, ?_, ?_⟩
      · change _ ≤ q * ind true + cc c₀ * ind false + cc c₀ * Real.logb 2 (2 / η) * ind false
        rw [tCount_mapWires, ind_true, ind_false]
        have : (tCount C₁ : ℝ) ≤ q := by exact_mod_cast t₁
        linarith
      · change ApproxOp _ _ (η * ind false)
        rw [ind_false, mul_zero]
        exact approxOp_of_exactOp_eq (exactOp_place e _ e₁) rfl
    | Udag =>
      refine ⟨Circuit.mapWires (plE' e (Fin.castLEEmb h₂) B) C₂, ?_, ?_⟩
      · change _ ≤ q * ind true + cc c₀ * ind false + cc c₀ * Real.logb 2 (2 / η) * ind false
        rw [tCount_mapWires, ind_true, ind_false]
        have : (tCount C₂ : ℝ) ≤ q := by exact_mod_cast t₂
        linarith
      · change ApproxOp _ _ (η * ind false)
        rw [ind_false, mul_zero]
        exact approxOp_of_exactOp_eq (exactOp_place e _ e₂) rfl
    | cU =>
      refine ⟨Circuit.mapWires (plE' e (Fin.castLEEmb h₃) B) C₃, ?_, ?_⟩
      · change _ ≤ q * ind true + cc c₀ * ind false + cc c₀ * Real.logb 2 (2 / η) * ind false
        rw [tCount_mapWires, ind_true, ind_false]
        have : (tCount C₃ : ℝ) ≤ q := by exact_mod_cast t₃
        linarith
      · change ApproxOp _ _ (η * ind false)
        rw [ind_false, mul_zero]
        exact approxOp_of_exactOp_eq (exactOp_place e _ e₃) rfl
    | cUdag =>
      refine ⟨Circuit.mapWires (plE' e (Fin.castLEEmb h₄) B) C₄, ?_, ?_⟩
      · change _ ≤ q * ind true + cc c₀ * ind false + cc c₀ * Real.logb 2 (2 / η) * ind false
        rw [tCount_mapWires, ind_true, ind_false]
        have : (tCount C₄ : ℝ) ≤ q := by exact_mod_cast t₄
        linarith
      · change ApproxOp _ _ (η * ind false)
        rw [ind_false, mul_zero]
        exact approxOp_of_exactOp_eq (exactOp_place e _ e₄) rfl
    | H =>
      refine clifford_case (ct1 .H (e 0)) _ ?_ ?_
      · rw [progOp_H, wire_eq]
        rfl
      · rw [show tCount (ct1 CTGate.H (e 0)) = 0 from rfl, Nat.cast_zero]
        exact hcc
    | S =>
      refine clifford_case (ct1 .S (e 0)) _ ?_ ?_
      · rw [progOp_S, wire_eq]
        rfl
      · rw [show tCount (ct1 CTGate.S (e 0)) = 0 from rfl, Nat.cast_zero]
        exact hcc
    | Sdag =>
      refine clifford_case (ctSdg (e 0)) _ ?_ ?_
      · rw [progOp_ctSdg, wire_eq]
        rfl
      · rw [tCount_ctSdg', Nat.cast_zero]
        exact hcc
    | X =>
      refine clifford_case (ctX (e 0)) _ ?_ ?_
      · rw [progOp_ctX, wire_eq]
        rfl
      · rw [EXACTAMP.tCount_ctX, Nat.cast_zero]
        exact hcc
    | CNOT =>
      have h01 : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
      refine clifford_case (ctCNOT (e 0) (e 1)) _ ?_ ?_
      · rw [progOp_ctCNOT h01, vec2_eq e h01]
        rfl
      · rw [tCount_ctCNOT, Nat.cast_zero]
        exact hcc
    | Tof =>
      have h01 : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
      have h02 : e 0 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
      have h12 : e 1 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
      obtain ⟨hop, hT⟩ := toffoliExact_claim (n + m) (e 0) (e 1) (e 2) h01 h02 h12
      refine clifford_case (ctToffoli (e 0) (e 1) (e 2)) _ ?_ ?_
      · rw [hop, vec3_eq e h01 h02 h12]
        rfl
      · rw [hT]
        exact_mod_cast h7
    | rz φ =>
      obtain ⟨wd, j, hlen, -, hdist⟩ := hc η hη0 hη1 _ (phase_neg_mem φ)
      obtain ⟨P, hPt, hPop⟩ := EXACTAMP.exists_wordProg (e 0) wd j
      refine ⟨Circuit.mapWires (qEmb (n + m) w B) P, ?_, ?_⟩
      · change _ ≤ q * ind false + cc c₀ * ind false + cc c₀ * Real.logb 2 (2 / η) * ind true
        rw [tCount_mapWires, ind_true, ind_false]
        have h1 : (tCount P : ℝ) ≤ wd.length := by exact_mod_cast hPt
        have h2 : c₀ * Real.logb 2 (2 / η) ≤ cc c₀ * Real.logb 2 (2 / η) :=
          mul_le_mul_of_nonneg_right (le_cc c₀) hL
        linarith
      · change ApproxOp _ _ (η * ind true)
        rw [ind_true, mul_one]
        refine approxOp_of_exactOp (exactOp_query P) ?_
        rw [hPop, wire_eq]
        show ‖embed e (op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd)) -
            embed e (op1 (QSPCHAR.phase (-φ)))‖ ≤ η
        rw [← embed_sub]
        refine (norm_embed_le _ _).trans ?_
        have h4 : op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd) - op1 (QSPCHAR.phase (-φ)) =
            op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd - QSPCHAR.phase (-φ)) := rfl
        rw [h4]
        refine (EXACTAMP.norm_op1_le _).trans ?_
        rw [norm_sub_rev]
        exact hdist

/-- **The whole circuit** compiled into Clifford+T: the T gates are counted per instruction and
the errors add. -/
theorem compile_circuit (hU : U ∈ unitaryGroup (Qubits (a + n)) ℂ) :
    ∀ S : Circuit (LIUQSVTSIM.Sym a n) (n + m),
      ∃ V : Program (((n + m) + w) + (B + 1)),
        (tCount V : ℝ) ≤ q * LIUQSVTSIM.queries S + cc c₀ * LIUQSVTSIM.cliffordToffoli S +
            cc c₀ * Real.logb 2 (2 / η) * LIUQSVTSIM.rotations S ∧
          ApproxOp V (Circuit.eval (LIUQSVTSIM.Sym.mat U) S) (LIUQSVTSIM.rotations S * η)
  | [] => by
    refine ⟨[], ?_, ?_⟩
    · simp [LIUQSVTSIM.queries, LIUQSVTSIM.cliffordToffoli, LIUQSVTSIM.rotations, Circuit.count,
        tCount_nil]
    · have h := approxOp_nil (N := n + m) (w := w) (B := B)
      simpa [LIUQSVTSIM.rotations, Circuit.count] using h
  | i :: S => by
    obtain ⟨Vi, hci, hai⟩ := compile_instr hc h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ t₁ t₂ t₃ t₄ hη0 hη1 i
    obtain ⟨VS, hcS, haS⟩ := compile_circuit hU S
    have eq₁ := count_cons_real (LIUQSVTSIM.Sym.isQuery (a := a) (n := n)) i S
    have eq₂ := count_cons_real (LIUQSVTSIM.Sym.isCliffordToffoli (a := a) (n := n)) i S
    have eq₃ := count_cons_real (LIUQSVTSIM.Sym.isRotation (a := a) (n := n)) i S
    refine ⟨Vi ++ VS, ?_, ?_⟩
    · rw [tCount_append, Nat.cast_add]
      unfold LIUQSVTSIM.queries LIUQSVTSIM.cliffordToffoli LIUQSVTSIM.rotations at *
      rw [eq₁, eq₂, eq₃]
      refine (add_le_add hci hcS).trans (le_of_eq ?_)
      ring
    · have hnorm : ‖i.eval (LIUQSVTSIM.Sym.mat U)‖ ≤ 1 :=
        (norm_embed_le _ _).trans
          (norm_le_one_of_unitary (LIUQSVTSIM.mat_mem_unitaryGroup hU _ _))
      have hpos : 0 ≤ (LIUQSVTSIM.rotations S : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη0.le
      have h := approxOp_append hai haS hnorm hpos
      have herr : (LIUQSVTSIM.rotations (i :: S) : ℝ) * η =
          η * ind (LIUQSVTSIM.Sym.isRotation i.arity i.gate) + LIUQSVTSIM.rotations S * η := by
        unfold LIUQSVTSIM.rotations
        rw [eq₃]
        ring
      rw [Circuit.eval_cons, herr]
      exact h

end Instr

/-- **The compilation of QSVT circuits** (App. E2, p. 24), under the flagged hypothesis. -/
theorem segmentCompile (hCT : FLAGGED.SingleQubitCliffordTApprox) : SegmentCompile := by
  obtain ⟨c₀, hc⟩ := hCT
  refine ⟨cc c₀, ?_⟩
  intro a n m S U hU B w w₁ w₂ w₃ w₄ q C₁ C₂ C₃ C₄ h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ t₁ t₂ t₃ t₄ η hη0 hη1
  obtain ⟨V, hV1, hV2⟩ :=
    compile_circuit hc h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ t₁ t₂ t₃ t₄ hη0 hη1 hU S
  exact ⟨V, hV1, fun x => hV2 x⟩

end

end QAlgLib.LIUUSYN
