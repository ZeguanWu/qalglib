import QAlgLib.BOOLORCL.Statement
import QAlgLib.CTMODEL.Gates

/-!
# BOOLORCL: reversible classical programs over Clifford+T (proof)

Every program of the construction except the two Hadamard gates of the kickback permutes basis
states: `X`, `CNOT` and the Toffoli gate (item `CTMODEL`'s `ctX`, `ctCNOT`, `ctToffoli`) each change
one bit. `ActsBy C F` says that the program `C` maps `|y⟩` to `|F y⟩` for every basis label `y`.

* `ActsBy.append`, `actsBy_nil`: sequential composition and the empty program.
* `actsBy_ctX`, `actsBy_ctCNOT`, `actsBy_ctToffoli`: the three gates on distinct wires.
* `actsBy_flatMap`: one gate per wire of a list of distinct target wires, each XORing into its
  target a bit that no target changes.
* `xorFan f pat`: `CNOT` gates from the flag wire `f` to the wires where the pattern `pat` is `1`;
  it XORs `y_f · pat` into the register (`actsBy_xorFan`) and has no `T` gate.
* `toffFan f src ws`: Toffoli gates with controls `f`, `src w` and target `w`, for the wires `w` of
  `ws` (`actsBy_toffFan`); `7` T gates each.
-/

namespace QAlgLib.BOOLORCL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

variable {N : ℕ}

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-! ## Programs acting on basis labels -/

/-- **The program `C` acts on basis states by the map `F`**: `C|y⟩ = |F y⟩` for every `y`. -/
def ActsBy (C : Program N) (F : Qubits N → Qubits N) : Prop :=
  ∀ y, act (progOp C) (ket y) = ket (F y)

lemma ActsBy.append {C₁ C₂ : Program N} {F₁ F₂ : Qubits N → Qubits N} (h₁ : ActsBy C₁ F₁)
    (h₂ : ActsBy C₂ F₂) : ActsBy (C₁ ++ C₂) (fun y => F₂ (F₁ y)) := fun y => by
  rw [progOp_append, AA.act_mul_apply, h₁, h₂]

lemma ActsBy.congr {C : Program N} {F G : Qubits N → Qubits N} (h : ActsBy C F)
    (hFG : ∀ y, F y = G y) : ActsBy C G := fun y => by
  rw [h, hFG]

lemma actsBy_nil : ActsBy ([] : Program N) (fun y => y) := fun y => by
  rw [progOp_nil, act_one]
  rfl

/-- `X` on the wire `a` flips its bit. -/
lemma actsBy_ctX (a : Fin N) : ActsBy (ctX a) (fun y => Function.update y a (y a + 1)) := fun y => by
  rw [progOp_ctX, show (op1 pauliXMat : Op 1) = Gate.X.mat from rfl, AA.act_X_wire]
  congr 2
  have : ∀ b : Fin 2, 1 - b = b + 1 := by decide
  exact this _

/-- `CNOT` with control `s` and target `t ≠ s`. -/
lemma actsBy_ctCNOT {s t : Fin N} (h : s ≠ t) :
    ActsBy (ctCNOT s t) (fun y => Function.update y t (y t + y s)) :=
  act_ctCNOT h

/-- The Toffoli gate with controls `a`, `b` and target `t`, on distinct wires. -/
lemma actsBy_ctToffoli {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ActsBy (ctToffoli a b t) (fun y => Function.update y t (y t + y a * y b)) := fun y => by
  rw [progOp_ctToffoli, MCGATE.act_ncToffoli_ket hab hat hbt]

/-! ## One gate per target wire -/

/-- **Gates on a list of distinct target wires**: if the program `G w` XORs the bit `g w y` into
the wire `w` and changes nothing else, and no `g w` reads a target wire, then the programs `G w`
for the wires `w` of the list, one after the other, XOR `g w y` into each of them. -/
lemma actsBy_flatMap (G : Fin N → Program N) (g : Fin N → Qubits N → Fin 2) :
    ∀ ws : List (Fin N), ws.Nodup →
      (∀ w ∈ ws, ActsBy (G w) (fun y => Function.update y w (y w + g w y))) →
      (∀ w ∈ ws, ∀ w' ∈ ws, ∀ y v, g w (Function.update y w' v) = g w y) →
      ActsBy (ws.flatMap G) (fun y w => y w + if w ∈ ws then g w y else 0)
  | [], _, _, _ => actsBy_nil.congr fun y => by
    funext w
    simp
  | w₀ :: ws, hnd, hG, hg => by
    rw [List.nodup_cons] at hnd
    have ih := actsBy_flatMap G g ws hnd.2 (fun w hw => hG w (List.mem_cons_of_mem _ hw))
      (fun w hw w' hw' => hg w (List.mem_cons_of_mem _ hw) w' (List.mem_cons_of_mem _ hw'))
    rw [List.flatMap_cons]
    refine ((hG w₀ List.mem_cons_self).append ih).congr fun y => ?_
    funext w
    by_cases hw : w = w₀
    · subst hw
      simp [hnd.1]
    · by_cases hws : w ∈ ws
      · rw [hg w (List.mem_cons_of_mem _ hws) w₀ List.mem_cons_self]
        simp [hw, hws]
      · simp [hw, hws]

lemma tCount_flatMap_const (G : Fin N → Program N) (c : ℕ) :
    ∀ ws : List (Fin N), (∀ w ∈ ws, tCount (G w) = c) → tCount (ws.flatMap G) = ws.length * c
  | [], _ => by simp [tCount_nil]
  | w :: ws, h => by
    rw [List.flatMap_cons, tCount_append, h w List.mem_cons_self,
      tCount_flatMap_const G c ws (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')),
      List.length_cons]
    ring

/-! ## CNOT fans -/

/-- **A CNOT fan**: `CNOT` gates from the flag wire `f` to every wire where the pattern `pat` is
`1`. -/
def xorFan (f : Fin N) (pat : Qubits N) : Program N :=
  ((List.finRange N).filter fun w => pat w = 1).flatMap fun w => ctCNOT f w

/-- **The CNOT fan XORs `y_f · pat`** into the register, when the flag wire is not a target. -/
lemma actsBy_xorFan (f : Fin N) (pat : Qubits N) (hf : pat f = 0) :
    ActsBy (xorFan f pat) (fun y w => y w + y f * pat w) := by
  have hne : ∀ w, pat w = 1 → f ≠ w := fun w hw h => by
    subst h
    rw [hf] at hw
    exact absurd hw (by decide)
  refine (actsBy_flatMap (fun w => ctCNOT f w) (fun _ y => y f) _
    ((List.nodup_finRange N).filter _) (fun w hw => actsBy_ctCNOT (hne w ?_))
    (fun w _ w' hw' y v => Function.update_of_ne (hne w' ?_) v y)).congr fun y => ?_
  · simpa using hw
  · simpa using hw'
  · funext w
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    rcases fin2_cases (pat w) with hp | hp <;> simp [hp]

lemma tCount_xorFan (f : Fin N) (pat : Qubits N) : tCount (xorFan f pat) = 0 := by
  rw [xorFan, tCount_flatMap_const _ 0 _ fun w _ => tCount_ctCNOT f w, mul_zero]

/-! ## Toffoli fans -/

/-- **A Toffoli fan**: for each wire `w` of `ws`, a Toffoli gate with controls `f`, `src w` and
target `w`. -/
def toffFan (f : Fin N) (src : Fin N → Fin N) (ws : List (Fin N)) : Program N :=
  ws.flatMap fun w => ctToffoli f (src w) w

/-- **The Toffoli fan XORs `y_f · y_{src w}` into each target `w`**, when the targets are
distinct, the flag is not a target, and each source is neither a target nor the flag. -/
lemma actsBy_toffFan (f : Fin N) (src : Fin N → Fin N) (ws : List (Fin N)) (hnd : ws.Nodup)
    (hf : f ∉ ws) (hsrc : ∀ w ∈ ws, src w ∉ ws ∧ src w ≠ f) :
    ActsBy (toffFan f src ws) (fun y w => y w + if w ∈ ws then y f * y (src w) else 0) := by
  refine actsBy_flatMap (fun w => ctToffoli f (src w) w) (fun w y => y f * y (src w)) ws hnd
    (fun w hw => actsBy_ctToffoli (Ne.symm (hsrc w hw).2) (fun h => hf (by rw [h]; exact hw))
      (fun h => (hsrc w hw).1 (by rw [h]; exact hw))) ?_
  intro w hw w' hw' y v
  have h1 : f ≠ w' := fun h => hf (by rw [h]; exact hw')
  have h2 : src w ≠ w' := fun h => (hsrc w hw).1 (by rw [h]; exact hw')
  simp only [Function.update_of_ne h1, Function.update_of_ne h2]

lemma tCount_toffFan (f : Fin N) (src : Fin N → Fin N) (ws : List (Fin N)) :
    tCount (toffFan f src ws) = ws.length * 7 :=
  tCount_flatMap_const _ 7 ws fun w _ => tCount_ctToffoli f (src w) w

end

end QAlgLib.BOOLORCL
