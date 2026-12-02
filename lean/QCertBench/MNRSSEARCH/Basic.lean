import QCertBench.MNRSSEARCH.Statement
import QCertBench.AE.Program
import QCertBench.QUBSIM.Program
import QCertBench.BACKTRACK.Basic

/-!
# MNRSSEARCH: programs, encodings, reflections

* `eval_call`, `eval_callInvA`, `eval_callInvB`: one call is the box on its wires.
* `inner_act`: a unitary keeps inner products.
* `exists_act_eq`: a unitary that maps the encoded walk space into itself maps it onto itself.
* `act_conj`: **a reflection moved by a unitary** (MNRS Proposition 2): if `V` maps `|s_i⟩` to
  `|f_i⟩` and `Z` is `2∑|s_i⟩⟨s_i| − I` on the encoded space, then `V Z V†` is
  `2∑|f_i⟩⟨f_i| − I` there.
-/

namespace QCertBench.MNRSSEARCH

open QCertBench.CIRCUIT QCertBench.Query Matrix
open QCertBench.BACKTRACK (encode IsReflBox)
open scoped InnerProductSpace

noncomputable section

/-! ## Coordinates -/

lemma sum_apply' {ι κ : Type*} [Fintype κ] (s : Finset ι) (f : ι → EuclideanSpace ℂ κ) (p : κ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma single_apply' {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ) (a : ℂ) :
    EuclideanSpace.single i a j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

lemma tensor_add_right {m k : ℕ} (u : State m) (v v' : State k) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

lemma tensor_sub_right {m k : ℕ} (u : State m) (v v' : State k) :
    tensor u (v - v') = tensor u v - tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.sub_apply]
  ring

/-! ## Placing a program on other wires -/

lemma eval_mapWires_prog {ι : Type} {size' : ι → ℕ} {acc : ι → Access} (V : ∀ i, Op (size' i))
    {l w : ℕ} (f : Fin l ↪ Fin w) (P : Program ι size' acc l) :
    Program.eval V (Circuit.mapWires f P) = embed f (Program.eval V P) :=
  AE.eval_mapWires (interp V) f P

/-! ## Calls -/

section Calls

variable {r n : ℕ} (U : ∀ b : Box, Op (size r b))

lemma eval_singleton (i : Instr (MSym r) n) :
    Program.eval U [i] = i.eval (interp U) := by
  rw [AA.Program.eval_cons, AA.Program.eval_nil, one_mul]

lemma eval_call (b : Box) (w : Fin (r + r) ↪ Fin n) :
    Program.eval U [call b w] = embed w (U b) := by
  rw [eval_singleton]
  rfl

lemma eval_callInvA (w : Fin (r + r) ↪ Fin n) :
    Program.eval U [callInvA w] = embed w (U .updA)ᴴ := by
  rw [eval_singleton]
  rfl

lemma eval_callInvB (w : Fin (r + r) ↪ Fin n) :
    Program.eval U [callInvB w] = embed w (U .updB)ᴴ := by
  rw [eval_singleton]
  rfl

lemma instrEval_call (b : Box) (w : Fin (r + r) ↪ Fin n) :
    (call b w).eval (interp U) = embed w (U b) := rfl

lemma instrEval_callInvA (w : Fin (r + r) ↪ Fin n) :
    (callInvA w).eval (interp U) = embed w (U .updA)ᴴ := rfl

lemma instrEval_callInvB (w : Fin (r + r) ↪ Fin n) :
    (callInvB w).eval (interp U) = embed w (U .updB)ᴴ := rfl

/-- Update `A` as an operator on the walk register. -/
def opA (U : ∀ b : Box, Op (size r b)) : Op (r + r) := U .updA

/-- Update `B` as an operator on the walk register. -/
def opB (U : ∀ b : Box, Op (size r b)) : Op (r + r) := U .updB

lemma instrEval_callA (w : Fin (r + r) ↪ Fin n) :
    (call .updA w).eval (interp U) = embed w (opA U) := rfl

lemma instrEval_callB (w : Fin (r + r) ↪ Fin n) :
    (call .updB w).eval (interp U) = embed w (opB U) := rfl

lemma instrEval_callInvA' (w : Fin (r + r) ↪ Fin n) :
    (callInvA w).eval (interp U) = embed w (opA U)ᴴ := rfl

lemma instrEval_callInvB' (w : Fin (r + r) ↪ Fin n) :
    (callInvB w).eval (interp U) = embed w (opB U)ᴴ := rfl

lemma eval_callA (w : Fin (r + r) ↪ Fin n) :
    Program.eval U [call .updA w] = embed w (opA U) := by
  rw [eval_singleton]; rfl

lemma eval_callB (w : Fin (r + r) ↪ Fin n) :
    Program.eval U [call .updB w] = embed w (opB U) := by
  rw [eval_singleton]; rfl

lemma eval_callInvA' (w : Fin (r + r) ↪ Fin n) :
    Program.eval U [callInvA w] = embed w (opA U)ᴴ := by
  rw [eval_singleton]; rfl

lemma eval_callInvB' (w : Fin (r + r) ↪ Fin n) :
    Program.eval U [callInvB w] = embed w (opB U)ᴴ := by
  rw [eval_singleton]; rfl

/-- The set-up as an operator on the walk register. -/
def opS (U : ∀ b : Box, Op (size r b)) : Op (r + r) := U .setup

/-- The check as an operator on the walk register. -/
def opC (U : ∀ b : Box, Op (size r b)) : Op (r + r) := U .check

lemma instrEval_callS (w : Fin (r + r) ↪ Fin n) :
    (call .setup w).eval (interp U) = embed w (opS U) := rfl

lemma instrEval_callC (w : Fin (r + r) ↪ Fin n) :
    (call .check w).eval (interp U) = embed w (opC U) := rfl

lemma calls_ofCircuit (b : Box) (c : Call) (C : Circuit Gate n) :
    Program.calls b c (Program.ofCircuit C : MProgram r n) = 0 := by
  unfold Program.calls Circuit.count Program.ofCircuit
  rw [List.countP_eq_zero]
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  simp

lemma queries_ofCircuit (C : Circuit Gate n) :
    Program.queries (Program.ofCircuit C : MProgram r n) = 0 := by
  unfold Program.queries Circuit.count Program.ofCircuit
  rw [List.countP_eq_zero]
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  simp

lemma calls_append (b : Box) (c : Call) (C₁ C₂ : MProgram r n) :
    Program.calls b c (C₁ ++ C₂) = Program.calls b c C₁ + Program.calls b c C₂ := by
  unfold Program.calls Circuit.count
  rw [List.countP_append]

lemma queries_append (C₁ C₂ : MProgram r n) :
    Program.queries (C₁ ++ C₂) = Program.queries C₁ + Program.queries C₂ := by
  unfold Program.queries Circuit.count
  rw [List.countP_append]

lemma calls_pair (b : Box) (c : Call) (i j : Instr (MSym r) n) :
    Program.calls b c [i, j] = Program.calls b c [i] + Program.calls b c [j] := by
  rw [show [i, j] = [i] ++ [j] from rfl, calls_append]

lemma queries_pair (i j : Instr (MSym r) n) :
    Program.queries [i, j] = Program.queries [i] + Program.queries [j] := by
  rw [show [i, j] = [i] ++ [j] from rfl, queries_append]

lemma calls_cons (b : Box) (c : Call) (i : Instr (MSym r) n) (C : MProgram r n) :
    Program.calls b c (i :: C) = Program.calls b c [i] + Program.calls b c C := by
  rw [← List.singleton_append, calls_append]

lemma queries_cons (i : Instr (MSym r) n) (C : MProgram r n) :
    Program.queries (i :: C) = Program.queries [i] + Program.queries C := by
  rw [← List.singleton_append, queries_append]

lemma calls_call (b b' : Box) (c : Call) (w : Fin (r + r) ↪ Fin n) :
    Program.calls b c [call b' w] = if b' = b ∧ c = Call.fwd then 1 else 0 := by
  cases b <;> cases b' <;> cases c <;> rfl

lemma calls_callInvA (b : Box) (c : Call) (w : Fin (r + r) ↪ Fin n) :
    Program.calls b c [callInvA w] = if b = .updA ∧ c = Call.inv then 1 else 0 := by
  cases b <;> cases c <;> rfl

lemma calls_callInvB (b : Box) (c : Call) (w : Fin (r + r) ↪ Fin n) :
    Program.calls b c [callInvB w] = if b = .updB ∧ c = Call.inv then 1 else 0 := by
  cases b <;> cases c <;> rfl

lemma queries_singleton_call (b : Box) (w : Fin (r + r) ↪ Fin n) :
    Program.queries [call b w] = 1 := by
  simp [Program.queries, Circuit.count, call]

lemma queries_singleton_callInvA (w : Fin (r + r) ↪ Fin n) :
    Program.queries [callInvA w] = 1 := by
  simp [Program.queries, Circuit.count, callInvA]

lemma queries_singleton_callInvB (w : Fin (r + r) ↪ Fin n) :
    Program.queries [callInvB w] = 1 := by
  simp [Program.queries, Circuit.count, callInvB]

end Calls

/-! ## Unitaries -/

section Unitary

variable {n : ℕ}

lemma conjTranspose_mul_self {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) : Vᴴ * V = 1 := by
  rw [← star_eq_conjTranspose]
  exact (mem_unitaryGroup_iff').1 hV

lemma mul_conjTranspose_self {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) : V * Vᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact (mem_unitaryGroup_iff).1 hV

lemma act_conjTranspose_act {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) (φ : State n) :
    act Vᴴ (act V φ) = φ := by
  rw [← AA.act_mul_apply, conjTranspose_mul_self hV, act_one, one_apply_eq_self]

lemma act_act_conjTranspose {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) (φ : State n) :
    act V (act Vᴴ φ) = φ := by
  rw [← AA.act_mul_apply, mul_conjTranspose_self hV, act_one, one_apply_eq_self]

lemma inner_act {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) (φ ψ : State n) :
    ⟪act V φ, act V ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_act,
    act_conjTranspose_act hV]

lemma norm_act {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) (φ : State n) :
    ‖act V φ‖ = ‖φ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_act hV]

end Unitary

/-! ## The encoding -/

section Encode

variable {V : Type} [Fintype V] {q : ℕ} (enc : V ↪ Qubits q)

lemma encode_single [DecidableEq V] (p : V) :
    encode enc (EuclideanSpace.single p (1 : ℂ)) = ket (enc p) := by
  rw [encode, Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma encode_apply_enc (v : EuclideanSpace ℂ V) (p : V) : encode enc v (enc p) = v p := by
  rw [encode, sum_apply', Finset.sum_eq_single p]
  · simp [ket_apply]
  · intro b _ hb
    simp only [PiLp.smul_apply, ket_apply, smul_eq_mul]
    rw [ite_eq_right fun h => hb (enc.injective h).symm, mul_zero]
  · simp

lemma encode_sub (u v : EuclideanSpace ℂ V) : encode enc (u - v) = encode enc u - encode enc v :=
  map_sub (BACKTRACK.encodeL enc) u v

lemma encode_sum {ι : Type*} (t : Finset ι) (f : ι → EuclideanSpace ℂ V) :
    encode enc (∑ i ∈ t, f i) = ∑ i ∈ t, encode enc (f i) :=
  map_sum (BACKTRACK.encodeL enc) f t

lemma encode_injective : Function.Injective (encode enc) :=
  (BACKTRACK.encodeL enc).injective

/-- Reading a state back on the codes in use. -/
def decodeL : State q →ₗ[ℂ] EuclideanSpace ℂ V where
  toFun u := WithLp.toLp 2 fun p => u (enc p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma decodeL_encode (v : EuclideanSpace ℂ V) : decodeL enc (encode enc v) = v := by
  ext p
  exact encode_apply_enc enc v p

/-- **A unitary that maps the encoded space into itself maps it onto itself** (finite dimension). -/
lemma exists_act_eq {U : Op q} (hU : U ∈ unitaryGroup (Qubits q) ℂ)
    (hpres : ∀ v, ∃ w, act U (encode enc v) = encode enc w) (w : EuclideanSpace ℂ V) :
    ∃ v, act U (encode enc v) = encode enc w := by
  let L : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V :=
    decodeL enc ∘ₗ (act U).toLinearMap ∘ₗ (BACKTRACK.encodeL enc).toLinearMap
  have hL : ∀ v, encode enc (L v) = act U (encode enc v) := by
    intro v
    obtain ⟨w', hw'⟩ := hpres v
    show encode enc (decodeL enc (act U (encode enc v))) = _
    rw [hw', decodeL_encode]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : act U (encode enc v) = 0 := by rw [← hL, hv]; exact (BACKTRACK.encodeL enc).map_zero
    have h2 : encode enc v = 0 := by
      rw [← act_conjTranspose_act hU (encode enc v), h1, map_zero]
    have h3 : ‖v‖ = 0 := by rw [← BACKTRACK.norm_encode enc, h2, norm_zero]
    exact norm_eq_zero.1 h3
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.1 hinj) w
  exact ⟨v, by rw [← hL, hv]⟩

/-- The inverse of such a unitary maps the encoded space into itself. -/
lemma exists_act_conjTranspose {U : Op q} (hU : U ∈ unitaryGroup (Qubits q) ℂ)
    (hpres : ∀ v, ∃ w, act U (encode enc v) = encode enc w) (w : EuclideanSpace ℂ V) :
    ∃ v, act Uᴴ (encode enc w) = encode enc v := by
  obtain ⟨v, hv⟩ := exists_act_eq enc hU hpres w
  exact ⟨v, by rw [← hv, act_conjTranspose_act hU]⟩

/-- `2∑_i |u_i⟩⟨u_i| − I`. -/
def reflSum {ι : Type*} [Fintype ι] (u : ι → EuclideanSpace ℂ V) (v : EuclideanSpace ℂ V) :
    EuclideanSpace ℂ V :=
  (2 : ℂ) • ∑ i, ⟪u i, v⟫_ℂ • u i - v

/-- **A reflection moved by a unitary** (MNRS Proposition 2): `V (2∑|s_i⟩⟨s_i| − I) V†` is
`2∑|f_i⟩⟨f_i| − I` on the encoded space when `V|s_i⟩ = |f_i⟩` and `V` maps the space into itself. -/
lemma act_conj {ι : Type*} [Fintype ι] {W Z : Op q} (hW : W ∈ unitaryGroup (Qubits q) ℂ)
    (hpres : ∀ v, ∃ w, act W (encode enc v) = encode enc w) (s f : ι → EuclideanSpace ℂ V)
    (hZ : ∀ v, act Z (encode enc v) = encode enc (reflSum s v))
    (hmap : ∀ i, act W (encode enc (s i)) = encode enc (f i)) (v : EuclideanSpace ℂ V) :
    act (W * Z * Wᴴ) (encode enc v) = encode enc (reflSum f v) := by
  obtain ⟨w, hw⟩ := exists_act_eq enc hW hpres v
  have hinv : act Wᴴ (encode enc v) = encode enc w := by
    rw [← hw, act_conjTranspose_act hW]
  have hin : ∀ i, ⟪s i, w⟫_ℂ = ⟪f i, v⟫_ℂ := by
    intro i
    rw [← BACKTRACK.inner_encode enc, ← BACKTRACK.inner_encode enc, ← hmap, ← hw, inner_act hW]
  rw [AA.act_mul_apply, AA.act_mul_apply, hinv, hZ, reflSum, encode_sub, BACKTRACK.encode_smul,
    encode_sum, map_sub, map_smul, map_sum, hw, reflSum, encode_sub, BACKTRACK.encode_smul,
    encode_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BACKTRACK.encode_smul, map_smul, hmap, hin, BACKTRACK.encode_smul]

end Encode

end

end QCertBench.MNRSSEARCH
