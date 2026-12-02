import QCertBench.ARITH.Basic

/-!
# ARITH: the reversible circuit of a Boolean circuit

The construction of Lin Lin §1.7 ("the key idea is to store all intermediate steps of the
computation") with de Wolf's Toffoli gate (§2.1.2), for a Boolean circuit `c` with `n` inputs,
`m` outputs and `g` gates. The register is input (`n` wires), output (`m` wires) and workspace
(`g` wires), as in de Wolf §7.4.
* `compile`: node `j` of the circuit lives on the wire `nodeW j` (an input wire, or the workspace
  wire of the gate). Gate by gate, in the circuit's order, `gadget` XORs the gate's value into its
  own workspace wire, which starts at `0` (`act_compile`). At most `3g` gates.
* `copyOut`: one CNOT per output copies the output node's bit into the output register
  (`act_copyOut`). At most `m` gates.
* `revCircuit c` maps `|x, 0, 0⟩` to `|x, f(x), garbage(x)⟩`, where the garbage is the bits of
  all gate nodes (`act_revCircuit`), with at most `3g + m` gates (`length_revCircuit_le`), all of
  them `X`, `CNOT` or Toffoli. This proves `ReversibleSimulation` with `C = 3`.
-/

namespace QCertBench.ARITH

open QCertBench.CIRCUIT QCertBench.AA Matrix

noncomputable section

variable {N : ℕ}

/-! ## The bits of the nodes -/

/-- The input nodes hold the input. -/
lemma BoolGates.values_castAdd {n : ℕ} :
    ∀ {g : ℕ} (gs : BoolGates n g) (x : Qubits n) (i : Fin n), gs.values x (Fin.castAdd g i) = x i
  | _, .nil, _, _ => rfl
  | _, @BoolGates.snoc _ g gs G, x, i => by
    show @Fin.snoc (n + g) (fun _ => Fin 2) (gs.values x) (G.eval (gs.values x))
      (Fin.castSucc (Fin.castAdd g i)) = x i
    rw [Fin.snoc_castSucc]
    exact BoolGates.values_castAdd gs x i

/-! ## The gates, made reversible one by one -/

/-- The reversible version of the gates `gs`, node `j` on the wire `ν j`: in the circuit's order,
each gate's gadget XORs its value into the wire of its own node. -/
def compile {n : ℕ} : {g : ℕ} → BoolGates n g → (Fin (n + g) → Fin N) → Circuit Gate N
  | _, .nil, _ => []
  | _, @BoolGates.snoc _ g gs G, ν =>
    compile gs (fun j => ν (Fin.castSucc j)) ++
      gadget (fun j => ν (Fin.castSucc j)) (ν (Fin.last (n + g))) G

lemma length_compile_le {n : ℕ} :
    ∀ {g : ℕ} (gs : BoolGates n g) (ν : Fin (n + g) → Fin N), (compile gs ν).length ≤ 3 * g
  | _, .nil, _ => by simp [compile]
  | _, @BoolGates.snoc _ g gs G, ν => by
    show (compile gs (fun j => ν (Fin.castSucc j)) ++
      gadget (fun j => ν (Fin.castSucc j)) (ν (Fin.last (n + g))) G).length ≤ 3 * (g + 1)
    rw [List.length_append]
    have h1 := length_compile_le gs (fun j => ν (Fin.castSucc j))
    have h2 := length_gadget_le (fun j => ν (Fin.castSucc j)) (ν (Fin.last (n + g))) G
    omega

lemma inGateSet_of_mem_compile {n : ℕ} :
    ∀ {g : ℕ} (gs : BoolGates n g) (ν : Fin (n + g) → Fin N) {i : Instr Gate N},
      i ∈ compile gs ν → InGateSet i
  | _, .nil, _, _, hi => by simp [compile] at hi
  | _, @BoolGates.snoc _ g gs G, ν, i, hi => by
    change i ∈ compile gs (fun j => ν (Fin.castSucc j)) ++
      gadget (fun j => ν (Fin.castSucc j)) (ν (Fin.last (n + g))) G at hi
    rcases List.mem_append.1 hi with hi | hi
    · exact inGateSet_of_mem_compile gs _ hi
    · exact inGateSet_of_mem_gadget _ _ G hi

/-- **The gates, made reversible.** If the node wires `ν` are distinct, the input nodes' wires
hold `x` and the gate nodes' wires hold `0`, the compiled gates write the bit of every node onto
its wire (`Function.extend ν v y` is `y` with wire `ν j` set to `v j`) and change nothing else. -/
lemma act_compile {n : ℕ} :
    ∀ {g : ℕ} (gs : BoolGates n g) (ν : Fin (n + g) → Fin N), Function.Injective ν →
      ∀ (x : Qubits n) (y : Qubits N), (∀ i : Fin n, y (ν (Fin.castAdd g i)) = x i) →
        (∀ k : Fin g, y (ν (Fin.natAdd n k)) = 0) →
        act (Circuit.eval (fun _ s => s.mat) (compile gs ν)) (ket y) =
          ket (Function.extend ν (gs.values x) y)
  | _, .nil, ν, hν, x, y, hx, _ => by
    rw [compile, Circuit.eval_nil, act_one, one_apply_eq_self]
    congr 1
    funext z
    by_cases hz : ∃ j, ν j = z
    · obtain ⟨j, rfl⟩ := hz
      rw [hν.extend_apply]
      exact hx j
    · rw [Function.extend_apply' _ _ _ hz]
  | _, @BoolGates.snoc _ g gs G, ν, hν, x, y, hx, hy => by
    set ν' : Fin (n + g) → Fin N := fun j => ν (Fin.castSucc j) with hν'def
    set t := ν (Fin.last (n + g)) with htdef
    have hν' : Function.Injective ν' := hν.comp (Fin.castSucc_injective _)
    have ht : ∀ j, ν' j ≠ t := fun j => hν.ne (Fin.castSucc_lt_last j).ne
    have hcomp := act_compile gs ν' hν' x y (fun i => hx i) (fun k => hy (Fin.castSucc k))
    show act (Circuit.eval _ (compile gs ν' ++ gadget ν' t G)) (ket y) = _
    rw [act_append_ket, hcomp, act_gadget ν' t ht]
    set v := gs.values x with hvdef
    set y₁ := Function.extend ν' v y with hy₁def
    have hy₁ν : y₁ ∘ ν' = v := funext fun j => hν'.extend_apply v y j
    have hy₁t : y₁ t = 0 := by
      rw [hy₁def, Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => ht j hj, htdef,
        ← Fin.natAdd_last]
      exact hy (Fin.last g)
    rw [hy₁ν, hy₁t, zero_add]
    show _ = ket (Function.extend ν (@Fin.snoc (n + g) (fun _ => Fin 2) v (G.eval v)) y)
    congr 1
    funext z
    by_cases hz : ∃ j, ν j = z
    · obtain ⟨j, rfl⟩ := hz
      rw [hν.extend_apply]
      rcases Fin.eq_castSucc_or_eq_last (n := n + g) j with ⟨j', rfl⟩ | rfl
      · rw [Function.update_of_ne (ht j'), Fin.snoc_castSucc]
        exact hν'.extend_apply v y j'
      · rw [Fin.snoc_last]
        exact Function.update_self _ _ _
    · have hzt : z ≠ t := fun h => hz ⟨Fin.last (n + g), h.symm⟩
      rw [Function.update_of_ne hzt, Function.extend_apply' _ _ _ hz, hy₁def]
      exact Function.extend_apply' v y z fun ⟨j, hj⟩ => hz ⟨Fin.castSucc j, hj⟩

/-! ## Copying the outputs -/

/-- One CNOT per element `j` of `l`, from the wire `src j` to the wire `dst j`. -/
def copyOut {m : ℕ} (src dst : Fin m → Fin N) : List (Fin m) → Circuit Gate N
  | [] => []
  | j :: l => cnotC (src j) (dst j) ++ copyOut src dst l

lemma length_copyOut_le {m : ℕ} (src dst : Fin m → Fin N) :
    ∀ l : List (Fin m), (copyOut src dst l).length ≤ l.length
  | [] => le_rfl
  | j :: l => by
    rw [copyOut, List.length_append, List.length_cons]
    have h1 := length_cnotC_le (src j) (dst j)
    have h2 := length_copyOut_le src dst l
    omega

lemma inGateSet_of_mem_copyOut {m : ℕ} (src dst : Fin m → Fin N) :
    ∀ (l : List (Fin m)) {i : Instr Gate N}, i ∈ copyOut src dst l → InGateSet i
  | [], _, hi => by simp [copyOut] at hi
  | j :: l, i, hi => by
    rw [copyOut] at hi
    rcases List.mem_append.1 hi with hi | hi
    · exact inGateSet_of_mem_cnotC hi
    · exact inGateSet_of_mem_copyOut src dst l hi

/-- **Copying.** If the targets are distinct and no source is a target, the CNOTs XOR the bit of
`src j` into `dst j` for every `j ∈ l`, and change nothing else. -/
lemma act_copyOut {m : ℕ} (src dst : Fin m → Fin N) (hdst : Function.Injective dst)
    (hsd : ∀ i j, src i ≠ dst j) :
    ∀ l : List (Fin m), l.Nodup → ∀ y : Qubits N,
      act (Circuit.eval (fun _ s => s.mat) (copyOut src dst l)) (ket y) =
        ket (fun z => y z + Function.extend dst (fun j => if j ∈ l then y (src j) else 0) 0 z)
  | [], _, y => by
    rw [copyOut, Circuit.eval_nil, act_one, one_apply_eq_self]
    congr 1
    funext z
    by_cases hz : ∃ j, dst j = z
    · obtain ⟨j, rfl⟩ := hz
      rw [hdst.extend_apply]
      simp
    · rw [Function.extend_apply' _ _ _ hz]
      simp
  | j :: l, hl, y => by
    rw [List.nodup_cons] at hl
    rw [copyOut, act_append_ket, act_cnotC (hsd j j), act_copyOut src dst hdst hsd l hl.2]
    have hsrc : ∀ i, Function.update y (dst j) (y (dst j) + y (src j)) (src i) = y (src i) :=
      fun i => Function.update_of_ne (hsd i j) _ _
    simp only [hsrc]
    congr 1
    funext z
    by_cases hz : ∃ j', dst j' = z
    · obtain ⟨j', rfl⟩ := hz
      rw [hdst.extend_apply, hdst.extend_apply]
      by_cases hj : j' = j
      · subst hj
        simp [hl.1]
      · rw [Function.update_of_ne (hdst.ne hj)]
        simp [hj]
    · rw [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hz,
        Function.update_of_ne fun h => hz ⟨j, h.symm⟩]

/-! ## The whole circuit -/

section Whole

variable {n m g : ℕ}

/-- The wire of node `j`: input node `i` is input wire `i`, gate node `n + k` is workspace wire
`k`. -/
def nodeW (n m g : ℕ) : Fin (n + g) → Fin (n + m + g) :=
  Fin.append (fun i => Fin.castAdd g (Fin.castAdd m i)) (fun k => Fin.natAdd (n + m) k)

/-- Output wire `j`. -/
def outW (n m g : ℕ) (j : Fin m) : Fin (n + m + g) :=
  Fin.castAdd g (Fin.natAdd n j)

lemma nodeW_castAdd (i : Fin n) : nodeW n m g (Fin.castAdd g i) = Fin.castAdd g (Fin.castAdd m i) :=
  Fin.append_left _ _ i

lemma nodeW_natAdd (k : Fin g) : nodeW n m g (Fin.natAdd n k) = Fin.natAdd (n + m) k :=
  Fin.append_right _ _ k

lemma nodeW_injective : Function.Injective (nodeW n m g) := by
  intro j j' h
  induction j using Fin.addCases with
  | left i =>
    induction j' using Fin.addCases with
    | left i' =>
      rw [nodeW_castAdd, nodeW_castAdd] at h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    | right k' =>
      rw [nodeW_castAdd, nodeW_natAdd] at h
      exact absurd h (castAdd_ne_natAdd _ _)
  | right k =>
    induction j' using Fin.addCases with
    | left i' =>
      rw [nodeW_natAdd, nodeW_castAdd] at h
      exact absurd h.symm (castAdd_ne_natAdd _ _)
    | right k' =>
      rw [nodeW_natAdd, nodeW_natAdd] at h
      exact Fin.ext (by simpa using congrArg Fin.val h)

lemma outW_injective : Function.Injective (outW n m g) := by
  intro j j' h
  exact Fin.ext (by simpa [outW] using congrArg Fin.val h)

lemma outW_ne_castAdd (j : Fin m) (i : Fin n) :
    outW n m g j ≠ Fin.castAdd g (Fin.castAdd m i) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [outW, Fin.val_castAdd, Fin.val_natAdd] at h'
  have := i.isLt
  omega

lemma outW_ne_natAdd (j : Fin m) (k : Fin g) : outW n m g j ≠ Fin.natAdd (n + m) k :=
  castAdd_ne_natAdd _ _

lemma nodeW_ne_outW (j : Fin (n + g)) (j' : Fin m) : nodeW n m g j ≠ outW n m g j' := by
  induction j using Fin.addCases with
  | left i => rw [nodeW_castAdd]; exact (outW_ne_castAdd j' i).symm
  | right k => rw [nodeW_natAdd]; exact (outW_ne_natAdd j' k).symm

/-- The reversible circuit of a Boolean circuit: its gates, made reversible on the workspace,
then a copy of each output node into the output register. -/
def revCircuit (c : BoolCircuit n m g) : Circuit Gate (n + m + g) :=
  compile c.gates (nodeW n m g) ++
    copyOut (fun j => nodeW n m g (c.out j)) (outW n m g) (List.finRange m)

/-- The garbage left in the workspace: the bits of the gate nodes. -/
def garbage (c : BoolCircuit n m g) (x : Qubits n) : Qubits g :=
  fun k => c.gates.values x (Fin.natAdd n k)

lemma length_revCircuit_le (c : BoolCircuit n m g) : (revCircuit c).length ≤ 3 * g + m := by
  rw [revCircuit, List.length_append]
  have h1 := length_compile_le c.gates (nodeW n m g)
  have h2 := length_copyOut_le (fun j => nodeW n m g (c.out j)) (outW n m g) (List.finRange m)
  rw [List.length_finRange] at h2
  omega

lemma inGateSet_of_mem_revCircuit (c : BoolCircuit n m g) {i : Instr Gate (n + m + g)}
    (hi : i ∈ revCircuit c) : InGateSet i := by
  rw [revCircuit] at hi
  rcases List.mem_append.1 hi with hi | hi
  · exact inGateSet_of_mem_compile _ _ hi
  · exact inGateSet_of_mem_copyOut _ _ _ hi

/-- **The reversible circuit computes `f` with garbage:** `|x, 0, 0⟩ ↦ |x, f(x), garbage(x)⟩`. -/
theorem act_revCircuit (c : BoolCircuit n m g) (x : Qubits n) :
    act (Circuit.eval (fun _ s => s.mat) (revCircuit c))
        (ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits g))) =
      ket (Fin.append (Fin.append x (c.eval x)) (garbage c x)) := by
  set y₀ : Qubits (n + m + g) := Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits g)
    with hy₀def
  have hx : ∀ i : Fin n, y₀ (nodeW n m g (Fin.castAdd g i)) = x i := by
    intro i
    rw [nodeW_castAdd, hy₀def, Fin.append_left, Fin.append_left]
  have hz : ∀ k : Fin g, y₀ (nodeW n m g (Fin.natAdd n k)) = 0 := by
    intro k
    rw [nodeW_natAdd, hy₀def, Fin.append_right]
    rfl
  rw [revCircuit, act_append_ket, act_compile c.gates _ nodeW_injective x y₀ hx hz,
    act_copyOut _ _ outW_injective (fun i j => nodeW_ne_outW _ j) _ (List.nodup_finRange m)]
  set y₁ := Function.extend (nodeW n m g) (c.gates.values x) y₀ with hy₁def
  have hy₁ν : ∀ j, y₁ (nodeW n m g j) = c.gates.values x j :=
    fun j => nodeW_injective.extend_apply _ _ j
  congr 1
  funext z
  induction z using Fin.addCases with
  | left z' =>
    induction z' using Fin.addCases with
    | left i =>
      rw [← nodeW_castAdd, hy₁ν, BoolGates.values_castAdd, nodeW_castAdd,
        Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => outW_ne_castAdd j i hj,
        Fin.append_left, Fin.append_left, Pi.zero_apply, add_zero]
    | right j =>
      have hout : Function.extend (outW n m g)
          (fun j => if j ∈ List.finRange m then y₁ (nodeW n m g (c.out j)) else 0) 0
          (Fin.castAdd g (Fin.natAdd n j)) =
            if j ∈ List.finRange m then y₁ (nodeW n m g (c.out j)) else 0 :=
        outW_injective.extend_apply _ _ j
      have hy₁ : y₁ (Fin.castAdd g (Fin.natAdd n j)) = 0 := by
        rw [hy₁def, Function.extend_apply' _ _ _ fun ⟨j', hj'⟩ => nodeW_ne_outW j' j hj',
          hy₀def, Fin.append_left, Fin.append_right]
        rfl
      rw [hout, hy₁, ite_eq_left (List.mem_finRange j), hy₁ν, zero_add, Fin.append_left,
        Fin.append_right]
      rfl
  | right k =>
    rw [← nodeW_natAdd, hy₁ν, nodeW_natAdd,
      Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => outW_ne_natAdd j k hj,
      Fin.append_right, Pi.zero_apply, add_zero]
    rfl

end Whole

/-- **Claim `ReversibleSimulation`**, with the constant `C = 3`: the circuit `revCircuit c` has
`3g + m ≤ 3(g + m)` gates or fewer, and a workspace of `g` qubits. -/
theorem reversible_simulation : ReversibleSimulation := by
  refine ⟨3, fun n m g c => ⟨g, revCircuit c, garbage c, fun i hi => ?_, ?_, act_revCircuit c⟩⟩
  · exact inGateSet_of_mem_revCircuit c hi
  · have h := length_revCircuit_le c
    show (revCircuit c).length ≤ 3 * (g + m)
    omega

end

end QCertBench.ARITH
