import QAlgLib.CTADAPTIVE.Identity
import QAlgLib.CTADAPTIVE.Reduce
import QAlgLib.ARITH.Construction
import QAlgLib.QPE.Run

/-!
# CTADAPTIVE: Claim 4.11 and the main theorem

GKW24 p. 26: the reduction of Claim 4.5, run on `I ⊗ 𝒜` and the input `|ι⟩`, gives a circuit `𝒞'` with
(72), `𝒞'(|ι⟩|T⟩^{⊗t}|0^a⟩) = |φ⟩|0^{t+a}⟩`. Fact 4.10 bounds its error and (54) its number of magic
states. "`n` single-qubit Hadamard gates and `n` CNOTs" (`bellCircuit`) make `|ι⟩` from `|0^{2n}⟩`
(`act_bellCircuit`), and `𝒞` runs them before `𝒞'`.

`statement` is the main theorem of the item.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST
open QAlgLib.PAULI (CliffordGate cliffordMat cliffordOp)

noncomputable section

variable {n t : ℕ}

/-! ### The circuit for the maximally entangled state -/

/-- The Hadamards, as letters of item `PAULI`'s Clifford circuits. -/
def hadamardLetters (l : List (Fin n)) : Circuit CliffordGate n :=
  l.map fun i => ⟨.H, QFT.wire1 i⟩

/-- A CNOT from wire `i` of the first register to wire `i` of the second one, for `i` in `l`. -/
def copyLetters (l : List (Fin n)) : Circuit CliffordGate (n + n) :=
  l.map fun i => ⟨.CNOT, ⟨![Fin.castAdd n i, Fin.natAdd n i],
    ARITH.injective_vec2 (castAdd_ne_natAdd i i)⟩⟩

/-- The circuit for `|ι⟩` (p. 26): `n` Hadamards on the first register and then `n` CNOTs. -/
def bellCircuit (n : ℕ) : Circuit CliffordGate (n + n) :=
  Circuit.mapWires (Fin.castAddEmb n) (hadamardLetters (List.finRange n)) ++
    copyLetters (List.finRange n)

lemma eval_hadamardLetters : ∀ l : List (Fin n),
    cliffordOp (hadamardLetters l) = Circuit.eval (fun _ g => Gate.mat g) (l.map QFT.hInstr)
  | [] => rfl
  | i :: l => by
    change cliffordOp (hadamardLetters l) * _ = Circuit.eval _ (l.map QFT.hInstr) * _
    rw [eval_hadamardLetters l]
    rfl

lemma eval_copyLetters : ∀ l : List (Fin n), cliffordOp (copyLetters l) =
    Circuit.eval (fun _ g => Gate.mat g) (ARITH.copyOut (Fin.castAdd n) (Fin.natAdd n) l)
  | [] => rfl
  | i :: l => by
    rw [ARITH.copyOut, ARITH.cnotC, dite_eq_right (castAdd_ne_natAdd i i)]
    change cliffordOp (copyLetters l) * _ =
      Circuit.eval _ (ARITH.copyOut (Fin.castAdd n) (Fin.natAdd n) l) * _
    rw [eval_copyLetters l]
    rfl

/-- A circuit on the first register of a product state. -/
lemma act_mapWires_castAdd {m b : ℕ} (C : Circuit CliffordGate m) (φ : State m) (τ : State b) :
    act (cliffordOp (Circuit.mapWires (Fin.castAddEmb b) C)) (tensor φ τ) =
      tensor (act (cliffordOp C) φ) τ := by
  rw [cliffordOp, Circuit.eval_mapWires_castAdd, act_reindex_kronecker, act_one, one_apply_eq_self]

/-- The CNOTs copy a basis state. -/
lemma act_copyLetters (x : Qubits n) :
    act (cliffordOp (copyLetters (List.finRange n))) (tensor (ket x) (ket 0)) =
      tensor (ket x) (ket x) := by
  rw [eval_copyLetters, tensor_ket, tensor_ket,
    ARITH.act_copyOut _ _ (Fin.natAdd_injective n n) castAdd_ne_natAdd _ (List.nodup_finRange n)]
  congr 1
  funext z
  refine Fin.addCases (fun i => ?_) (fun j => ?_) z
  · rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => castAdd_ne_natAdd i j hj.symm, Pi.zero_apply,
      add_zero, Fin.append_left, Fin.append_left]
  · rw [(Fin.natAdd_injective n n).extend_apply, ite_eq_left (List.mem_finRange j),
      Fin.append_left, Fin.append_right, Fin.append_right, Pi.zero_apply, zero_add]

/-- **The circuit for (73)**: it sends `|0^{2n}⟩` to `|ι⟩`. -/
theorem act_bellCircuit (n : ℕ) :
    act (cliffordOp (bellCircuit n)) (ket (0 : Qubits (n + n))) = iota n := by
  have h0 : ket (0 : Qubits (n + n)) = tensor (ket 0) (ket 0) := by
    rw [tensor_ket]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl
  have h1 : act (cliffordOp (hadamardLetters (List.finRange n))) (ket 0) =
      ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ • ∑ x : Qubits n, ket x := by
    rw [eval_hadamardLetters]
    exact QPE.act_hadamards_zero
  have h2 : tensor (∑ x : Qubits n, ket x) (ket (0 : Qubits n)) = ∑ x, tensor (ket x) (ket 0) := by
    ext z
    simp only [tensor_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
  rw [bellCircuit, cliffordOp, Circuit.eval_append, AA.act_mul_apply, h0]
  change act (cliffordOp (copyLetters (List.finRange n)))
    (act (cliffordOp (Circuit.mapWires _ (hadamardLetters (List.finRange n)))) _) = _
  rw [act_mapWires_castAdd, h1, tensor_smul_left, h2, map_smul, map_sum]
  simp only [act_copyLetters]
  rfl

/-! ### Claim 4.11 -/

/-- **Claim 4.11**. -/
theorem claim_4_11 : Claim_4_11 := fun n a 𝒜 U ε t h hU hε hI ht => by
  have hι : ‖iota n‖ = 1 := by
    rw [iota_eq_choiState]
    exact norm_choiState (one_mem _)
  obtain ⟨h1, h2⟩ := eq54 n a n 𝒜 h
  obtain ⟨a', 𝒞, φ, hφ, hm, hd⟩ := reduction h1 hι (norm_choiState hU) hε
    (fact_4_10 n a 𝒜 U ε h hU hI)
    (le_iSup₂ (f := fun (ρ : Op (n + n)) (_ : IsDensity ρ) => (𝒜.idTensor n).expT ρ)
      (ketbra (iota n)) (isDensity_ketbra hι)) (x := (𝒜.idTensor n).Tworst) (by rwa [h2])
  let B : Circuit CliffordGate (n + n + t + a') :=
    Circuit.mapWires (Fin.castAddEmb a') (Circuit.mapWires (Fin.castAddEmb t) (bellCircuit n))
  refine ⟨_, a', .cliff ⟨⟨cliffordOp B, PAULI.cliffordOp_mem B⟩,
    PAULI.circuit_mem_cliffordGroup B _ rfl⟩ :: 𝒞, φ, rfl, hφ, ?_, hd⟩
  change PostCircuit.run 𝒞 (act (cliffordOp B) _) = _
  rw [act_mapWires_castAdd, act_mapWires_castAdd, act_bellCircuit]
  exact hm

/-! ### The main theorem -/

/-- **The main theorem of item `CTADAPTIVE`**: GKW24 §4, the model of adaptive Clifford+T circuits
with (49), (61) and the part `𝒯(I ⊗ 𝒜) = 𝒯(𝒜)` of (54), the product form (60), Claim 4.5, Fact 4.10
and Claim 4.11. -/
theorem statement : Statement :=
  ⟨eq49, eq54, eq60, claim_4_5, fact_4_10, claim_4_11⟩

end

end QAlgLib.CTADAPTIVE
