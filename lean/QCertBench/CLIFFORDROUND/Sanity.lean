import QCertBench.CLIFFORDROUND.Statement
import QCertBench.JGADGET.Main

/-!
# CLIFFORDROUND: sanity checks

Not part of the proof. They show that the hypotheses of each claim can hold together, so that no
claim is vacuous, and check the definitions:

* **The gate kinds** (`isClifford_had`, `not_isClifford_rot`): `H` is a Clifford gate of the network,
  a general rotation is not; a one-gate Clifford network satisfies the hypothesis of
  `CliffordOneRound`.
* **Lemma 14 has content** (`exY_valid`, `exY_nemc`, `exY_onlyMxMy`, `exY_not_independent`): the
  pattern `exY` on qubits `0, 1, 2` (input `0`, output `2`), in run order
  `E_01, E_12, M_0^x, [M_1^y]^{s_0}, X_2^{s_1}, Z_2^{s_0}`, is valid, standard and has only `M^x`
  and `M^y` measurements, and its measurement of `1` has an X-dependency, so its measurements are not
  independent.
* **The hypotheses of `Theorem4If` hold together** (`hPattern_implements`): DKP07's pattern
  `𝓗 = X_1^{s_0} M_0^x E_01 N_1` (item JGADGET's `hPattern`, which realizes `H`) is valid, standard,
  measures only `M^x`, and implements the unitary `H` along the only orderings of its input and
  output; `H` is in the Clifford group, as the claim says.
-/

namespace QCertBench.CLIFFORDROUND.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.PATTERN
  QCertBench.PATTERNSEM QCertBench.STANDARD QCertBench.SIGNALSHIFT QCertBench.CLUSTER2DUNIV
  QCertBench.JGADGET QCertBench.CLIFFORDROUND

noncomputable section

/-! ## The gate kinds -/

lemma isClifford_had : IsCliffordSym (.had (0 : Fin 1)) := fun _ _ _ _ h => by cases h

lemma not_isClifford_rot (ξ η ζ : ℝ) : ¬ IsCliffordSym (.rot (0 : Fin 1) ξ η ζ) :=
  fun h => h 0 ξ η ζ rfl

lemma oneGate_clifford :
    ∀ p ∈ [((.had (0 : Fin 1) : Sym 1), ((0 : Fin 1 → Fin 2), (0 : Fin 1 → Fin 2)))],
      IsCliffordSym p.1 := by
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact isClifford_had

/-! ## A pattern with an X-dependent `M^y` (Lemma 14) -/

/-- In run order: `E_01, E_12, M_0^x, [M_1^y]^{s_0}, X_2^{s_1}, Z_2^{s_0}`. -/
def exY : Pattern ℕ :=
  ⟨{0, 1, 2}, {0}, {2},
    [.E 0 1 (by decide), .E 1 2 (by decide), .M 0 .XY 0 Signal.zero Signal.zero,
      .M 1 .XY (Real.pi / 2) (Signal.out 0) Signal.zero, .X 2 (Signal.out 1), .Z 2 (Signal.out 0)]⟩

lemma exY_valid : exY.Valid :=
  of_decide_eq_true (by rfl)

lemma exY_nemc : NEMC exY.cmds :=
  ⟨[], [.E 0 1 (by decide), .E 1 2 (by decide)],
    [.M 0 .XY 0 Signal.zero Signal.zero, .M 1 .XY (Real.pi / 2) (Signal.out 0) Signal.zero],
    [.X 2 (Signal.out 1), .Z 2 (Signal.out 0)], rfl, by simp,
    by simp [IsEnt], by simp [IsMeas], by simp [IsCorr]⟩

lemma exY_onlyMxMy : OnlyMxMy exY := by
  intro c hc i p α s t h
  simp only [exY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> cases h
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩

lemma exY_not_independent : ¬ IndependentMeas exY := by
  intro h
  have := (h _ (by simp [exY]) 1 .XY (Real.pi / 2) (Signal.out 0) Signal.zero rfl).1
  have hd := congrArg Signal.dom this
  simp [Signal.out, Signal.zero] at hd

/-! ## `𝓗` implements `H` (Theorem 4) -/

/-- The only ordering of the input `{0}`. -/
def eIn : Fin 1 ≃ {a // a ∈ ({0} : Finset ℕ)} where
  toFun _ := ⟨0, Finset.mem_singleton_self 0⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv a := Subtype.ext (Finset.mem_singleton.1 a.2).symm

/-- The only ordering of the output `{1}`. -/
def eOut : Fin 1 ≃ {a // a ∈ ({1} : Finset ℕ)} where
  toFun _ := ⟨1, Finset.mem_singleton_self 1⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv a := Subtype.ext (Finset.mem_singleton.1 a.2).symm

lemma opAlong_hPattern :
    opAlong (hPattern (0 : ℕ) 1 (by decide)) eIn eOut (op1 hadamardMat) = liftMat 0 1 hadamardMat := by
  ext y x
  rfl

lemma hadamard_mem : op1 hadamardMat ∈ unitaryGroup (Qubits 1) ℂ :=
  op1_mem_unitaryGroup (by rw [hadamardMat_conjTranspose, CIRCUIT.hadamardMat_mul_self])

/-- **The hypotheses of `Theorem4If` hold together**: `𝓗` is valid, standard, measures only `M^x`,
and implements `H`. -/
theorem hPattern_implements :
    (hPattern (0 : ℕ) 1 (by decide)).Valid ∧ NEMC (hPattern (0 : ℕ) 1 (by decide)).cmds ∧
      OnlyMxMy (hPattern (0 : ℕ) 1 (by decide)) ∧
      Implements (hPattern (0 : ℕ) 1 (by decide)) eIn eOut (op1 hadamardMat) := by
  refine ⟨(jValid ℕ 0 1 (by decide) 0).2, ?_, ?_, fun ρ => ?_⟩
  · exact ⟨[Cmd.N 1], [Cmd.E 0 1 (by decide)], [Cmd.M 0 .XY 0 Signal.zero Signal.zero],
      [Cmd.X 1 (Signal.out 0)], rfl, by simp [IsPrep], by simp [IsEnt], by simp [IsMeas],
      by simp [IsCorr]⟩
  · intro c hc i p α s t h
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> cases h
    exact ⟨rfl, Or.inl rfl⟩
  · rw [opAlong_hPattern]
    exact (hExample ℕ 0 1 (by decide)).2.2.2 ρ

/-- `H` is in the Clifford group, as `Theorem4If` concludes for `𝓗`. -/
theorem hadamard_clifford : (⟨op1 hadamardMat, hadamard_mem⟩ : UOp 1) ∈ cliffordGroup 1 :=
  (cliffordMembers 1).2.2.2 _ [{ gate := CliffordGate.H, wires := Function.Embedding.refl (Fin 1) }]
    (by simp [Circuit.eval, Instr.eval, embed_refl, cliffordMat_H])

end

end QCertBench.CLIFFORDROUND.Sanity
