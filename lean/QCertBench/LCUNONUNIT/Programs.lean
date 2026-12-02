import QCertBench.LCUNONUNIT.Lemma6
import QCertBench.AAUNK.Main

/-!
# LCUNONUNIT: QSearch's programs for `𝒜 = V†UV(I ⊗ P_B)`

* `eval_progA`, `eval_progAinv`: the operators of `𝒜` and `𝒜⁻¹`; `eval_chiCircuit`: the gates of `chiCircuit` make
  `S_χ` for the flags (`goodMat_flagsZero`, through `embed_embed` and `eval_mapWires` for circuits on some wires).
* `eval_iterProg`, `run_attemptProg`: one round is item `AA`'s round for the box `𝒜`, so `attemptProg j` leaves item
  `AAUNK`'s `attemptState 𝒜 χ j`.
* `uses_attemptProg_*`: `attemptProg j` calls `P_B` and `U` `2j + 1` times and `V` `2(2j + 1)` times, inverses
  included; item `AAUNK`'s `applications (aaProgram n j)` is `2j + 1`.
-/

namespace QCertBench.LCUNONUNIT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.LCUEXACT Matrix

noncomputable section

variable {m t s : ℕ}

/-! ## Circuits on some of the wires -/

/-- An operator on the wires `w` of the wires `e` is the operator on the wires `e ∘ w`. -/
lemma embed_embed {k j n : ℕ} (w : Fin k ↪ Fin j) (e : Fin j ↪ Fin n) (U : Op k) :
    embed e (embed w U) = embed (w.trans e) U := by
  ext x y
  rw [embed_apply, embed_apply, embed_apply]
  by_cases h1 : Agree e x y
  · rw [ite_eq_left h1]
    by_cases h2 : Agree w (x ∘ e) (y ∘ e)
    · have h3 : Agree (w.trans e) x y := by
        intro p hp
        by_cases hpe : ∃ i, e i = p
        · obtain ⟨i, rfl⟩ := hpe
          exact h2 i fun i' hi' => hp i' (by rw [Function.Embedding.trans_apply, hi'])
        · exact h1 p fun i hi => hpe ⟨i, hi⟩
      rw [ite_eq_left h2, ite_eq_left h3]
      rfl
    · have h3 : ¬ Agree (w.trans e) x y := fun h3 =>
        h2 fun i hi => h3 (e i) fun i' hi' => hi i' (e.injective (by simpa using hi'))
      rw [ite_eq_right h2, ite_eq_right h3]
  · have h3 : ¬ Agree (w.trans e) x y := fun h3 =>
      h1 fun p hp => h3 p fun i hi => hp (w i) (by simpa using hi)
    rw [ite_eq_right h1, ite_eq_right h3]

/-- A circuit placed on the wires `e` acts as its operator on those wires. -/
lemma eval_mapWires {k n : ℕ} (e : Fin k ↪ Fin n) (C : Circuit Gate k) :
    Circuit.eval (fun _ g => g.mat) (Circuit.mapWires e C) =
      embed e (Circuit.eval (fun _ g => g.mat) C) := by
  induction C with
  | nil =>
    show (1 : Op n) = _
    rw [Circuit.eval_nil, embed_one]
  | cons i C ih =>
    show Circuit.eval _ (Circuit.mapWires e C) * embed (i.wires.trans e) _ = _
    rw [ih, Circuit.eval_cons, embed_mul, Instr.eval, embed_embed]

/-! ## `S_χ` for the flags -/

/-- The good labels' projection is `|0^{m+t}⟩⟨0^{m+t}|` on the flag wires. -/
lemma goodMat_flagsZero :
    AA.goodMat (flagsZero m t s) = embed (flagWires m t s) (proj (0 : Qubits (m + t))) := by
  have h : ∀ φ : State (m + (t + s)),
      act (AA.goodMat (flagsZero m t s)) φ = measProj (flagWires m t s) 0 φ := by
    intro φ
    ext x
    rw [AA.act_goodMat_apply, measProj_apply, flagsZero]
    by_cases hx : x ∘ flagWires m t s = 0
    · rw [ite_eq_left hx, ite_eq_left rfl, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right (by decide), ite_eq_right hx]
  exact AA.op_ext fun y => by rw [h, measProj_eq]

/-- **`chiCircuit` makes `S_χ`** for the flags, when the register has a wire. -/
theorem eval_chiCircuit (hn : 0 < m + (t + s)) :
    Circuit.eval (fun _ g => g.mat) (chiCircuit m t s) = phaseOracle (flagsZero m t s) := by
  rw [chiCircuit, dite_eq_left_of_eq_true (eq_true hn), Circuit.eval_append, eval_mapWires,
    eval_mapWires, AA.eval_negOne, AA.eval_zeroRefl, AA.phaseOracle_eq, goodMat_flagsZero]
  have h1 : (-1 : Op (0 + 1)) = (-1 : ℂ) • 1 := by rw [neg_one_smul]
  rw [h1, embed_smul, embed_one, sub_eq_add_neg ((2 : ℂ) • proj 0), embed_add, embed_smul,
    ← neg_one_smul ℂ (1 : Op (m + t)), embed_smul, embed_one]
  generalize embed (flagWires m t s) (proj (0 : Qubits (m + t))) = E
  simp only [neg_one_smul]
  rw [neg_one_mul, neg_add, neg_neg, sub_eq_add_neg]
  exact add_comm _ _

/-! ## `𝒜` and `𝒜⁻¹` -/

/-- **The operator of `progA`**: `𝒜 = V†UV(I ⊗ P_B)`. -/
theorem eval_progA (PB : Op s) (U : Op (m + (t + s))) (V : Op m) :
    (progA m t s).eval (oracles PB U V) =
      embed (idxWires m t s) Vᴴ * U * embed (idxWires m t s) V * embed (sysWires m t s) PB := by
  rw [progA, AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_cons,
    AA.Program.eval_cons, AA.Program.eval_nil, one_mul]
  show embed _ Vᴴ * embed (Function.Embedding.refl _) U * embed _ V * embed _ PB = _
  rw [embed_refl]
  rfl

/-- `progAinv` is `𝒜⁻¹ = 𝒜†`. -/
theorem eval_progAinv (PB : Op s) (U : Op (m + (t + s))) (V : Op m) :
    (progAinv m t s).eval (oracles PB U V) = ((progA m t s).eval (oracles PB U V))ᴴ := by
  rw [eval_progA, progAinv, AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_cons,
    AA.Program.eval_cons, AA.Program.eval_nil, one_mul]
  show embed _ PBᴴ * embed _ Vᴴ * embed (Function.Embedding.refl _) Uᴴ * embed _ V = _
  rw [embed_refl, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, ← embed_conjTranspose,
    ← embed_conjTranspose, ← embed_conjTranspose, conjTranspose_conjTranspose]
  simp only [mul_assoc]
  rfl

/-- `𝒜` is unitary when `P_B`, `U` and `V` are. -/
theorem progA_mem {PB : Op s} {U : Op (m + (t + s))} {V : Op m}
    (hPB : PB ∈ unitaryGroup (Qubits s) ℂ) (hU : U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ)
    (hV : V ∈ unitaryGroup (Qubits m) ℂ) :
    (progA m t s).eval (oracles PB U V) ∈ unitaryGroup (Qubits (m + (t + s))) ℂ := by
  rw [eval_progA]
  exact mul_mem (mul_mem (mul_mem (embed_mem_unitaryGroup _ (Unitary.star_mem hV)) hU)
    (embed_mem_unitaryGroup _ hV)) (embed_mem_unitaryGroup _ hPB)

/-! ## The rounds -/

/-- **One round is item `AA`'s round** for the box `𝒜`: `−𝒜 S₀ 𝒜⁻¹ S_χ`. -/
theorem eval_iterProg (hn : 0 < m + (t + s)) (PB : Op s) (U : Op (m + (t + s))) (V : Op m) :
    (iterProg m t s).eval (oracles PB U V) =
      (AA.iterProg (m + (t + s))).eval
        (AA.boxes ((progA m t s).eval (oracles PB U V)) (flagsZero m t s)) := by
  rw [AA.eval_iterProg, iterProg, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit,
    eval_chiCircuit hn, AA.eval_zeroRefl, eval_progAinv, AA.refl0]
  generalize (progA m t s).eval (oracles PB U V) = A
  generalize (2 : ℂ) • proj (0 : Qubits (m + (t + s))) = X
  noncomm_ring

/-- `attemptProg j` has the operator of item `AA`'s `aaProgram n j` for the box `𝒜`. -/
theorem eval_attemptProg (hn : 0 < m + (t + s)) (PB : Op s) (U : Op (m + (t + s))) (V : Op m)
    (j : ℕ) :
    (attemptProg m t s j).eval (oracles PB U V) =
      (AA.aaProgram (m + (t + s)) j).eval
        (AA.boxes ((progA m t s).eval (oracles PB U V)) (flagsZero m t s)) := by
  rw [attemptProg, AA.Program.eval_append, AA.Program.eval_flatten_replicate, eval_iterProg hn,
    AA.eval_aaProgram]

/-- **QSearch's programs**: `attemptProg j` leaves item `AAUNK`'s `attemptState 𝒜 χ j`. -/
theorem run_attemptProg (hn : 0 < m + (t + s)) (PB : Op s) (U : Op (m + (t + s))) (V : Op m)
    (j : ℕ) :
    (attemptProg m t s j).run (oracles PB U V) (ket 0) =
      AAUNK.attemptState ((progA m t s).eval (oracles PB U V)) (flagsZero m t s) j := by
  rw [AAUNK.attemptState, AA.Program.run_eq, AA.Program.run_eq, eval_attemptProg hn]

/-! ## The calls -/

lemma calls_attemptProg (b : Box) (c : Call) (j : ℕ) :
    (attemptProg m t s j).calls b c =
      (progA m t s).calls b c + j * ((progAinv m t s).calls b c + (progA m t s).calls b c) := by
  rw [Program.calls, attemptProg, AA.count_append, AA.count_flatten_replicate, iterProg,
    AA.count_append, AA.count_append, AA.count_append, AA.count_ofCircuit _ (fun _ _ => rfl),
    AA.count_ofCircuit _ (fun _ _ => rfl)]
  simp only [zero_add, add_zero]
  rfl

theorem uses_attemptProg_PB (j : ℕ) : uses Box.PB (attemptProg m t s j) = 2 * j + 1 := by
  rw [uses, calls_attemptProg, calls_attemptProg]
  simp [Program.calls, Circuit.count, progA, progAinv, callPB, callPBinv, callU, callUinv, callV,
    callVinv, BoxSym.call]
  ring

theorem uses_attemptProg_U (j : ℕ) : uses Box.U (attemptProg m t s j) = 2 * j + 1 := by
  rw [uses, calls_attemptProg, calls_attemptProg]
  simp [Program.calls, Circuit.count, progA, progAinv, callPB, callPBinv, callU, callUinv, callV,
    callVinv, BoxSym.call]
  ring

theorem uses_attemptProg_V (j : ℕ) : uses Box.V (attemptProg m t s j) = 2 * (2 * j + 1) := by
  rw [uses, calls_attemptProg, calls_attemptProg]
  simp [Program.calls, Circuit.count, progA, progAinv, callPB, callPBinv, callU, callUinv, callV,
    callVinv, BoxSym.call]
  ring

end

end QCertBench.LCUNONUNIT
