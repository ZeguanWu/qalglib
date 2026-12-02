import QCertBench.BBSTATEPREP.Pieces

/-!
# BBSTATEPREP: the runs are amplitude amplification

On states with `anc` in `|0⟩`, the run of `𝒜` is `2^{−n/2} prepOp`, the run of `𝒜⁻¹` is
`2^{−n/2} prepOpᴴ`, and a round is `2^{−n}` times AA's iterate `Q = −𝒜 S₀ 𝒜⁻¹ S_χ` with `𝒜 = prepOp`.
So a whole run is `2^{−n(2m+1)/2}` times `amp` after AA's `Q^m 𝒜` (claim `ReduceToAA`).
-/

namespace QCertBench.BBSTATEPREP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AMPTRANS Matrix

noncomputable section

variable {k n : ℕ}

/-! ## Operators of runs -/

lemma eval_app (U : Op (k + n)) (P Q : BProgram k n) : (P ++ Q).eval U = Q.eval U * P.eval U :=
  Circuit.eval_append _ P Q

lemma eval_ofRun (U : Op (k + n)) (C : Circuit MGate (Size k n)) : (ofRun C).eval U = evalM C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    show Circuit.eval _ (⟨BSym.run i.gate, i.wires⟩ :: ofRun C) =
      Circuit.eval (fun _ g => MGate.mat g) (i :: C)
    rw [Circuit.eval_cons, Circuit.eval_cons]
    have ih' : Circuit.eval (fun _ s => BSym.mat U s) (ofRun C) = evalM C := ih
    rw [ih']
    rfl

lemma eval_ofGates (U : Op (k + n)) (C : Circuit Gate (Size k n)) :
    (ofGates C).eval U = evalG C := by
  rw [ofGates, eval_ofRun, evalM_lift]

lemma eval_callAmp (U : Op (k + n)) :
    BProgram.eval U ([callAmp k n] : BProgram k n) = embed (edW k n) U := by
  show Circuit.eval _ [callAmp k n] = _
  rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

/-! ## `𝒜` and `𝒜⁻¹` -/

variable {val : Qubits k → Qubits n} {U : Op (k + n)}

lemma act_prepOp (ψ : State (Size k n)) :
    act (prepOp U) ψ =
      act (evalG (runU k n)) (act (embed (edW k n) U) (act (evalG (outH k n)) ψ)) := by
  rw [prepOp, QFT.act_mul_apply, QFT.act_mul_apply]

lemma act_prepOp_conjTranspose (h : IsAmp val U) {ψ : State (Size k n)} (hψ : AncZero ψ) :
    act (prepOp U)ᴴ ψ =
      act (evalG (outH k n)) (act (embed (edW k n) U) (act (evalG (runU k n)) ψ)) := by
  rw [prepOp, conjTranspose_mul, conjTranspose_mul, QFT.act_mul_apply, QFT.act_mul_apply,
    outH_conjTranspose, embed_amp_conjTranspose h, runU_conjTranspose hψ]

lemma ancZero_prepOp {ψ : State (Size k n)} (hψ : AncZero ψ) : AncZero (act (prepOp U) ψ) := by
  rw [act_prepOp]
  exact ancZero_runU (ancZero_amp (ancZero_outH hψ))

lemma ancZero_prepOp_conjTranspose (h : IsAmp val U) {ψ : State (Size k n)} (hψ : AncZero ψ) :
    AncZero (act (prepOp U)ᴴ ψ) := by
  rw [act_prepOp_conjTranspose h hψ]
  exact ancZero_outH (ancZero_amp (ancZero_runU hψ))

lemma act_prepA (o : Fin n → Fin 2) {ψ : State (Size k n)} (hψ : AncZero ψ) :
    act ((prepA k n o).eval U) ψ = branchScale n • act (prepOp U) ψ := by
  rw [prepA, eval_app, eval_app, eval_ofRun, eval_callAmp, eval_ofGates, QFT.act_mul_apply,
    QFT.act_mul_apply, act_run_eq o (ancZero_amp (ancZero_outH hψ)), act_prepOp]

lemma act_unprepA (h : IsAmp val U) (o : Fin n → Fin 2) {ψ : State (Size k n)} (hψ : AncZero ψ) :
    act ((unprepA k n o).eval U) ψ = branchScale n • act (prepOp U)ᴴ ψ := by
  rw [unprepA, eval_app, eval_app, eval_ofRun, eval_callAmp, eval_ofGates, QFT.act_mul_apply,
    QFT.act_mul_apply, act_run_eq o hψ, map_smul, map_smul, act_prepOp_conjTranspose h hψ]

/-! ## A round -/

/-- AA's iterate with `𝒜 = prepOp` and the good labels. -/
abbrev iterOp (U : Op (k + n)) : Op (Size k n) :=
  (AA.iterProg (Size k n)).eval (AA.boxes (prepOp U) (goodχ k n))

lemma act_iterOp (ψ : State (Size k n)) :
    act (iterOp U) ψ =
      -act (prepOp U) (act (AA.refl0 (Size k n)) (act (prepOp U)ᴴ
        (act (phaseOracle (goodχ k n)) ψ))) := by
  rw [iterOp, AA.eval_iterProg, AA.act_neg, ContinuousLinearMap.neg_apply, QFT.act_mul_apply,
    QFT.act_mul_apply, QFT.act_mul_apply]

lemma ancZero_refl0 {ψ : State (Size k n)} (hψ : AncZero ψ) :
    AncZero (act (AA.refl0 (Size k n)) ψ) := by
  have h : AA.refl0 (Size k n) = -evalG (reflZero k n) := by
    rw [eval_reflZero, neg_neg]
  rw [h, AA.act_neg, ContinuousLinearMap.neg_apply]
  exact ancZero_neg (ancZero_reflZero hψ)

lemma ancZero_iterOp (h : IsAmp val U) {ψ : State (Size k n)} (hψ : AncZero ψ) :
    AncZero (act (iterOp U) ψ) := by
  rw [act_iterOp]
  refine ancZero_neg (ancZero_prepOp (ancZero_refl0 (ancZero_prepOp_conjTranspose h ?_)))
  rw [← eval_reflGood]
  exact ancZero_reflGood hψ

/-- **A round is `2^{−n}` times AA's iterate**, on states with `anc` in `|0⟩`. -/
lemma act_round (h : IsAmp val U) (o₁ o₂ : Fin n → Fin 2) {ψ : State (Size k n)}
    (hψ : AncZero ψ) :
    act ((round k n o₁ o₂).eval U) ψ = branchScale n ^ 2 • act (iterOp U) ψ := by
  have h1 : AncZero (act (evalG (reflGood k n)) ψ) := ancZero_reflGood hψ
  have h2 : AncZero (act (prepOp U)ᴴ (act (evalG (reflGood k n)) ψ)) :=
    ancZero_prepOp_conjTranspose h h1
  have h3 := ancZero_reflZero h2
  rw [round, eval_app, eval_app, eval_app, eval_ofGates, eval_ofGates, QFT.act_mul_apply,
    QFT.act_mul_apply, QFT.act_mul_apply, act_unprepA h o₁ h1, map_smul,
    act_prepA o₂ (ancZero_smul _ h3), map_smul, smul_smul, ← pow_two, act_iterOp,
    eval_reflZero, eval_reflGood, AA.act_neg, ContinuousLinearMap.neg_apply, map_neg]

/-- `m` rounds are `2^{−nm}` times `Q^m`. -/
lemma act_rounds (h : IsAmp val U) {β : Type} (g₁ g₂ : β → Fin n → Fin 2) :
    ∀ (l : List β) {ψ : State (Size k n)}, AncZero ψ →
      act (BProgram.eval U (l.map fun r => round k n (g₁ r) (g₂ r)).flatten) ψ =
          branchScale n ^ (2 * l.length) • act (iterOp U ^ l.length) ψ ∧
        AncZero (act (iterOp U ^ l.length) ψ)
  | [], ψ, hψ => by
    refine ⟨?_, ?_⟩
    · show act (Circuit.eval _ []) ψ = _
      simp only [Circuit.eval_nil, List.length_nil, mul_zero, pow_zero, one_smul]
    · simpa only [List.length_nil, pow_zero, act_one, ContinuousLinearMap.one_apply] using hψ
  | r :: l, ψ, hψ => by
    obtain ⟨hr, hl⟩ := act_rounds h g₁ g₂ l (ancZero_iterOp h hψ)
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.flatten_cons, eval_app, QFT.act_mul_apply, act_round h _ _ hψ,
        map_smul, hr, smul_smul, List.length_cons, pow_succ (iterOp U), QFT.act_mul_apply,
        ← pow_add]
      congr 2
      ring
    · rw [List.length_cons, pow_succ, QFT.act_mul_apply]
      exact hl

/-- **Claim `ReduceToAA`.** -/
theorem reduceToAA : ReduceToAA := by
  intro k n val U h m o
  obtain ⟨hr, -⟩ := act_rounds h (fun r : Fin m => o ⟨2 * r + 1, by have := r.isLt; omega⟩)
    (fun r : Fin m => o ⟨2 * r + 2, by have := r.isLt; omega⟩) (List.finRange m)
    (ancZero_prepOp ancZero_ket_zero)
  rw [bbRun, eval_app, eval_app, eval_callAmp, QFT.act_mul_apply, QFT.act_mul_apply,
    act_prepA _ ancZero_ket_zero, map_smul, hr, List.length_finRange, AA.Program.run_eq,
    AA.eval_aaProgram, QFT.act_mul_apply, smul_smul, map_smul, ← pow_succ']

end

end QCertBench.BBSTATEPREP
