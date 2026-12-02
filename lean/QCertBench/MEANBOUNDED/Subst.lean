import QCertBench.MEANBOUNDED.Psi
import QCertBench.EIGFILTER.Subst
import QCertBench.AE.Main

/-!
# MEANBOUNDED: amplitude estimation in code calls (`RunCounts`)

* `eval_symProg`: each symbol of item AE's program, as code calls and gates, has the operator AE gives
  it with `𝒜 = 𝒜′` and `χ` the rotation qubit.
* `eval_runProg`, `runProb_eq`: a run is AE's `Est_Amp(𝒜′, χ, 2^m)`, so its outcome law is AE's
  `programProb`.
* `count_runProg`, `runCounts : RunCounts`: what a run calls, from AE's counts.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix

noncomputable section

variable {a g b c : ℕ}

lemma substProg_eq {G G' : ℕ → Type} (σ : ∀ k, G k → Circuit G' k) {n : ℕ} (C : Circuit G n) :
    substProg σ C = EIGFILTER.subst σ C :=
  rfl

/-- `𝒜′⁻¹` has the adjoint operator of `𝒜′`. -/
lemma eval_unprep_eq (f : Qubits b → ℝ) (P : Op (a + g)) (Y : Op (a + (b + c))) :
    (unprepProg a g b c f).eval (boxes a g b c P Y) =
      ((prepProg a g b c f).eval (boxes a g b c P Y))ᴴ := by
  rw [eval_unprepProg, eval_prepProg, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    ← embed_conjTranspose, ← embed_conjTranspose, ← embed_conjTranspose, ← embed_conjTranspose,
    conjTranspose_conjTranspose]
  simp only [mul_assoc]

/-- `S_χ` for the rotation qubit is `Z` on it. -/
lemma eval_chi_fwd :
    embed (AA.wire (rotWire a g b c)) (Gate.phase Real.pi).mat = phaseOracle (rotBit a g b c) := by
  refine QFT.op_ext_ket fun y => ?_
  rw [AA.act_embed_ket_of_diag _ _ AA.act_phasePi, AA.act_phaseOracle_ket]
  congr 1
  unfold AA.allOnesSign rotBit
  have hy : (∀ i : Fin 1, (y ∘ AA.wire (rotWire a g b c)) i = 1) ↔ y (rotWire a g b c) = 1 :=
    ⟨fun h => h 0, fun h _ => h⟩
  rw [if_congr hy rfl rfl]
  generalize y (rotWire a g b c) = t
  fin_cases t <;> simp

/-- Controlled-`S_χ` is a controlled-`Z` from the control onto the rotation qubit. -/
lemma eval_chi_ctrl :
    embed (czW a g b c) (Gate.ctrl (Gate.phase Real.pi)).mat =
      controlled (phaseOracle (rotBit a g b c)) := by
  refine QFT.op_ext_ket fun y => ?_
  rw [AA.act_embed_ket_of_diag (czW a g b c) (U := (Gate.ctrl (Gate.phase Real.pi)).mat)
    AA.allOnesSign (fun z => AA.act_mcz 1 z)]
  obtain ⟨t, x, rfl⟩ := AE.exists_append_one (n := width a g b c) y
  rw [← tensor_ket, act_controlled_tensor, tensor_ket]
  have hc : (Fin.append ![t] x ∘ czW a g b c) = ![t, x (rotWire a g b c)] := by
    funext i
    fin_cases i
    · show Fin.append ![t] x (Fin.castAdd (width a g b c) 0) = t
      rw [Fin.append_left]
      rfl
    · show Fin.append ![t] x (Fin.natAdd 1 (rotWire a g b c)) = x (rotWire a g b c)
      rw [Fin.append_right]
  rw [hc]
  unfold AA.allOnesSign
  fin_cases t
  · simp [act_one, tensor_ket, Fin.forall_fin_two]
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [Fin.mk_one, Fin.isValue, true_and, pow_one]
    rw [AA.act_phaseOracle_ket, tensor_smul_right, tensor_ket]
    unfold rotBit
    generalize x (rotWire a g b c) = s
    fin_cases s <;> simp

/-- **Each symbol of AE's program in code calls** has AE's operator, with `𝒜 = 𝒜′`. -/
theorem eval_symProg (f : Qubits b → ℝ) (P : Op (a + g)) (Y : Op (a + (b + c))) :
    ∀ (k : ℕ) (s : QSym AA.Box (AA.size (width a g b c)) AE.aeAccess k),
      Program.eval (boxes a g b c P Y) (symProg a g b c f k s) =
        interp (AA.boxes ((prepProg a g b c f).eval (boxes a g b c P Y)) (rotBit a g b c)) k s := by
  intro k s
  rcases s with gt | ⟨i, s⟩
  · show Program.eval (boxes a g b c P Y) [⟨Sum.inl gt, Function.Embedding.refl _⟩] = gt.mat
    unfold Program.eval
    rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
    exact embed_refl _
  · cases i
    · cases s with
      | fwd => rfl
      | inv h => exact eval_unprep_eq f P Y
      | ctrl h => exact absurd h (by decide)
      | ctrlInv h₁ h₂ => exact absurd h₂ (by decide)
    · cases s with
      | fwd =>
        show Program.eval (boxes a g b c P Y)
            [⟨Sum.inl (Gate.phase Real.pi), AA.wire (rotWire a g b c)⟩] = phaseOracle (rotBit a g b c)
        unfold Program.eval
        rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
        exact eval_chi_fwd
      | inv h => exact absurd h (by decide)
      | ctrl h =>
        show Program.eval (boxes a g b c P Y)
            [⟨Sum.inl (Gate.ctrl (Gate.phase Real.pi)), czW a g b c⟩] =
          controlled (phaseOracle (rotBit a g b c))
        unfold Program.eval
        rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
        exact eval_chi_ctrl
      | ctrlInv h₁ h₂ => exact absurd h₁ (by decide)

/-- **A run is AE's `Est_Amp(𝒜′, χ, 2^m)`.** -/
theorem eval_runProg (f : Qubits b → ℝ) (m : ℕ) (P : Op (a + g)) (Y : Op (a + (b + c))) :
    (runProg a g b c f m).eval (boxes a g b c P Y) =
      (AE.estAmpProgram m (width a g b c)).eval
        (AA.boxes ((prepProg a g b c f).eval (boxes a g b c P Y)) (rotBit a g b c)) := by
  unfold runProg Program.eval
  rw [substProg_eq, EIGFILTER.eval_subst]
  congr 1
  funext k s
  exact eval_symProg f P Y k s

/-- The outcome law of a run is AE's `programProb` for `𝒜′`. -/
theorem runProb_eq (f : Qubits b → ℝ) (m : ℕ) (P : Op (a + g)) (Y : Op (a + (b + c))) :
    runProb a g b c f m P Y =
      AE.programProb m ((prepProg a g b c f).eval (boxes a g b c P Y)) (rotBit a g b c) := by
  funext y
  unfold runProb AE.programProb
  rw [Program.run, Program.run, eval_runProg]

/-! ## Counting the calls -/

/-- Whether an instruction of AE's alphabet calls `𝒜` in the way `cl`. -/
def isA (cl : Call) : ∀ k, QSym AA.Box (AA.size (width a g b c)) AE.aeAccess k → Bool :=
  fun _ s => Sum.elim (fun _ => false) (fun bx => decide (bx.1 = AA.Box.A ∧ bx.2.call = cl)) s

lemma count_symProg (f : Qubits b → ℝ) (p : ∀ k, Sym a g b c k → Bool)
    (hp : ∀ k (gt : Gate k), p k (Sum.inl gt) = false) :
    ∀ (k : ℕ) (s : QSym AA.Box (AA.size (width a g b c)) AE.aeAccess k),
      Circuit.count p (symProg a g b c f k s) =
        (if isA Call.fwd k s then Circuit.count p (prepProg a g b c f) else 0) +
          (if isA Call.inv k s then Circuit.count p (unprepProg a g b c f) else 0) := by
  intro k s
  rcases s with gt | ⟨i, s⟩
  · show Circuit.count p [⟨Sum.inl gt, Function.Embedding.refl _⟩] = _
    simp [Circuit.count, isA, hp]
  · cases i
    · cases s with
      | fwd => (simp [isA, BoxSym.call]; try rfl)
      | inv h => (simp [isA, BoxSym.call]; try rfl)
      | ctrl h => exact absurd h (by decide)
      | ctrlInv h₁ h₂ => exact absurd h₂ (by decide)
    · cases s with
      | fwd =>
        show Circuit.count p [⟨Sum.inl (Gate.phase Real.pi), AA.wire (rotWire a g b c)⟩] = _
        simp [Circuit.count, isA, hp]
      | inv h => exact absurd h (by decide)
      | ctrl h =>
        show Circuit.count p [⟨Sum.inl (Gate.ctrl (Gate.phase Real.pi)), czW a g b c⟩] = _
        simp [Circuit.count, isA, hp]
      | ctrlInv h₁ h₂ => exact absurd h₁ (by decide)

lemma sum_count_symProg (f : Qubits b → ℝ) (p : ∀ k, Sym a g b c k → Bool)
    (hp : ∀ k (gt : Gate k), p k (Sum.inl gt) = false) {w : ℕ}
    (C : Circuit (QSym AA.Box (AA.size (width a g b c)) AE.aeAccess) w) :
    (C.map fun i => Circuit.count p (symProg a g b c f i.arity i.gate)).sum =
      Circuit.count p (prepProg a g b c f) * Program.calls AA.Box.A Call.fwd C +
        Circuit.count p (unprepProg a g b c f) * Program.calls AA.Box.A Call.inv C := by
  induction C with
  | nil => simp [Program.calls, Circuit.count]
  | cons i C ih =>
    rw [List.map_cons, List.sum_cons, ih, count_symProg f p hp]
    have h1 : Program.calls AA.Box.A Call.fwd (i :: C) =
        Program.calls AA.Box.A Call.fwd C + if isA Call.fwd i.arity i.gate then 1 else 0 := by
      simp only [Program.calls, Circuit.count, List.countP_cons]
      rfl
    have h2 : Program.calls AA.Box.A Call.inv (i :: C) =
        Program.calls AA.Box.A Call.inv C + if isA Call.inv i.arity i.gate then 1 else 0 := by
      simp only [Program.calls, Circuit.count, List.countP_cons]
      rfl
    rw [h1, h2]
    split_ifs <;> ring

/-- The counts of a run from those of `𝒜′`, `𝒜′⁻¹` and AE's program. -/
theorem count_runProg (f : Qubits b → ℝ) (m : ℕ) (p : ∀ k, Sym a g b c k → Bool)
    (hp : ∀ k (gt : Gate k), p k (Sum.inl gt) = false) :
    Circuit.count p (runProg a g b c f m) =
      Circuit.count p (prepProg a g b c f) * 2 ^ m +
        Circuit.count p (unprepProg a g b c f) * (2 ^ m - 1) := by
  obtain ⟨hc, -⟩ := AE.registerProgram
  obtain ⟨h1, h2, -, -⟩ := hc m (width a g b c)
  rw [runProg, substProg_eq, EIGFILTER.count_subst, sum_count_symProg f p hp, h1, h2]

lemma count_append' {G : ℕ → Type} {n : ℕ} (p : ∀ k, G k → Bool) (C D : Circuit G n) :
    Circuit.count p (C ++ D) = Circuit.count p C + Circuit.count p D := by
  simp [Circuit.count, List.countP_append]

/-- The calls of `𝒜′` and `𝒜′⁻¹`. -/
lemma count_prep_unprep (f : Qubits b → ℝ) (p : ∀ k, Sym a g b c k → Bool)
    (hp : ∀ k (gt : Gate k), p k (Sum.inl gt) = false) :
    Circuit.count p (prepProg a g b c f) =
        (if p _ (Sum.inr ⟨Box.P, .fwd⟩) then 1 else 0) + (if p _ (Sum.inr ⟨Box.Y, .fwd⟩) then 1 else 0) +
          (if p _ (Sum.inr ⟨Box.Y, .inv rfl⟩) then 1 else 0) ∧
      Circuit.count p (unprepProg a g b c f) =
        (if p _ (Sum.inr ⟨Box.Y, .fwd⟩) then 1 else 0) + (if p _ (Sum.inr ⟨Box.Y, .inv rfl⟩) then 1 else 0) +
          (if p _ (Sum.inr ⟨Box.P, .inv rfl⟩) then 1 else 0) := by
  constructor
  · rw [prepProg, count_append', count_append', AA.count_ofCircuit p hp]
    simp [Circuit.count, callP, callY, callYinv]
    split_ifs <;> simp_all
  · rw [unprepProg, count_append', count_append', AA.count_ofCircuit p hp]
    simp [Circuit.count, callPinv, callY, callYinv]
    split_ifs <;> simp_all

theorem runCounts : RunCounts := by
  intro a g b c f m
  have hM : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have key := fun (i : Box) (cl : Call) => count_runProg (a := a) (g := g) (b := b) (c := c) f m
    (fun _ s => Sum.elim (fun _ => false) (fun bx => decide (bx.1 = i ∧ bx.2.call = cl)) s)
    (fun _ _ => rfl)
  have pre := fun (i : Box) (cl : Call) => count_prep_unprep (a := a) (g := g) (b := b) (c := c) f
    (fun _ s => Sum.elim (fun _ => false) (fun bx => decide (bx.1 = i ∧ bx.2.call = cl)) s)
    (fun _ _ => rfl)
  have hq := count_runProg (a := a) (g := g) (b := b) (c := c) f m (fun _ s => s.isRight)
    (fun _ _ => rfl)
  have hq' := count_prep_unprep (a := a) (g := g) (b := b) (c := c) f (fun _ s => s.isRight)
    (fun _ _ => rfl)
  unfold Program.calls
  refine ⟨?_, ?_, ?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [key, (pre _ _).1, (pre _ _).2]
    simp [BoxSym.call]
  · rw [key, (pre _ _).1, (pre _ _).2]
    simp [BoxSym.call]
  · rw [key, (pre _ _).1, (pre _ _).2]
    simp [BoxSym.call]
    omega
  · rw [key, (pre _ _).1, (pre _ _).2]
    simp [BoxSym.call]
    omega
  · rw [key, (pre _ _).1, (pre _ _).2]
    simp [BoxSym.call]
  · rw [key, (pre _ _).1, (pre _ _).2]
    simp [BoxSym.call]
  · unfold samples Program.queries
    rw [hq, hq'.1, hq'.2]
    simp
    omega

end

end QCertBench.MEANBOUNDED
