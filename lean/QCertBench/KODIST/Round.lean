import QCertBench.KODIST.Count
import QCertBench.KODIST.Rot
import QCertBench.QUBSIM.Program
import QCertBench.QPE.Run

/-!
# KODIST: a round is controlled-`𝒰` (KO Remark 3.3)

* `eval_phaseRoutine`: the phase routine is `controlled (diag e^{iθ(v)})` on the value bits.
* `eval_round`: a round is `controlled W`, `W = P R P† Y† D Y` on the work register (with the
  control `0`, `P P† = Y†Y = 1`); through block operators `cdiag A₀ A₁ = |0⟩⟨0| ⊗ A₀ + |1⟩⟨1| ⊗ A₁`.
* `act_W`: on `v ⊗ |0⟩`, `Y†DY` multiplies each outcome `ℓ` by `e^{iα(κ y_ℓ)}` (`ROT_{κy}`), and
  `P R P†` is `REFL_p` on the code register.
* `controlledRound`: the claim `ControlledRound`.
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix
open scoped Kronecker

noncomputable section

/-! ## Block operators on a control qubit and a register -/

/-- `|0⟩⟨0| ⊗ A₀ + |1⟩⟨1| ⊗ A₁`, the control on the first wire. -/
def cdiag {n : ℕ} (A₀ A₁ : Op n) : Op (1 + n) :=
  reindex (Fin.appendEquiv 1 n) (Fin.appendEquiv 1 n) (proj ![0] ⊗ₖ A₀ + proj ![1] ⊗ₖ A₁)

lemma controlled_eq_cdiag {n : ℕ} (B : Op n) : controlled B = cdiag 1 B :=
  rfl

lemma proj01_sum : (proj ![0] + proj ![1] : Op 1) = 1 := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y]
  generalize x 0 = s
  generalize y 0 = t
  fin_cases s <;> fin_cases t <;> simp [proj]

lemma proj_mul_proj {s t : Fin 2} :
    (proj ![s] : Op 1) * proj ![t] = if s = t then proj ![s] else 0 := by
  unfold proj
  by_cases h : s = t
  · subst h
    rw [Matrix.single_mul_single_same, mul_one, ite_eq_left rfl]
  · rw [Matrix.single_mul_single_of_ne, ite_eq_right h]
    intro h'
    exact h (by simpa using congrFun h' 0)

lemma embed_natAdd_eq_cdiag {n : ℕ} (A : Op n) : embed (Fin.natAddEmb 1) A = cdiag A A := by
  rw [embed_natAddEmb, cdiag, ← Matrix.add_kronecker, proj01_sum]

lemma cdiag_mul {n : ℕ} (A₀ A₁ B₀ B₁ : Op n) :
    cdiag A₀ A₁ * cdiag B₀ B₁ = cdiag (A₀ * B₀) (A₁ * B₁) := by
  rw [cdiag, cdiag, cdiag, reindex_mul_reindex]
  congr 1
  rw [add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, proj_mul_proj, proj_mul_proj,
    proj_mul_proj, proj_mul_proj]
  simp

/-! ## The wires of a round as lifts of wires of the work register -/

variable {a g b c : ℕ}

/-- The code register inside the work register. -/
def codeWork (a g b c : ℕ) : Fin (a + g) ↪ Fin ((a + g) + (b + c)) :=
  Fin.castAddEmb (b + c)

/-- The value bits inside the work register. -/
def valWork (a g b c : ℕ) : Fin b ↪ Fin ((a + g) + (b + c)) :=
  (Fin.castAddEmb c).trans (Fin.natAddEmb (a + g))

/-- `Y`'s wires inside the work register. -/
def yWork (a g b c : ℕ) : Fin (a + (b + c)) ↪ Fin ((a + g) + (b + c)) :=
  appendEmb ((Fin.castAddEmb g).trans (Fin.castAddEmb (b + c))) (Fin.natAddEmb (a + g)) (by
    intro i j h
    have h' := congrArg Fin.val h
    simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      Fin.val_castAdd, Fin.val_natAdd] at h'
    omega)

lemma codeW_eq : codeW a g b c = (codeWork a g b c).trans (Fin.natAddEmb 1) :=
  rfl

lemma valW_eq : valW a g b c = (valWork a g b c).trans (Fin.natAddEmb 1) :=
  rfl

lemma yW_eq : yW a g b c = (yWork a g b c).trans (Fin.natAddEmb 1) := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [yW, yWork, appendEmb, codeW, valAncW, workW, Fin.append_left, Fin.append_right]

lemma reflW_eq : reflW a g b c = QUBSIM.liftW (codeWork a g b c) := by
  refine Function.Embedding.ext fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · show Fin.append (ctrlW _) (codeW a g b c) (Fin.castAdd _ i) =
      Fin.append (fun _ : Fin 1 => Fin.castAdd _ 0) (fun j => Fin.natAdd 1 (codeWork a g b c j))
        (Fin.castAdd _ i)
    rw [Fin.append_left, Fin.append_left, Fin.fin_one_eq_zero i]
    rfl
  · show Fin.append (ctrlW _) (codeW a g b c) (Fin.natAdd 1 i) =
      Fin.append (fun _ : Fin 1 => Fin.castAdd _ 0) (fun j => Fin.natAdd 1 (codeWork a g b c j))
        (Fin.natAdd 1 i)
    rw [Fin.append_right, Fin.append_right]
    rfl

lemma phaseW_eq : phaseW a g b c = QUBSIM.liftW (valWork a g b c) := by
  refine Function.Embedding.ext fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · show Fin.append (ctrlW _) (valW a g b c) (Fin.castAdd _ i) =
      Fin.append (fun _ : Fin 1 => Fin.castAdd _ 0) (fun j => Fin.natAdd 1 (valWork a g b c j))
        (Fin.castAdd _ i)
    rw [Fin.append_left, Fin.append_left, Fin.fin_one_eq_zero i]
    rfl
  · show Fin.append (ctrlW _) (valW a g b c) (Fin.natAdd 1 i) =
      Fin.append (fun _ : Fin 1 => Fin.castAdd _ 0) (fun j => Fin.natAdd 1 (valWork a g b c j))
        (Fin.natAdd 1 i)
    rw [Fin.append_right, Fin.append_right]
    rfl

/-! ## The phase routine -/

/-- `e^{iθ}` on `|1⋯1⟩` and `1` on the other basis states. -/
def allOnesPhase {k : ℕ} (θ : ℝ) (z : Qubits k) : ℂ :=
  if ∀ i, z i = 1 then Complex.exp ((θ : ℂ) * Complex.I) else 1

lemma act_phase_allOnes (θ : ℝ) (z : Qubits 1) :
    act (Gate.phase θ).mat (ket z) = allOnesPhase θ z • ket z := by
  have hz : z = ![z 0] := qubits1_eq z
  generalize z 0 = s at hz
  subst hz
  show act (op1 (phaseMat θ)) (ket ![s]) = _
  rw [act_op1_ket]
  fin_cases s <;> simp [phaseMat, allOnesPhase]

lemma act_controlled_allOnesPhase {k : ℕ} (θ : ℝ) (U : Op k)
    (hU : ∀ t, act U (ket t) = allOnesPhase θ t • ket t) (z : Qubits (1 + k)) :
    act (controlled U) (ket z) = allOnesPhase θ z • ket z := by
  obtain ⟨s, t, rfl⟩ : ∃ (s : Fin 2) (t : Qubits k), z = Fin.append ![s] t := by
    refine ⟨z (Fin.castAdd k 0), fun j => z (Fin.natAdd 1 j), (eq_append_iff _ _ _).2 ⟨?_, rfl⟩⟩
    funext i
    fin_cases i
    rfl
  have hsign : allOnesPhase θ (Fin.append ![s] t) = if s = 1 then allOnesPhase θ t else 1 := by
    simp only [allOnesPhase, Fin.forall_fin_add, Fin.append_left, Fin.append_right,
      Fin.forall_fin_one]
    by_cases hs : s = 1 <;> simp [hs]
  rw [hsign, ← tensor_ket, act_controlled_tensor]
  fin_cases s
  · simp [act_one]
  · simp [hU, tensor_smul_right]

lemma act_mcPhase (θ : ℝ) :
    ∀ (k : ℕ) (z : Qubits (mcPhase θ k).1),
      act (mcPhase θ k).2.mat (ket z) = allOnesPhase θ z • ket z
  | 0, z => act_phase_allOnes θ z
  | k + 1, z => act_controlled_allOnesPhase θ (mcPhase θ k).2.mat (act_mcPhase θ k) z

lemma act_mcPhase_wires (θ : ℝ) (k : ℕ) (y : Qubits (1 + k)) :
    act (embed (finCongr ((mcPhase_arity θ k).trans (Nat.add_comm k 1))).toEmbedding
      (mcPhase θ k).2.mat) (ket y) = allOnesPhase θ y • ket y := by
  rw [AA.act_embed_ket_of_diag _ _ (act_mcPhase θ k)]
  congr 1
  unfold allOnesPhase
  congr 1
  apply propext
  constructor
  · intro h j
    have := h ((finCongr ((mcPhase_arity θ k).trans (Nat.add_comm k 1))).symm j)
    simpa using this
  · intro h i
    exact h _

/-- The flips of `flipZeros v`. -/
def flipLabel {k : ℕ} (v : Qubits k) (z : Qubits (1 + k)) : Qubits (1 + k) :=
  fun j => if j ∈ ((List.finRange k).filter fun i => v i = 0).map (Fin.natAdd 1) then 1 - z j
    else z j

lemma act_flipZeros {k : ℕ} (v : Qubits k) (z : Qubits (1 + k)) :
    act (Circuit.eval (fun _ gt => gt.mat) (flipZeros v)) (ket z) = ket (flipLabel v z) := by
  have hl : flipZeros v = (((List.finRange k).filter fun i => v i = 0).map (Fin.natAdd 1)).map
      fun i => (⟨Gate.X, AA.wire i⟩ : Instr Gate (1 + k)) := by
    rw [flipZeros, List.map_map]
    rfl
  rw [hl, AA.act_xList]
  · rfl
  · exact ((List.nodup_finRange k).filter _).map (Fin.natAdd_injective _ 1)

lemma flipLabel_flipLabel {k : ℕ} (v : Qubits k) (z : Qubits (1 + k)) :
    flipLabel v (flipLabel v z) = z := by
  funext j
  unfold flipLabel
  split_ifs <;> simp

/-- All flipped bits are `1` exactly when the control is `1` and the value bits are `v`. -/
lemma flipLabel_allOnes {k : ℕ} (v : Qubits k) (z : Qubits (1 + k)) :
    (∀ j, flipLabel v z j = 1) ↔
      z (Fin.castAdd k 0) = 1 ∧ (fun i => z (Fin.natAdd 1 i)) = v := by
  constructor
  · intro h
    refine ⟨?_, funext fun i => ?_⟩
    · have := h (Fin.castAdd k 0)
      unfold flipLabel at this
      rw [ite_eq_right] at this
      · exact this
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, not_exists,
          not_and]
        intro i _ hi
        exact castAdd_ne_natAdd 0 i hi.symm
    · have := h (Fin.natAdd 1 i)
      unfold flipLabel at this
      by_cases hv : v i = 0
      · rw [ite_eq_left (List.mem_map.2 ⟨i, by simp [hv], rfl⟩)] at this
        rw [hv]
        omega
      · rw [ite_eq_right] at this
        · have : v i = 1 := by omega
          rw [this, ‹z (Fin.natAdd 1 i) = 1›]
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, not_exists,
            not_and]
          intro i' hi' heq
          rw [Fin.natAdd_inj] at heq
          subst heq
          exact hv (by simpa using hi')
  · rintro ⟨h0, hv⟩ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.fin_one_eq_zero i]
      unfold flipLabel
      rw [ite_eq_right]
      · exact h0
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, not_exists,
          not_and]
        intro i' _ hi
        exact castAdd_ne_natAdd 0 i' hi.symm
    · have hz : z (Fin.natAdd 1 i) = v i := congrFun hv i
      unfold flipLabel
      by_cases hvi : v i = 0
      · rw [ite_eq_left (List.mem_map.2 ⟨i, by simp [hvi], rfl⟩), hz, hvi]
        rfl
      · rw [ite_eq_right, hz]
        · omega
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, not_exists,
            not_and]
          intro i' hi' heq
          rw [Fin.natAdd_inj] at heq
          subst heq
          exact hvi (by simpa using hi')

/-- The routine for one value `v` multiplies `|z⟩` by `e^{iθ}` when the control is `1` and the
value bits are `v`. -/
lemma act_phaseFor {k : ℕ} (θ : ℝ) (v : Qubits k) (z : Qubits (1 + k)) :
    act (Circuit.eval (fun _ gt => gt.mat) (phaseFor θ v)) (ket z) =
      (if z (Fin.castAdd k 0) = 1 ∧ (fun i => z (Fin.natAdd 1 i)) = v then
        Complex.exp ((θ : ℂ) * Complex.I) else 1) • ket z := by
  rw [phaseFor, Circuit.eval_append, Circuit.eval_append, QFT.act_mul_apply, QFT.act_mul_apply,
    act_flipZeros, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  have hI : Instr.eval (fun _ gt => gt.mat) (⟨(mcPhase θ k).2,
      (finCongr ((mcPhase_arity θ k).trans (Nat.add_comm k 1))).toEmbedding⟩ : Instr Gate (1 + k)) =
      embed (finCongr ((mcPhase_arity θ k).trans (Nat.add_comm k 1))).toEmbedding
        (mcPhase θ k).2.mat := rfl
  rw [hI, act_mcPhase_wires, map_smul, act_flipZeros, flipLabel_flipLabel]
  congr 1
  simp only [allOnesPhase, flipLabel_allOnes]

lemma act_flatten_map_diag {k : ℕ} {α : Type*} (l : List α) (f : α → Circuit Gate k)
    (s : α → Qubits k → ℂ)
    (hs : ∀ x z, act (Circuit.eval (fun _ gt => gt.mat) (f x)) (ket z) = s x z • ket z)
    (z : Qubits k) :
    act (Circuit.eval (fun _ gt => gt.mat) (l.map f).flatten) (ket z) =
      (l.map fun x => s x z).prod • ket z := by
  induction l with
  | nil => simp [act_one]
  | cons x l ih =>
    rw [List.map_cons, List.flatten_cons, Circuit.eval_append, QFT.act_mul_apply, hs x z,
      map_smul, ih, smul_smul, List.map_cons, List.prod_cons, mul_comm]

/-- **The phase routine** is `controlled (diag e^{iθ(v)})` on the value bits. -/
theorem eval_phaseRoutine (k : ℕ) (θ : Qubits k → ℝ) :
    Circuit.eval (fun _ gt => gt.mat) (phaseRoutine k θ) =
      controlled (Matrix.diagonal fun v => Complex.exp ((θ v : ℂ) * Complex.I)) := by
  refine QFT.op_ext_ket fun z => ?_
  let e := (QFT.labelEquiv k).symm
  rw [phaseRoutine, act_flatten_map_diag _ _
    (fun i z' => if z' (Fin.castAdd k 0) = 1 ∧ (fun j => z' (Fin.natAdd 1 j)) = e i then
      Complex.exp ((θ (e i) : ℂ) * Complex.I) else 1) (fun i z' => act_phaseFor _ _ z'),
    ← Fin.prod_univ_def]
  rw [Fintype.prod_equiv e (fun i => if z (Fin.castAdd k 0) = 1 ∧
      (fun j => z (Fin.natAdd 1 j)) = e i then Complex.exp ((θ (e i) : ℂ) * Complex.I) else 1)
    (fun v => if z (Fin.castAdd k 0) = 1 ∧ (fun j => z (Fin.natAdd 1 j)) = v then
      Complex.exp ((θ v : ℂ) * Complex.I) else 1) (fun i => rfl)]
  rw [Finset.prod_eq_single (fun j => z (Fin.natAdd 1 j))]
  · obtain ⟨s, t, rfl⟩ : ∃ (s : Fin 2) (t : Qubits k), z = Fin.append ![s] t := by
      refine ⟨z (Fin.castAdd k 0), fun j => z (Fin.natAdd 1 j),
        (eq_append_iff _ _ _).2 ⟨?_, rfl⟩⟩
      funext i
      fin_cases i
      rfl
    simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_fin_one]
    rw [← tensor_ket, act_controlled_tensor]
    fin_cases s
    · simp [act_one]
    · have hD : act (Matrix.diagonal fun v => Complex.exp ((θ v : ℂ) * Complex.I)) (ket t) =
          Complex.exp ((θ t : ℂ) * Complex.I) • ket t := by
        ext x
        rw [act_ket, PiLp.smul_apply, ket_apply, smul_eq_mul]
        by_cases hx : x = t
        · subst hx
          simp
        · simp [hx]
      simp [hD, tensor_smul_right]
  · intro v _ hv
    rw [ite_eq_right]
    exact fun h => hv h.2.symm
  · simp

/-! ## The round -/

variable (a g b c)

/-- `W = P R P† Y† D Y` on the work register. -/
def roundW (dec : Qubits b → ℝ) (κ : ℝ) (P : Op (a + g)) (Y : Op (a + (b + c))) :
    Op ((a + g) + (b + c)) :=
  embed (codeWork a g b c) P * embed (codeWork a g b c) ((2 : ℂ) • proj 0 - 1) *
    embed (codeWork a g b c) Pᴴ * embed (yWork a g b c) Yᴴ *
    embed (valWork a g b c)
      (Matrix.diagonal fun v => Complex.exp ((angle (κ * dec v) : ℂ) * Complex.I)) *
    embed (yWork a g b c) Y

variable {a g b c}

/-- **A round is controlled-`W`.** -/
theorem eval_round (dec : Qubits b → ℝ) (κ : ℝ) (P : Op (a + g)) (Y : Op (a + (b + c)))
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    (round a g b c dec κ).eval (boxes a g b c P Y) = controlled (roundW a g b c dec κ P Y) := by
  have hPP : P * Pᴴ = 1 := (mem_unitaryGroup_iff).1 hP
  have hYY : Yᴴ * Y = 1 := (mem_unitaryGroup_iff').1 hY
  rw [round, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit,
    AE.eval_mapWires, AE.eval_mapWires, AE.eval_ctrlZeroRefl, eval_phaseRoutine,
    AA.Program.eval_cons, AA.Program.eval_nil, AA.Program.eval_cons, AA.Program.eval_cons,
    AA.Program.eval_nil, AA.Program.eval_cons, AA.Program.eval_nil, one_mul, one_mul, one_mul]
  have eP : (callOn (a := a) (g := g) (b := b) (c := c) Box.P BoxSym.fwd
      (codeW a g b c)).eval (interp (boxes a g b c P Y)) = embed (codeW a g b c) P := rfl
  have ePi : (callOn (a := a) (g := g) (b := b) (c := c) Box.P (BoxSym.inv rfl)
      (codeW a g b c)).eval (interp (boxes a g b c P Y)) = embed (codeW a g b c) Pᴴ := rfl
  have eY : (callOn (a := a) (g := g) (b := b) (c := c) Box.Y BoxSym.fwd
      (yW a g b c)).eval (interp (boxes a g b c P Y)) = embed (yW a g b c) Y := rfl
  have eYi : (callOn (a := a) (g := g) (b := b) (c := c) Box.Y (BoxSym.inv rfl)
      (yW a g b c)).eval (interp (boxes a g b c P Y)) = embed (yW a g b c) Yᴴ := rfl
  rw [eP, ePi, eY, eYi, codeW_eq, yW_eq, reflW_eq, phaseW_eq, ← QUBSIM.controlled_embed,
    ← QUBSIM.controlled_embed, AE.embed_trans, AE.embed_trans, AE.embed_trans, AE.embed_trans,
    embed_natAdd_eq_cdiag, embed_natAdd_eq_cdiag, embed_natAdd_eq_cdiag, embed_natAdd_eq_cdiag,
    controlled_eq_cdiag, controlled_eq_cdiag, controlled_eq_cdiag, cdiag_mul, cdiag_mul,
    cdiag_mul, cdiag_mul, cdiag_mul, roundW]
  have hPw : embed (codeWork a g b c) P * embed (codeWork a g b c) Pᴴ = 1 := by
    rw [← embed_mul, hPP, embed_one]
  have hYw : embed (yWork a g b c) Yᴴ * embed (yWork a g b c) Y = 1 := by
    rw [← embed_mul, hYY, embed_one]
  congr 1
  · simp only [one_mul]
    rw [mul_assoc (embed _ Pᴴ), hYw, mul_one, hPw]
  · simp only [mul_assoc]

/-! ## `W` on the code subspace -/

lemma tensor_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → State m) (w : State n) :
    tensor (∑ i ∈ s, f i) w = ∑ i ∈ s, tensor (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tensor_add_left, ih]

lemma append_comp_yWork (x : Qubits (a + g)) (u : Qubits (b + c)) :
    (Fin.append x u : Qubits ((a + g) + (b + c))) ∘ yWork a g b c = Fin.append (outcome x) u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · show Fin.append x u (Fin.append _ _ (Fin.castAdd (b + c) j)) = _
    rw [Fin.append_left, Fin.append_left]
    simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply]
    rw [Fin.append_left]
    rfl
  · show Fin.append x u (Fin.append _ _ (Fin.natAdd a j)) = _
    rw [Fin.append_right, Fin.append_right]
    simp only [Fin.natAddEmb_apply]
    rw [Fin.append_right]

lemma fill_yWork (x : Qubits (a + g)) (u u' : Qubits (b + c)) :
    fill (yWork a g b c) (Fin.append (outcome x) u') (Fin.append x u) = Fin.append x u' := by
  rw [← append_comp_yWork x u']
  refine fill_of_agree fun j hj => ?_
  induction j using Fin.addCases with
  | left j' => rw [Fin.append_left, Fin.append_left]
  | right j' =>
    have h : yWork a g b c (Fin.natAdd a j') = Fin.natAdd (a + g) j' := by
      show Fin.append _ _ (Fin.natAdd a j') = _
      rw [Fin.append_right]
      rfl
    exact absurd h (hj (Fin.natAdd a j'))

lemma act_Yw {Y : Op (a + (b + c))} {code : Qubits a → Qubits b}
    (hY : IsValueOracle a b c Y code) (x : Qubits (a + g)) :
    act (embed (yWork a g b c) Y) (ket (Fin.append x 0)) =
      ket (Fin.append x (Fin.append (code (outcome x)) 0)) := by
  have hent : ∀ v, Y v (Fin.append (outcome x) 0) =
      if v = Fin.append (outcome x) (Fin.append (code (outcome x)) 0) then 1 else 0 := by
    intro v
    have h := hY.2 (outcome x)
    rw [tensor_ket, tensor_ket, tensor_ket] at h
    have h' := congrArg (fun φ : State (a + (b + c)) => φ v) h
    simpa only [act_ket, ket_apply] using h'
  rw [QPE.act_embed_ket, append_comp_yWork, Finset.sum_eq_single
    (Fin.append (outcome x) (Fin.append (code (outcome x)) 0))]
  · rw [hent, ite_eq_left rfl, one_smul, fill_yWork]
  · intro v _ hv
    rw [hent, ite_eq_right hv, zero_smul]
  · simp

lemma act_Dw (θ : Qubits b → ℝ) (x : Qubits (a + g)) (u : Qubits b) (u₂ : Qubits c) :
    act (embed (valWork a g b c) (Matrix.diagonal fun v => Complex.exp ((θ v : ℂ) * Complex.I)))
        (ket (Fin.append x (Fin.append u u₂))) =
      Complex.exp ((θ u : ℂ) * Complex.I) • ket (Fin.append x (Fin.append u u₂)) := by
  have hcomp : (Fin.append x (Fin.append u u₂) : Qubits ((a + g) + (b + c))) ∘
      valWork a g b c = u := by
    funext i
    show Fin.append x (Fin.append u u₂) (Fin.natAdd (a + g) (Fin.castAdd c i)) = u i
    rw [Fin.append_right, Fin.append_left]
  rw [AA.act_embed_ket_of_diag _ (fun v => Complex.exp ((θ v : ℂ) * Complex.I)), hcomp]
  · intro z
    ext t
    rw [act_ket, PiLp.smul_apply, ket_apply, smul_eq_mul]
    by_cases ht : t = z
    · subst ht
      simp
    · simp [ht]

lemma act_YDY {Y : Op (a + (b + c))} {code : Qubits a → Qubits b}
    (hY : IsValueOracle a b c Y code) (θ : Qubits b → ℝ) (x : Qubits (a + g)) :
    act (embed (yWork a g b c) Yᴴ *
        embed (valWork a g b c) (Matrix.diagonal fun v => Complex.exp ((θ v : ℂ) * Complex.I)) *
        embed (yWork a g b c) Y) (ket (Fin.append x 0)) =
      Complex.exp ((θ (code (outcome x)) : ℂ) * Complex.I) • ket (Fin.append x 0) := by
  have hYY : Yᴴ * Y = 1 := (mem_unitaryGroup_iff').1 hY.1
  rw [act_mul_apply, act_mul_apply, act_Yw hY, act_Dw, map_smul, ← act_Yw hY,
    ← act_mul_apply, ← embed_mul, hYY, embed_one, act_one_apply]

/-- `ROT_y|x⟩ = e^{iα(y(outcome x))}|x⟩`. -/
lemma act_rot_ket (y : Qubits a → ℝ) (x : Qubits (a + g)) :
    act (rot y) (ket x) = Complex.exp ((angle (y (outcome x)) : ℂ) * Complex.I) • ket x := by
  ext t
  rw [act_ket, PiLp.smul_apply, ket_apply, smul_eq_mul, rot]
  by_cases ht : t = x
  · subst ht
    simp
  · simp [ht]

lemma state_eq_sum {n : ℕ} (v : State n) : v = ∑ x, v x • ket x := by
  ext z
  rw [AE.sum_ket_apply]

lemma act_codeWork (M : Op (a + g)) (v : State (a + g)) (w : State (b + c)) :
    act (embed (codeWork a g b c) M) (tensor v w) = tensor (act M v) w := by
  rw [codeWork, embed_castAddEmb, act_reindex_kronecker, act_one_apply]

/-- **`W` acts as `𝒰 = REFL_p · ROT_{κy}` on the code subspace.** -/
theorem act_roundW (dec : Qubits b → ℝ) (κ : ℝ) {P : Op (a + g)} {Y : Op (a + (b + c))}
    {code : Qubits a → Qubits b} (hY : IsValueOracle a b c Y code) (v : State (a + g)) :
    act (roundW a g b c dec κ P Y) (tensor v (ket 0)) =
      tensor (act (koU P fun ℓ => κ * value dec code ℓ) v) (ket 0) := by
  have hsplit : roundW a g b c dec κ P Y =
      embed (codeWork a g b c) (refl P) *
        (embed (yWork a g b c) Yᴴ * embed (valWork a g b c)
          (Matrix.diagonal fun v => Complex.exp ((angle (κ * dec v) : ℂ) * Complex.I)) *
          embed (yWork a g b c) Y) := by
    rw [roundW, refl, embed_mul, embed_mul]
    noncomm_ring
  have hbasis : ∀ x : Qubits (a + g),
      act (embed (yWork a g b c) Yᴴ * embed (valWork a g b c)
          (Matrix.diagonal fun v => Complex.exp ((angle (κ * dec v) : ℂ) * Complex.I)) *
          embed (yWork a g b c) Y) (tensor (ket x) (ket 0)) =
        tensor (act (rot fun ℓ => κ * value dec code ℓ) (ket x)) (ket 0) := by
    intro x
    rw [tensor_ket, act_YDY hY, act_rot_ket, tensor_smul_left, tensor_ket]
    rfl
  rw [hsplit, act_mul_apply, koU, act_mul_apply (refl P), state_eq_sum v, tensor_sum_left,
    map_sum, map_sum, map_sum, map_sum, tensor_sum_left]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensor_smul_left, map_smul, map_smul, hbasis, act_codeWork, map_smul, map_smul,
    tensor_smul_left]

/-- **The claim `ControlledRound`** (KO Remark 3.3). -/
theorem controlledRound : ControlledRound := by
  intro a g b c dec κ P Y code hP hY
  refine ⟨⟨roundW a g b c dec κ P Y, eval_round dec κ P Y hP hY.1, act_roundW dec κ hY⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Program.calls, count_round a g b c dec κ _ (fun _ _ => rfl)]
    simp [callOn, BoxSym.call]
  · rw [Program.calls, count_round a g b c dec κ _ (fun _ _ => rfl)]
    simp [callOn, BoxSym.call]
  · rw [Program.calls, count_round a g b c dec κ _ (fun _ _ => rfl)]
    simp [callOn, BoxSym.call]
  · rw [Program.calls, count_round a g b c dec κ _ (fun _ _ => rfl)]
    simp [callOn, BoxSym.call]
  · rw [Program.queries, count_round a g b c dec κ _ (fun _ _ => rfl)]
    simp [callOn]

end

end QCertBench.KODIST
