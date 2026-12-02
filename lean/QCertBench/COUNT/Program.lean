import QCertBench.COUNT.Theorems

/-!
# COUNT: `Count(F, 2^p)` as a program

* A round `ctrlGrover` has the operator of AE's round `ctrlIter` with `𝒜 = W`: `W` and `W⁻¹` built
  from Hadamard gates act as the boxes `𝒜` and `𝒜⁻¹` with `𝒜 = W` (`eval_ctrlGrover_eq`). So it is
  controlled `G_F` (AE's `eval_ctrlIter`), and `cf` is AE's `powersQ` (`eval_cf_eq`).
* Step 4 is QFT's circuit for `F_{2^p}`, where AE's program has its inverse. Since
  `F_P = N_P F_P^†`, with `N_P` the permutation `|x⟩ ↦ |P − x⟩` (`qftOp_eq`), the program's final
  state is `N_P ⊗ I` applied to AE's (`eval_countProgram`). Measuring it gives `y` with the
  probability that AE's program gives `P − y` (`prob_negOp`), which is `Count(F, 2^p)`'s
  probability of `y` (`programProb_eq`).
* The counts: `P − 1` calls of controlled `S_F` and nothing else (`countsClaim`).
-/

namespace QCertBench.COUNT

open QCertBench.CIRCUIT QCertBench.Query Matrix

noncomputable section

variable {n : ℕ}

/-! ## A round and `C_F` -/

lemma eval_mapWires_prog {ι : Type} {size : ι → ℕ} {acc : ι → Access} (U : ∀ i, Op (size i))
    {l w : ℕ} (f : Fin l ↪ Fin w) (P : Program ι size acc l) :
    Program.eval U (Circuit.mapWires f P) = embed f (Program.eval U P) :=
  AE.eval_mapWires (interp U) f P

lemma eval_walshOn {w : ℕ} (F : Qubits n → Fin 2) (e : Fin n ↪ Fin w) :
    Program.eval (cBoxes F) (walshOn e : CountProgram n w) = embed e (walsh n) := by
  rw [walshOn, AA.Program.eval_ofCircuit, AE.eval_mapWires]
  rfl

lemma eval_walshInvOn {w : ℕ} (F : Qubits n → Fin 2) (e : Fin n ↪ Fin w) :
    Program.eval (cBoxes F) (walshInvOn e : CountProgram n w) = embed e (walsh n)ᴴ := by
  rw [walshInvOn, AA.Program.eval_ofCircuit, AE.eval_mapWires,
    Circuit.eval_inverse (fun _ g => Gate.mat g) (fun _ g => g.adjoint)
      (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).2)]
  rfl

lemma eval_callCtrlF (F : Qubits n → Fin 2) :
    (callCtrlF (Function.Embedding.refl _) : Instr _ (1 + n)).eval (interp (cBoxes F)) =
      controlled (phaseOracle F) :=
  embed_refl _

/-- A round of BHT's program has the operator of AE's round with `𝒜 = W`. -/
lemma eval_ctrlGrover_eq (F : Qubits n → Fin 2) :
    Program.eval (cBoxes F) (ctrlGrover n) =
      Program.eval (AA.boxes (walsh n) F) (AE.ctrlIter n) := by
  simp only [ctrlGrover, AE.ctrlIter, AA.Program.eval_append, AA.Program.eval_cons,
    AA.Program.eval_nil, one_mul, eval_walshOn, eval_walshInvOn, eval_callCtrlF,
    AE.eval_callCtrlChi, AE.eval_callAinv_natAdd, AE.eval_callA_natAdd,
    AA.Program.eval_ofCircuit]

/-- **A round performs controlled `G_F`.** -/
theorem eval_ctrlGrover (F : Qubits n → Fin 2) :
    Program.eval (cBoxes F) (ctrlGrover n) = controlled (grover F) :=
  (eval_ctrlGrover_eq F).trans (AE.eval_ctrlIter (walsh_unitary n))

lemma eval_flatten_map {ι₁ ι₂ : Type} {s₁ : ι₁ → ℕ} {s₂ : ι₂ → ℕ} {a₁ : ι₁ → Access}
    {a₂ : ι₂ → Access} {w : ℕ} (U₁ : ∀ i, Op (s₁ i)) (U₂ : ∀ i, Op (s₂ i)) {α : Type}
    (l : List α) (f₁ : α → Program ι₁ s₁ a₁ w) (f₂ : α → Program ι₂ s₂ a₂ w)
    (h : ∀ x ∈ l, Program.eval U₁ (f₁ x) = Program.eval U₂ (f₂ x)) :
    Program.eval U₁ (l.map f₁).flatten = Program.eval U₂ (l.map f₂).flatten := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.flatten_cons, List.map_cons, List.flatten_cons, AA.Program.eval_append,
      AA.Program.eval_append, ih fun y hy => h y (List.mem_cons_of_mem _ hy), h x (by simp)]

/-- `C_F` has the operator of AE's `powersQ` with `𝒜 = W`. -/
lemma eval_cf_eq (p : ℕ) (F : Qubits n → Fin 2) :
    Program.eval (cBoxes F) (cf p n) = Program.eval (AA.boxes (walsh n) F) (AE.powersQ p n) := by
  unfold cf AE.powersQ
  refine eval_flatten_map _ _ _ _ _ fun j _ => ?_
  rw [AA.Program.eval_flatten_replicate, AA.Program.eval_flatten_replicate, eval_mapWires_prog,
    eval_mapWires_prog, eval_ctrlGrover_eq]

/-- **`C_F = Λ_{2^p}(G_F)`.** -/
theorem eval_cf (p : ℕ) (F : Qubits n → Fin 2) :
    Program.eval (cBoxes F) (cf p n) =
      KICKBACK.condOp (fun x : Qubits p => grover F ^ toNat x) :=
  (eval_cf_eq p F).trans (AE.eval_powersQ_condOp (walsh_unitary n) p)

/-! ## The relabeling `x ↦ P − x` on `p` qubits -/

/-- The label of `P − x` (mod `P`) on `p` qubits, `P = 2^p`. -/
def negLabel (p : ℕ) (x : Qubits p) : Qubits p :=
  (QFT.labelEquiv p).symm (AE.mirror (QFT.labelEquiv p x))

lemma labelEquiv_negLabel (p : ℕ) (x : Qubits p) :
    QFT.labelEquiv p (negLabel p x) = AE.mirror (QFT.labelEquiv p x) :=
  Equiv.apply_symm_apply _ _

lemma negLabel_negLabel (p : ℕ) (x : Qubits p) : negLabel p (negLabel p x) = x := by
  apply (QFT.labelEquiv p).injective
  rw [labelEquiv_negLabel, labelEquiv_negLabel, mirror_mirror]

lemma negLabel_inj (p : ℕ) (x y : Qubits p) : negLabel p x = negLabel p y ↔ x = y :=
  ⟨fun e => by rw [← negLabel_negLabel p x, e, negLabel_negLabel], fun e => by rw [e]⟩

/-- The permutation `N_P : |x⟩ ↦ |P − x⟩` (mod `P`) on `p` qubits. -/
def negOp (p : ℕ) : Op p :=
  Matrix.of fun x x' => if x' = negLabel p x then 1 else 0

/-- `F_P = N_P F_P^†`. -/
lemma qftOp_eq (p : ℕ) : QFT.qftOp p = negOp p * (QFT.qftOp p)ᴴ := by
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (negLabel p x)]
  · rw [negOp, of_apply, if_pos rfl, one_mul, conjTranspose_apply, QFT.qftOp, submatrix_apply,
      submatrix_apply, labelEquiv_negLabel, ← dft_eq_star_mirror]
  · intro b _ hb
    rw [negOp, of_apply, if_neg hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma negOp_unitary (p : ℕ) : negOp p ∈ unitaryGroup (Qubits p) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext x x''
  rw [Matrix.mul_apply, Finset.sum_eq_single (negLabel p x)]
  · simp only [negOp, conjTranspose_apply, of_apply, one_mul, one_apply]
    by_cases h : x = x''
    · subst h
      simp
    · have h' : ¬ negLabel p x = negLabel p x'' := fun e => h ((negLabel_inj p x x'').1 e)
      simp [h, h']
  · intro b _ hb
    simp [negOp, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma proj_mul_negOp (p : ℕ) (y : Qubits p) :
    proj y * negOp p = negOp p * proj (negLabel p y) := by
  ext x x'
  have hL : (proj y * negOp p) x x' = if x = y ∧ x' = negLabel p y then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [proj, negOp, of_apply, Matrix.single_apply]
      by_cases h1 : x = y <;> by_cases h2 : x' = negLabel p y <;> simp [h1, h2, eq_comm (a := y)]
    · intro b _ hb
      simp [proj, Matrix.single_apply, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : (negOp p * proj (negLabel p y)) x x' =
      if x = y ∧ x' = negLabel p y then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (negLabel p y)]
    · simp only [proj, negOp, of_apply, Matrix.single_apply]
      by_cases h1 : x = y
      · subst h1
        by_cases h2 : x' = negLabel p x
        · simp [h2]
        · simp [h2, Ne.symm h2]
      · have h1' : ¬ negLabel p y = negLabel p x := fun e => h1 ((negLabel_inj p y x).1 e).symm
        simp [h1, h1']
    · intro b _ hb
      simp [proj, Matrix.single_apply, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

/-- Measuring the first `p` wires after `N_P ⊗ I` gives `y` with the probability of `P − y`. -/
lemma prob_negOp {p : ℕ} (Ψ : State (p + n)) (y : Qubits p) :
    prob (measProj (Fin.castAddEmb n)) (act (embed (Fin.castAddEmb n) (negOp p)) Ψ) y =
      prob (measProj (Fin.castAddEmb n)) Ψ (negLabel p y) := by
  rw [prob, prob, measProj, measProj, ← QFT.act_mul_apply, ← embed_mul, proj_mul_negOp, embed_mul,
    QFT.act_mul_apply, AA.norm_act_unitary (embed_mem_unitaryGroup _ (negOp_unitary p))]

/-! ## The program's state and outcomes -/

lemma eval_qft_part (p : ℕ) (F : Qubits n → Fin 2) :
    Program.eval (cBoxes F) (Program.ofCircuit
        (Circuit.mapWires (Fin.castAddEmb n) (QFT.qftCircuit p)) : CountProgram n (p + n)) =
      embed (Fin.castAddEmb n) (negOp p) * embed (Fin.castAddEmb n) (QFT.qftOp p)ᴴ := by
  rw [AA.Program.eval_ofCircuit, AE.eval_mapWires, QFT.eval_qftCircuit, ← embed_mul, ← qftOp_eq]

lemma eval_iqft_part (p : ℕ) (F : Qubits n → Fin 2) :
    Program.eval (AA.boxes (walsh n) F) (Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb n)
        ((QFT.qftCircuit p).inverse fun _ g => g.adjoint)) : AE.AEProgram n (p + n)) =
      embed (Fin.castAddEmb n) (QFT.qftOp p)ᴴ := by
  rw [AA.Program.eval_ofCircuit, AE.eval_mapWires,
    Circuit.eval_inverse (fun _ g => Gate.mat g) (fun _ g => g.adjoint)
      (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).2),
    QFT.eval_qftCircuit]

/-- The program's operator is `N_P ⊗ I` after AE's program with `𝒜 = W`. -/
lemma eval_countProgram (p : ℕ) (F : Qubits n → Fin 2) :
    Program.eval (cBoxes F) (countProgram p n) =
      embed (Fin.castAddEmb n) (negOp p) *
        Program.eval (AA.boxes (walsh n) F) (AE.estAmpProgram p n) := by
  simp only [countProgram, AE.estAmpProgram, AA.Program.eval_append]
  rw [eval_qft_part, eval_iqft_part, eval_cf_eq, eval_walshOn, AA.Program.eval_cons,
    AA.Program.eval_nil, one_mul, AE.eval_callA_natAdd]
  simp only [AA.Program.eval_ofCircuit, mul_assoc]

lemma run_countProgram (p : ℕ) (F : Qubits n → Fin 2) :
    (countProgram p n).run (cBoxes F) (ket 0) =
      act (embed (Fin.castAddEmb n) (negOp p))
        ((AE.estAmpProgram p n).run (AA.boxes (walsh n) F) (ket 0)) := by
  rw [AA.Program.run_eq, AA.Program.run_eq, eval_countProgram, QFT.act_mul_apply]

/-- **The program's outcome `y` has the probability of the outcome `toNat y` of
`Count(F, 2^p)`.** -/
theorem programProb_eq (p : ℕ) (F : Qubits n → Fin 2) (y : Qubits p) :
    programProb p F y = countProb (2 ^ p) F (QFT.labelEquiv p y) := by
  have h := AE.programProb_eq (χ := F) (walsh_unitary n) (negLabel p y)
  rw [AE.programProb] at h
  rw [programProb, run_countProgram, prob_negOp, h, labelEquiv_negLabel, countProb_eq]

/-! ## Theorem 5 and Corollary 2 for the program -/

/-- The Theorem 5 conclusion moves along a relabeling of the outcomes that keeps the output. -/
lemma conclusion5_transfer {Y Y' : Type} [Fintype Y] [Fintype Y'] {N P t : ℕ} (e : Y' ≃ Y)
    {lab : Y → ℕ} {lab' : Y' → ℕ} (hlab : ∀ y, output N P (lab' y) = output N P (lab (e y)))
    {Pr : Y → ℝ} {Pr' : Y' → ℝ} (hP : ∀ y, Pr' y = Pr (e y))
    (h : Theorem5Conclusion N P t lab Pr) : Theorem5Conclusion N P t lab' Pr' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, ?_, ?_⟩
  · rw [hP]
    exact h1 _
  · simp_rw [hP]
    rw [e.sum_comp]
    exact h2
  · refine h3.trans_eq ?_
    symm
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]

/-! ## The counts -/

section Counts

variable (n)

lemma count_walshOn {w : ℕ} (pr : ∀ k, QSym CBox (cSize n) cAccess k → Bool)
    (hp : ∀ k (g : Gate k), pr k (Sum.inl g) = false) (e : Fin n ↪ Fin w) :
    Circuit.count pr (walshOn e : CountProgram n w) = 0 :=
  AA.count_ofCircuit pr hp _

lemma count_walshInvOn {w : ℕ} (pr : ∀ k, QSym CBox (cSize n) cAccess k → Bool)
    (hp : ∀ k (g : Gate k), pr k (Sum.inl g) = false) (e : Fin n ↪ Fin w) :
    Circuit.count pr (walshInvOn e : CountProgram n w) = 0 :=
  AA.count_ofCircuit pr hp _

lemma count_ctrlGrover (pr : ∀ k, QSym CBox (cSize n) cAccess k → Bool)
    (hp : ∀ k (g : Gate k), pr k (Sum.inl g) = false) :
    Circuit.count pr (ctrlGrover n) =
      if pr _ (callCtrlF (n := n) (w := 1 + n) (Function.Embedding.refl _)).gate then 1 else 0 := by
  rw [ctrlGrover, AA.count_append, AA.count_append, AA.count_append, count_walshOn n pr hp,
    count_walshInvOn n pr hp, AA.count_ofCircuit pr hp, AA.count_cons]
  have h0 : Circuit.count pr ([] : Circuit (QSym CBox (cSize n) cAccess) (1 + n)) = 0 := rfl
  rw [h0]
  simp only [zero_add, add_zero]

lemma count_cf (pr : ∀ k, QSym CBox (cSize n) cAccess k → Bool) (p : ℕ) :
    Circuit.count pr (cf p n) = (2 ^ p - 1) * Circuit.count pr (ctrlGrover n) := by
  have hl : ∀ l : List (Fin p), Circuit.count pr ((l.map fun j : Fin p =>
      (List.replicate (2 ^ (j : ℕ)) (Circuit.mapWires (QPE.devWires p n j) (ctrlGrover n))).flatten).flatten) =
      (l.map fun j : Fin p => 2 ^ (j : ℕ)).sum * Circuit.count pr (ctrlGrover n) := by
    intro l
    induction l with
    | nil => simp [Circuit.count]
    | cons j l ih =>
      rw [List.map_cons, List.flatten_cons, AA.count_append, ih, AA.count_flatten_replicate,
        AE.count_mapWires, List.map_cons, List.sum_cons, add_mul]
  rw [cf, hl, AE.sum_two_pow]

lemma count_countProgram (pr : ∀ k, QSym CBox (cSize n) cAccess k → Bool)
    (hp : ∀ k (g : Gate k), pr k (Sum.inl g) = false) (p : ℕ) :
    Circuit.count pr (countProgram p n) = (2 ^ p - 1) * Circuit.count pr (ctrlGrover n) := by
  rw [countProgram, AA.count_append, AA.count_append, AA.count_append, count_walshOn n pr hp,
    AA.count_ofCircuit pr hp, count_cf, AA.count_ofCircuit pr hp]
  simp only [zero_add, add_zero]

/-- **What the program calls**, with `P = 2^p`: controlled `S_F` `P − 1` times, and nothing else. -/
theorem countsClaim (p n : ℕ) :
    (countProgram p n).calls CBox.F Call.ctrl = 2 ^ p - 1 ∧
    (countProgram p n).queries = 2 ^ p - 1 := by
  refine ⟨?_, ?_⟩
  · rw [Program.calls, count_countProgram n _ (fun _ _ => rfl),
      count_ctrlGrover n _ (fun _ _ => rfl)]
    simp [callCtrlF, BoxSym.call]
  · rw [Program.queries, count_countProgram n _ (fun _ _ => rfl),
      count_ctrlGrover n _ (fun _ _ => rfl)]
    simp [callCtrlF]

end Counts

/-- **`RegisterProgram`.** -/
theorem registerProgram : RegisterProgram := by
  refine ⟨countsClaim, fun p n F => ⟨eval_ctrlGrover F, eval_cf p F,
    fun y => programProb_eq p F y, fun _ _ => ?_, fun ht c hc => ?_⟩⟩
  · exact conclusion5_transfer (QFT.labelEquiv p) (fun y => by rw [QFT.labelEquiv_apply])
      (fun y => programProb_eq p F y) (theorem5_all F (2 ^ p))
  · refine (corollary2 n F ht (2 ^ p) c hc).trans_eq ?_
    symm
    refine Finset.sum_equiv (QFT.labelEquiv p) (fun y => ?_) fun y _ => programProb_eq p F y
    simp [QFT.labelEquiv_apply]

end

end QCertBench.COUNT
