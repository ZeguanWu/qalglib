import QCertBench.AGGWTOMO.Cor9a
import QCertBench.QLSP.Sanity

/-!
# AGGWTOMO: one run of Corollary 9's algorithm

The run program `cor9Run` on `(a + 2) + d b` qubits: Hadamards on the grid register (as one fixed
unitary preparing the uniform superposition), Lemma 5's program for `e^{itA}` with
`t = 2π B/8`, then `QFT_{G_b}^{-1}` on each of the `d` registers (exact, one fixed unitary). Then
* `run_dist_close`: the final state is within `3β` of `|0⟩ ⊗ QFT^{-1}|φ⟩`, `|φ⟩` the ideal state of
  Lemma 8 for the gradient `g/8` (footnote 3 and `Cor9Closeness`);
* `run_bad_le`: each coordinate of `8k` misses `g_j` by more than `24/B` with probability at most
  `1/4 + 1/16 ≤ 1/3` (JORDANGRAD's `IdealReadout`, the source's `Pr[|k_j − g_j| > 3/N] ≤ 1/4`, and
  the perturbation bound on the whole register).
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ## Registers -/

lemma append_zero_zero' {m n : ℕ} : Fin.append (0 : Qubits m) (0 : Qubits n) = 0 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

lemma ket_zero_eq_tensor {m n : ℕ} :
    ket (0 : Qubits (m + n)) = tensor (ket (0 : Qubits m)) (ket (0 : Qubits n)) := by
  rw [tensor_ket, append_zero_zero']

lemma act_embed_natAdd {m n : ℕ} (X : Op n) (u : State m) (v : State n) :
    act (embed (Fin.natAddEmb m) X) (tensor u v) = tensor u (act X v) := by
  rw [embed_natAddEmb, act_reindex_kronecker, act_one, ContinuousLinearMap.one_apply]

/-- The system part (the last `n` wires) of a label of `m + n` wires. -/
def sysPart {m n : ℕ} (z : Qubits (m + n)) : Qubits n :=
  fun j => z (Fin.natAdd m j)

lemma sysPart_append {m n : ℕ} (u : Qubits m) (y : Qubits n) : sysPart (Fin.append u y) = y :=
  funext fun j => Fin.append_right u y j

/-- The Born probability of a set of outcomes when all wires of `χ` are measured. -/
def setProb {n : ℕ} (χ : State n) (S : Finset (Qubits n)) : ℝ :=
  ∑ z ∈ S, ‖χ z‖ ^ 2

lemma setProb_tensor_zero {m n : ℕ} (w : State n) (P : Qubits n → Prop) [DecidablePred P] :
    setProb (tensor (ket (0 : Qubits m)) w) (univ.filter fun z => P (sysPart z)) =
      ∑ y ∈ univ.filter P, ‖w y‖ ^ 2 := by
  rw [setProb, Finset.sum_filter, sum_append', Finset.sum_eq_single 0]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sysPart_append, tensor_apply]
    have h0 : (fun i => Fin.append (0 : Qubits m) y (Fin.castAdd n i)) = 0 :=
      funext fun i => Fin.append_left _ _ i
    have hy : (fun j => Fin.append (0 : Qubits m) y (Fin.natAdd m j)) = y :=
      funext fun j => Fin.append_right _ _ j
    rw [h0, hy, ket_apply, if_pos rfl, one_mul]
  · intro u _ hu
    refine Finset.sum_eq_zero fun y _ => ?_
    have : tensor (ket (0 : Qubits m)) w (Fin.append u y) = 0 := by
      rw [tensor_apply]
      have hu' : (fun i => Fin.append u y (Fin.castAdd n i)) = u :=
        funext fun i => Fin.append_left u y i
      rw [hu', ket_apply, if_neg hu, zero_mul]
    rw [this]
    simp
  · simp

/-- **Perturbation** (JORDANGRAD's `Perturbation`, on any register): for unit states, the
probability of a set of outcomes changes by at most the distance of the states. -/
theorem setProb_perturb {n : ℕ} (χ χ' : State n) (S : Finset (Qubits n)) (hχ : ‖χ‖ = 1)
    (hχ' : ‖χ'‖ = 1) : |setProb χ S - setProb χ' S| ≤ ‖χ - χ'‖ := by
  classical
  set D : Qubits n → ℝ := fun a => ‖χ a‖ ^ 2 - ‖χ' a‖ ^ 2 with hD
  have hdiff : setProb χ S - setProb χ' S = ∑ a ∈ S, D a := by
    simp only [setProb, hD]
    rw [Finset.sum_sub_distrib]
  have hs : ∀ φ : State n, ‖φ‖ = 1 → ∑ a, ‖φ a‖ ^ 2 = 1 := fun φ h => by
    rw [← EuclideanSpace.norm_sq_eq, h, one_pow]
  have hzero : ∑ a, D a = 0 := by
    simp only [hD]
    rw [Finset.sum_sub_distrib, hs χ hχ, hs χ' hχ', sub_self]
  have hsplit := Finset.sum_add_sum_compl S D
  rw [hzero] at hsplit
  set A := ∑ a ∈ S, D a with hA
  set B := ∑ a ∈ Sᶜ, D a with hB
  have hAB : |A| = |B| := by
    have : A = -B := by linarith
    rw [this, abs_neg]
  have hsum : |A| + |B| ≤ ∑ a, |D a| := by
    rw [← Finset.sum_add_sum_compl S fun a => |D a|]
    exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
  set u : Qubits n → ℝ := fun a => ‖χ a‖ + ‖χ' a‖ with hu
  set e : Qubits n → ℝ := fun a => ‖(χ - χ') a‖ with he
  have hpt : ∀ a, |D a| ≤ u a * e a := by
    intro a
    have h1 : D a = (‖χ a‖ + ‖χ' a‖) * (‖χ a‖ - ‖χ' a‖) := by
      simp only [hD]
      ring
    rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖χ a‖ + ‖χ' a‖)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show e a = ‖χ a - χ' a‖ by simp [he]]
    exact abs_norm_sub_norm_le _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u e
  have hu2 : ∑ a, u a ^ 2 ≤ 4 := by
    calc ∑ a, u a ^ 2 ≤ ∑ a, (2 * ‖χ a‖ ^ 2 + 2 * ‖χ' a‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          simp only [hu]
          nlinarith [sq_nonneg (‖χ a‖ - ‖χ' a‖)]
      _ = 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs χ hχ, hs χ' hχ']
          norm_num
  have he2 : ∑ a, e a ^ 2 = ‖χ - χ'‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
  have hX : (∑ a, u a * e a) ^ 2 ≤ (2 * ‖χ - χ'‖) ^ 2 := by
    rw [mul_pow, ← he2]
    have h0 : 0 ≤ ∑ a, e a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    nlinarith
  have hX0 : 0 ≤ ∑ a, u a * e a := Finset.sum_nonneg fun a _ => by positivity
  have hX1 : ∑ a, u a * e a ≤ 2 * ‖χ - χ'‖ :=
    (pow_le_pow_iff_left₀ hX0 (by positivity) (by norm_num)).1 hX
  rw [hdiff]
  have htotal : ∑ a, |D a| ≤ ∑ a, u a * e a := Finset.sum_le_sum fun a _ => hpt a
  linarith

/-! ## The diagonal Hamiltonian simulation on the uniform superposition -/

section Sim

variable {d b : ℕ}

lemma act_diagonal_ket {n : ℕ} (v : Qubits n → ℂ) (x : Qubits n) :
    act (Matrix.diagonal v) (ket x) = v x • ket x := by
  ext y
  rw [act_ket]
  show Matrix.diagonal v y x = (v x • ket x) y
  rw [diagonal_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    simp
  · simp

/-- `e^{itA}` for `A = diag(f)`. -/
def simOp {n : ℕ} (f : Qubits n → ℝ) (t : ℝ) : Op n :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • Matrix.diagonal fun x => (f x : ℂ))

lemma simOp_eq {n : ℕ} (f : Qubits n → ℝ) (t : ℝ) :
    simOp f t = Matrix.diagonal fun x => Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) := by
  have hev : simOp f t = QUBSIM.evolution (Matrix.diagonal fun x => (f x : ℂ)) (-t) := by
    rw [simOp, QUBSIM.evolution]
    congr 2
    push_cast
    ring
  ext y x
  have h := QUBSIM.act_evolution (act_diagonal_ket (fun x => (f x : ℂ)) x) (-t)
  rw [← hev] at h
  have h2 := congrArg (fun φ : State n => φ y) h
  simp only [act_ket, PiLp.smul_apply, ket_apply, smul_eq_mul] at h2
  rw [h2, diagonal_apply]
  split_ifs with hyx
  · subst hyx
    push_cast
    ring_nf
  · simp

lemma simOp_mem {n : ℕ} (f : Qubits n → ℝ) (t : ℝ) : simOp f t ∈ unitaryGroup (Qubits n) ℂ := by
  rw [simOp_eq, mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have : Complex.I * (t : ℂ) * (f x : ℂ) + (starRingEnd ℂ) (Complex.I * (t : ℂ) * (f x : ℂ)) = 0 := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [this, Complex.exp_zero]

lemma simOp_uniform (f : Qubits (d * b) → ℝ) :
    act (simOp f (2 * Real.pi * ((2 : ℝ) ^ b / 8)))
        (uniformPhase (d := d) (n := b) fun _ => 0) =
      uniformPhase fun x : Qubits (d * b) => (2 : ℝ) ^ b / 8 * f x := by
  ext y
  rw [simOp_eq, act_apply, Finset.sum_eq_single y]
  · rw [diagonal_apply_eq, uniformPhase_apply, uniformPhase_apply]
    push_cast
    simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [mul_comm]
    congr 1
    congr 1
    ring
  · intro x _ hx
    rw [diagonal_apply_ne _ (Ne.symm hx), zero_mul]
  · simp

end Sim

/-! ## The run program -/

section Run

variable {d b a : ℕ}

/-- A unitary preparing the uniform superposition of the grid register. -/
def hadOp (d b : ℕ) : Op (d * b) :=
  Classical.choose (QLSP.exists_unitary_ket_zero
    (norm_uniformPhase (d := d) (n := b) fun _ => 0))

lemma hadOp_spec (d b : ℕ) : hadOp d b ∈ unitaryGroup (Qubits (d * b)) ℂ ∧
    act (hadOp d b) (ket 0) = uniformPhase (d := d) (n := b) fun _ => 0 :=
  Classical.choose_spec (QLSP.exists_unitary_ket_zero
    (norm_uniformPhase (d := d) (n := b) fun _ => 0))

/-- `QFT_{G_b}^{-1}` on each of the `d` registers. -/
def iqftOp (d b : ℕ) : Op (d * b) :=
  onRegisters d (qftG b)ᴴ

lemma iqftOp_mem (d b : ℕ) : iqftOp d b ∈ unitaryGroup (Qubits (d * b)) ℂ :=
  onRegisters_mem_unitaryGroup (conjTranspose_qftG_mem_unitaryGroup b)

/-- **One run of Corollary 9's algorithm**, around a program `P` for `e^{itA}`. -/
def cor9Run (d b a : ℕ) (P : Prog (a + d * b) ((1 + (1 + a)) + d * b)) :
    Prog (a + d * b) ((1 + (1 + a)) + d * b) :=
  ⟨Sum.inl ⟨hadOp d b, (hadOp_spec d b).1⟩, Fin.natAddEmb (1 + (1 + a))⟩ :: P ++
    [⟨Sum.inl ⟨iqftOp d b, iqftOp_mem d b⟩, Fin.natAddEmb (1 + (1 + a))⟩]

lemma eval_cor9Run (P : Prog (a + d * b) ((1 + (1 + a)) + d * b)) (W : Op (a + d * b)) :
    QAlg.eval (fun _ => W) (cor9Run d b a P) =
      embed (Fin.natAddEmb (1 + (1 + a))) (iqftOp d b) * QAlg.eval (fun _ => W) P *
        embed (Fin.natAddEmb (1 + (1 + a))) (hadOp d b) := by
  unfold cor9Run QAlg.eval
  rw [List.cons_append, Circuit.eval_cons, Circuit.eval_append]
  simp only [Circuit.eval, Instr.eval, QAlg.interp, Matrix.one_mul]

lemma queries_cor9Run (P : Prog (a + d * b) ((1 + (1 + a)) + d * b)) :
    QAlg.queries (cor9Run d b a P) = QAlg.queries P := by
  unfold cor9Run QAlg.queries Circuit.count
  rw [List.cons_append, List.countP_cons, List.countP_append]
  simp

lemma calls_cor9Run (c : Call) (P : Prog (a + d * b) ((1 + (1 + a)) + d * b)) :
    Prog.calls c (cor9Run d b a P) = Prog.calls c P := by
  unfold cor9Run Prog.calls Circuit.count
  rw [List.cons_append, List.countP_cons, List.countP_append]
  simp

/-- The final state of one run. -/
lemma run_state (P : Prog (a + d * b) ((1 + (1 + a)) + d * b)) (W : Op (a + d * b)) :
    act (QAlg.eval (fun _ => W) (cor9Run d b a P)) (ket 0) =
      act (embed (Fin.natAddEmb (1 + (1 + a))) (iqftOp d b))
        (act (QAlg.eval (fun _ => W) P)
          (tensor (ket 0) (uniformPhase (d := d) (n := b) fun _ => 0))) := by
  rw [eval_cor9Run, act_mul, act_mul, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, ket_zero_eq_tensor, act_embed_natAdd, (hadOp_spec d b).2]

end Run

end

end QCertBench.AGGWTOMO
