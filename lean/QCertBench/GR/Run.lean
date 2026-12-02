import QCertBench.GR.Mass
import QCertBench.AE.Program
import QCertBench.QPE.Run
import QCertBench.UNCOMPUTE.Main

/-!
# GR: the run of the program

Proofs of `Run` and `ExactRun`. Level `m` is followed on basis labels of the whole register
(`act_grLevel`): the box writes the angle (Grover–Rudolph (5)), CROT's circuit rotates wire `m`
((6), through CROT's `ControlledRotation`), and the inverse box returns the angle and work registers
to `|0⟩` on each of the two terms, by unitarity (the argument of UNCOMPUTE's `UncomputeControlled`,
here on wires that are not adjacent, since wire `m` lies before the angle register). The levels add
up by induction (`run_grLevels`).
-/

namespace QCertBench.GR

open QCertBench.CIRCUIT QCertBench.FIXEDPOINT QCertBench.Query QCertBench.CROT Matrix

noncomputable section

variable {n d' w m : ℕ}

/-! ## Gates on wires, on basis labels -/

section Embed

variable {k N : ℕ}

lemma act_embed_sum (e : Fin k ↪ Fin N) (M : Op k) (z : Qubits N) :
    act (embed e M) (ket z) = ∑ v : Qubits k, (act M (ket (z ∘ e))) v • ket (fill e v z) := by
  rw [QPE.act_embed_ket]
  simp only [act_ket]

lemma sum_ket_smul (a : Qubits k) (g : Qubits k → State N) : ∑ v, (ket a v) • g v = g a := by
  rw [Finset.sum_eq_single a]
  · rw [ket_apply, ite_eq_left rfl, one_smul]
  · intro v _ hv
    rw [ket_apply, ite_eq_right hv, zero_smul]
  · simp

lemma act_embed_one (e : Fin k ↪ Fin N) {M : Op k} {z : Qubits N} {a : Qubits k}
    (h : act M (ket (z ∘ e)) = ket a) : act (embed e M) (ket z) = ket (fill e a z) := by
  rw [act_embed_sum, h, sum_ket_smul]

lemma act_embed_two (e : Fin k ↪ Fin N) {M : Op k} {z : Qubits N} {a b : Qubits k} {c s : ℂ}
    (h : act M (ket (z ∘ e)) = c • ket a + s • ket b) :
    act (embed e M) (ket z) = c • ket (fill e a z) + s • ket (fill e b z) := by
  rw [act_embed_sum, h, ← sum_ket_smul a fun v => ket (fill e v z),
    ← sum_ket_smul b fun v => ket (fill e v z), Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, mul_smul]

end Embed

/-! ## Labels of the whole register -/

/-- The label of the whole register: target `s`, angle `y`, work `0`. -/
def gLab (n d' w : ℕ) (s : Qubits n) (y : Qubits d') : Qubits (n + (d' + w)) :=
  Fin.append s (Fin.append y (0 : Qubits w))

lemma gLab_left (s : Qubits n) (y : Qubits d') (j : ℕ) (h : j < n) :
    gLab n d' w s y ⟨j, by omega⟩ = s ⟨j, h⟩ :=
  Fin.append_left s _ ⟨j, h⟩

lemma gLab_angle (s : Qubits n) (y : Qubits d') (j : ℕ) (h : j < d') :
    gLab n d' w s y ⟨n + j, by omega⟩ = y ⟨j, h⟩ := by
  have h1 : gLab n d' w s y ⟨n + j, by omega⟩ =
      Fin.append y (0 : Qubits w) ⟨j, by omega⟩ := Fin.append_right s _ ⟨j, by omega⟩
  rw [h1]
  exact Fin.append_left y _ ⟨j, h⟩

lemma gLab_work (s : Qubits n) (y : Qubits d') (j : ℕ) (h : d' ≤ j) (h' : j < d' + w) :
    gLab n d' w s y ⟨n + j, by omega⟩ = 0 := by
  have h1 : gLab n d' w s y ⟨n + j, by omega⟩ =
      Fin.append y (0 : Qubits w) ⟨j, h'⟩ := Fin.append_right s _ ⟨j, h'⟩
  have h2 : (⟨j, h'⟩ : Fin (d' + w)) = Fin.natAdd d' ⟨j - d', by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [h1, h2, Fin.append_right]
  rfl

lemma append_zero_zero {a b : ℕ} : Fin.append (0 : Qubits a) (0 : Qubits b) = 0 := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

lemma gLab_zero (s : Qubits n) : gLab n d' w s 0 = Fin.append s (0 : Qubits (d' + w)) := by
  rw [gLab, append_zero_zero]

/-- The first `m` bits of a target label. -/
def pre (hm : m < n) (s : Qubits n) : Qubits m :=
  fun j => s ⟨j, by omega⟩

lemma boxWires_val (hm : m < n) (j : Fin (m + d' + w)) :
    (boxWires n d' w m hm j : ℕ) = if (j : ℕ) < m then (j : ℕ) else n + ((j : ℕ) - m) := by
  have hj := j.isLt
  show ((if h : (j : ℕ) < m then (⟨j, by omega⟩ : Fin (n + (d' + w)))
    else ⟨n + ((j : ℕ) - m), by omega⟩ : Fin (n + (d' + w))) : ℕ) = _
  split_ifs <;> rfl

lemma rotSignalWires_val (hm : m < n) (j : Fin (d' + 1)) :
    (rotSignalWires n d' w m hm j : ℕ) = if (j : ℕ) < d' then n + (j : ℕ) else m := by
  have hj := j.isLt
  show ((if h : (j : ℕ) < d' then (⟨n + j, by omega⟩ : Fin (n + (d' + w)))
    else ⟨m, by omega⟩ : Fin (n + (d' + w))) : ℕ) = _
  split_ifs <;> rfl

lemma gLab_comp_boxWires (hm : m < n) (s : Qubits n) (y : Qubits d') :
    gLab n d' w s y ∘ boxWires n d' w m hm =
      Fin.append (Fin.append (pre hm s) y) (0 : Qubits w) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have e : boxWires n d' w m hm (Fin.castAdd w (Fin.castAdd d' j)) = ⟨j, by omega⟩ :=
        Fin.ext (by rw [boxWires_val]; simp)
      rw [Function.comp_apply, e, gLab_left s y j (by omega), Fin.append_left, Fin.append_left]
      rfl
    · have e : boxWires n d' w m hm (Fin.castAdd w (Fin.natAdd m j)) = ⟨n + j, by omega⟩ :=
        Fin.ext (by rw [boxWires_val]; simp)
      rw [Function.comp_apply, e, gLab_angle s y j j.isLt, Fin.append_left, Fin.append_right]
  · have e : boxWires n d' w m hm (Fin.natAdd (m + d') j) = ⟨n + (d' + j), by omega⟩ :=
      Fin.ext (by
        rw [boxWires_val]
        show (if m + d' + (j : ℕ) < m then m + d' + (j : ℕ) else n + (m + d' + (j : ℕ) - m)) =
          n + (d' + (j : ℕ))
        split_ifs <;> omega)
    rw [Function.comp_apply, e, gLab_work s y (d' + j) (by omega) (by omega), Fin.append_right]
    rfl

lemma agree_boxWires (hm : m < n) (s : Qubits n) (y y' : Qubits d') :
    Agree (boxWires n d' w m hm) (gLab n d' w s y) (gLab n d' w s y') := by
  intro j hj
  by_cases hjn : (j : ℕ) < n
  · have e : j = ⟨j, by omega⟩ := rfl
    rw [e, gLab_left s y j hjn, gLab_left s y' j hjn]
  · refine (hj ⟨m + ((j : ℕ) - n), ?_⟩ ?_).elim
    · have := j.isLt
      omega
    · apply Fin.ext
      rw [boxWires_val]
      simp
      omega

/-- The box writes or replaces the angle register, and changes nothing else. -/
lemma fill_boxWires (hm : m < n) (s : Qubits n) (y y' : Qubits d') :
    fill (boxWires n d' w m hm) (Fin.append (Fin.append (pre hm s) y') (0 : Qubits w))
        (gLab n d' w s y) = gLab n d' w s y' := by
  rw [← gLab_comp_boxWires hm s y']
  exact fill_of_agree (agree_boxWires hm s y y')

lemma gLab_comp_rotSignalWires (hm : m < n) (s : Qubits n) (y : Qubits d') :
    gLab n d' w s y ∘ rotSignalWires n d' w m hm = Fin.append y ![s ⟨m, hm⟩] := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have e : rotSignalWires n d' w m hm (Fin.castAdd 1 j) = ⟨n + j, by omega⟩ :=
      Fin.ext (by rw [rotSignalWires_val]; simp)
    rw [Function.comp_apply, e, gLab_angle s y j j.isLt, Fin.append_left]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have e : rotSignalWires n d' w m hm (Fin.natAdd d' 0) = ⟨m, by omega⟩ :=
      Fin.ext (by rw [rotSignalWires_val]; simp)
    rw [Function.comp_apply, e, gLab_left s y m hm, Fin.append_right]
    rfl

/-! ## The labels padded with zeros -/

lemma padZero_apply_lt {k : ℕ} (x : Qubits k) (j : Fin n) (h : (j : ℕ) < k) :
    padZero n x j = x ⟨j, h⟩ := by
  simp [padZero, h]

lemma padZero_apply_ge {k : ℕ} (x : Qubits k) (j : Fin n) (h : k ≤ (j : ℕ)) :
    padZero n x j = 0 := by
  simp [padZero, not_lt.2 h]

lemma padZero_self (x : Qubits n) : padZero n x = x := by
  funext j
  rw [padZero_apply_lt x j j.isLt]

lemma pre_padZero (hm : m < n) (i : Qubits m) : pre hm (padZero n i) = i := by
  funext j
  exact padZero_apply_lt i _ j.isLt

lemma pre_padZero_push (hm : m < n) (i : Qubits m) (b : Fin 2) :
    pre hm (padZero n (push i b)) = i := by
  funext j
  show padZero n (push i b) ⟨j, _⟩ = i j
  rw [padZero_apply_lt (n := n) (push i b) ⟨j, by omega⟩ (show (j : ℕ) < m + 1 by omega)]
  exact push_apply_lt i b j j.isLt

lemma padZero_last (hm : m < n) (i : Qubits m) : padZero n i ⟨m, hm⟩ = 0 :=
  padZero_apply_ge i _ le_rfl

lemma padZero_push_last (hm : m < n) (i : Qubits m) (b : Fin 2) :
    padZero n (push i b) ⟨m, hm⟩ = b := by
  rw [padZero_apply_lt (push i b) _ (by simp)]
  exact push_apply_last i b

/-- The rotation sets wire `m` and changes nothing else. -/
lemma fill_rotSignalWires (hm : m < n) (i : Qubits m) (y : Qubits d') (b : Fin 2) :
    fill (rotSignalWires n d' w m hm) (Fin.append y ![b]) (gLab n d' w (padZero n i) y) =
      gLab n d' w (padZero n (push i b)) y := by
  have hc := gLab_comp_rotSignalWires (w := w) hm (padZero n (push i b)) y
  rw [padZero_push_last] at hc
  rw [← hc]
  refine fill_of_agree fun j hj => ?_
  by_cases hjn : (j : ℕ) < n
  · have e : j = ⟨j, by omega⟩ := rfl
    rw [e, gLab_left _ y j hjn, gLab_left _ y j hjn]
    have hne : (j : ℕ) ≠ m := fun h => hj (Fin.natAdd d' 0) (by
      apply Fin.ext
      rw [rotSignalWires_val]
      simp [h])
    by_cases hlt : (j : ℕ) < m
    · rw [padZero_apply_lt i ⟨j, hjn⟩ hlt, padZero_apply_lt (push i b) ⟨j, hjn⟩ (by simp; omega)]
      exact (push_apply_lt i b j hlt).symm
    · rw [padZero_apply_ge i ⟨j, hjn⟩ (by simp; omega),
        padZero_apply_ge (push i b) ⟨j, hjn⟩ (by simp; omega)]
  · by_cases hjd : (j : ℕ) < n + d'
    · refine (hj (Fin.castAdd 1 ⟨(j : ℕ) - n, by omega⟩) ?_).elim
      apply Fin.ext
      rw [rotSignalWires_val]
      show (if (j : ℕ) - n < d' then n + ((j : ℕ) - n) else m) = j
      split_ifs <;> omega
    · have hjv := j.isLt
      have e : j = ⟨n + ((j : ℕ) - n), by omega⟩ := Fin.ext (by simp; omega)
      rw [e, gLab_work _ y _ (by omega) (by omega), gLab_work _ y _ (by omega) (by omega)]

/-! ## One level -/

section Level

variable {U : ∀ m : Fin n, Op ((m : ℕ) + d' + w)}

lemma eval_grLevel (hm : m < n) :
    Program.eval U (grLevel n d' w m hm) =
      embed (boxWires n d' w m hm) (U ⟨m, hm⟩)ᴴ *
        (embed (rotSignalWires n d' w m hm)
          (Circuit.eval (fun _ g => g.mat) (rotCircuit Real.pi d')) *
        embed (boxWires n d' w m hm) (U ⟨m, hm⟩)) := by
  rw [grLevel, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_ofCircuit,
    AE.eval_mapWires]
  show (1 * embed (boxWires n d' w m hm) (U ⟨m, hm⟩)ᴴ) * ((_) * (1 * embed _ _)) = _
  rw [one_mul, one_mul]
  rfl

/-- `(U m)†` undoes `U m` on the label it produced. -/
lemma act_adjoint_of_act {N : ℕ} {M : Op N} (hM : M ∈ unitaryGroup (Qubits N) ℂ) {a b : Qubits N}
    (h : act M (ket a) = ket b) : act Mᴴ (ket b) = ket a := by
  rw [← h, ← KICKBACK.act_mul_apply, ← star_eq_conjTranspose, (mem_unitaryGroup_iff'.1 hM), act_one]
  rfl

/-- **One level on a basis label** (Grover–Rudolph (5), (6) and the uncomputation): the new qubit is
rotated by the register's angle, and angle and work return to `|0⟩` on both terms. -/
lemma act_grLevel {F : ∀ m, Qubits m → Qubits d'} (hU : IsAngleBoxes (w := w) F U) (hm : m < n)
    (i : Qubits m) :
    act (Program.eval U (grLevel n d' w m hm)) (ket (gLab n d' w (padZero n i) 0)) =
      (rotAmp (regAngle F m i) 0 : ℂ) • ket (gLab n d' w (padZero n (push i 0)) 0) +
        (rotAmp (regAngle F m i) 1 : ℂ) • ket (gLab n d' w (padZero n (push i 1)) 0) := by
  obtain ⟨hunit, hact⟩ := hU ⟨m, hm⟩
  have hbox : act (embed (boxWires n d' w m hm) (U ⟨m, hm⟩)) (ket (gLab n d' w (padZero n i) 0)) =
      ket (gLab n d' w (padZero n i) (F m i)) := by
    rw [act_embed_one _ (a := Fin.append (Fin.append (pre hm (padZero n i)) (F m i)) (0 : Qubits w))
      (by rw [gLab_comp_boxWires, pre_padZero]; exact hact i), fill_boxWires]
  have hrot : act (Circuit.eval (fun _ g => g.mat) (rotCircuit Real.pi d'))
      (ket ((gLab n d' w (padZero n i) (F m i)) ∘ rotSignalWires n d' w m hm)) =
      (Real.cos (regAngle F m i) : ℂ) • ket (Fin.append (F m i) ![0]) +
        (Real.sin (regAngle F m i) : ℂ) • ket (Fin.append (F m i) ![1]) := by
    have h4 := (controlled_rotation Real.pi d').2.2.2.2 (F m i)
    rw [tensor_ket] at h4
    rw [gLab_comp_rotSignalWires, padZero_last, h4, rotState_eq]
    rfl
  have hback : ∀ b : Fin 2,
      act (embed (boxWires n d' w m hm) (U ⟨m, hm⟩)ᴴ)
          (ket (gLab n d' w (padZero n (push i b)) (F m i))) =
        ket (gLab n d' w (padZero n (push i b)) 0) := by
    intro b
    rw [act_embed_one _ (a := Fin.append (Fin.append (pre hm (padZero n (push i b))) 0)
      (0 : Qubits w)) (by
        rw [gLab_comp_boxWires, pre_padZero_push]
        exact act_adjoint_of_act hunit (hact i)), fill_boxWires]
  rw [eval_grLevel, KICKBACK.act_mul_apply, KICKBACK.act_mul_apply, hbox,
    act_embed_two _ hrot, fill_rotSignalWires, fill_rotSignalWires, map_add, map_smul, map_smul,
    hback, hback]
  rfl

end Level

/-! ## The run -/

section Runs

variable {U : ∀ m : Fin n, Op ((m : ℕ) + d' + w)} {F : ∀ m, Qubits m → Qubits d'}

lemma padZero_empty (x : Qubits 0) : padZero n x = 0 := by
  funext j
  exact padZero_apply_ge x j (Nat.zero_le _)

/-- The state after `k` levels, for any boxes computing `F`. -/
lemma run_grLevels (hU : IsAngleBoxes (w := w) F U) :
    ∀ (k : ℕ) (hk : k ≤ n), Program.run U (grLevels n d' w k hk) (ket 0) =
      ∑ x : Qubits k, (treeAmp (regAngle F) k x : ℂ) •
        ket (Fin.append (padZero n x) (0 : Qubits (d' + w)))
  | 0, hk => by
    rw [Fintype.sum_unique, treeAmp, padZero_empty, append_zero_zero]
    simp only [Complex.ofReal_one, one_smul]
    show act (1 : Op _) _ = _
    rw [act_one]
    rfl
  | k + 1, hk => by
    have hlt : k < n := Nat.lt_of_succ_le hk
    have hstep : Program.run U (grLevels n d' w (k + 1) hk) (ket 0) =
        act (Program.eval U (grLevel n d' w k hlt))
          (Program.run U (grLevels n d' w k (Nat.le_of_succ_le hk)) (ket 0)) := by
      show act (Program.eval U (grLevels n d' w k _ ++ grLevel n d' w k hlt)) _ = _
      rw [AA.Program.eval_append, KICKBACK.act_mul_apply]
      rfl
    rw [hstep, run_grLevels hU k (Nat.le_of_succ_le hk), map_sum, sum_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    simp only [← gLab_zero]
    rw [act_grLevel hU hlt, smul_add, smul_smul, smul_smul]
    simp only [treeAmp, addr_push, target_push, Complex.ofReal_mul]

lemma eval_mem_unitary (hU : ∀ m : Fin n, U m ∈ unitaryGroup (Qubits ((m : ℕ) + d' + w)) ℂ)
    (P : GRProgram n d' w) : Program.eval U P ∈ unitaryGroup (Qubits (n + (d' + w))) ℂ := by
  refine Circuit.eval_mem_unitaryGroup _ (fun k s => ?_) P
  rcases s with g | ⟨m, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · cases b with
    | fwd => exact hU m
    | inv _ =>
      show (U m)ᴴ ∈ _
      rw [← star_eq_conjTranspose]
      exact Unitary.star_mem (hU m)
    | ctrl h => exact absurd h (by simp [UNCOMPUTE.invAccess])
    | ctrlInv _ h => exact absurd h (by simp [UNCOMPUTE.invAccess])

/-- `∑_x a_x |x⟩ ⊗ |0⟩`, label by label. -/
lemma tensor_sum_ket (a : Qubits n → ℝ) :
    tensor (∑ x, (a x : ℂ) • ket x) (ket (0 : Qubits (d' + w))) =
      ∑ x, (a x : ℂ) • ket (Fin.append x (0 : Qubits (d' + w))) := by
  simp only [UNCOMPUTE.tensor_sum_left, tensor_smul_left, tensor_ket]

lemma run_grProgram (hU : IsAngleBoxes (w := w) F U) :
    Program.run U (grProgram n d' w) (ket 0) =
      tensor (treeState (regAngle F) n) (ket (0 : Qubits (d' + w))) := by
  rw [treeState, tensor_sum_ket, grProgram, run_grLevels hU n le_rfl]
  simp only [padZero_self]

/-- **Claim `Run`**. -/
theorem run_claim : Run := fun _ _ _ _ _ hU =>
  ⟨eval_mem_unitary (fun m => (hU m).1) _, run_grLevels hU, run_grProgram hU⟩

/-- **Claim `ExactRun`**. -/
theorem exact_run : ExactRun := by
  intro n d' w p F U hp hU hθ
  have hk : ∀ (k : ℕ) (hk : k ≤ n), Program.run U (grLevels n d' w k hk) (ket 0) =
      ∑ x : Qubits k, (Real.sqrt (mass p x) : ℂ) •
        ket (Fin.append (padZero n x) (0 : Qubits (d' + w))) := by
    intro k hk
    rw [run_grLevels hU]
    simp only [treeAmp_eq hp hθ k hk]
  have hrun : Program.run U (grProgram n d' w) (ket 0) =
      tensor (grState p) (ket (0 : Qubits (d' + w))) := by
    rw [run_grProgram hU, treeState_eq hp hθ le_rfl, psi_top]
  exact ⟨hk, hrun, eval_mem_unitary (fun m => (hU m).1) _, ket 0, hrun⟩

end Runs

end

end QCertBench.GR
