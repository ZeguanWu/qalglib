import QCertBench.BBSTATEPREP.Wires
import QCertBench.AE.Program

/-!
# BBSTATEPREP: the pieces of a round

* The oracle (claim `Oracle`): an operator with the action of Eq. (1) permutes the basis by an
  involution, so it is unitary, self-adjoint and its own inverse. On `out ⊗ data` it adds the value
  to `data` and leaves the other registers alone.
* The Hadamard layers on `out` and on `ref` are involutions.
* AMPTRANS's measured `run` is `branchScale n` times its unitary form `runU` on every state with
  `anc` in `|0⟩`; `runU` keeps `anc` in `|0⟩`, is an involution there, and equals its adjoint there.
* `reflGood` is the phase oracle of the good labels, and `reflZero` is `−S₀`.
-/

namespace QCertBench.BBSTATEPREP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AMPTRANS Matrix

noncomputable section

variable {k n : ℕ}

/-! ## The oracle -/

/-- The permutation of the basis by `amp`: `|e, z⟩ ↦ |e, z + val e⟩`. -/
def ampPerm (val : Qubits k → Qubits n) (y : Qubits (k + n)) : Qubits (k + n) :=
  Fin.append (fun i => y (Fin.castAdd n i))
    ((fun j => y (Fin.natAdd k j)) + val fun i => y (Fin.castAdd n i))

lemma ampPerm_append (val : Qubits k → Qubits n) (e : Qubits k) (z : Qubits n) :
    ampPerm val (Fin.append e z) = Fin.append e (z + val e) := by
  simp only [ampPerm, Fin.append_left, Fin.append_right]

lemma ampPerm_ampPerm (val : Qubits k → Qubits n) (y : Qubits (k + n)) :
    ampPerm val (ampPerm val y) = y := by
  have h1 : ampPerm val y = Fin.append (fun i => y (Fin.castAdd n i))
      ((fun j => y (Fin.natAdd k j)) + val fun i => y (Fin.castAdd n i)) := rfl
  rw [h1, ampPerm_append]
  conv_rhs => rw [← Fin.append_castAdd_natAdd (f := y)]
  congr 1
  funext j
  simp only [Pi.add_apply]
  exact bit_restore_b _ _

lemma act_amp_ket {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U)
    (y : Qubits (k + n)) : act U (ket y) = ket (ampPerm val y) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := y)]
  rw [h]
  rfl

lemma amp_entry {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U)
    (a b : Qubits (k + n)) : U a b = if a = ampPerm val b then 1 else 0 := by
  have := congrArg (fun φ : State (k + n) => φ a) (act_amp_ket h b)
  simpa only [act_ket, ket_apply] using this

lemma amp_mul_self {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U) :
    U * U = 1 := by
  refine AA.op_ext fun y => ?_
  rw [QFT.act_mul_apply, act_amp_ket h, act_amp_ket h, ampPerm_ampPerm, act_one]
  rfl

lemma amp_conjTranspose {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U) :
    Uᴴ = U := by
  ext a b
  rw [conjTranspose_apply, amp_entry h, amp_entry h]
  have hiff : b = ampPerm val a ↔ a = ampPerm val b := by
    constructor
    · rintro rfl
      rw [ampPerm_ampPerm]
    · rintro rfl
      rw [ampPerm_ampPerm]
  by_cases hab : a = ampPerm val b
  · rw [if_pos (hiff.2 hab), if_pos hab, star_one]
  · rw [if_neg (fun h' => hab (hiff.1 h')), if_neg hab, star_zero]

lemma amp_unitary {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U) :
    U ∈ unitaryGroup (Qubits (k + n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, amp_conjTranspose h, amp_mul_self h]

/-- **Claim `Oracle`.** -/
theorem oracle : Oracle := fun _ _ _ _ h => ⟨amp_unitary h, amp_mul_self h⟩

lemma agree_edW (e : Qubits k) (b b' x : Qubits n) (f : Fin 2) (c : Qubits n) :
    Agree (edW k n) (label e b x f c) (label e b' x f c) := by
  intro j hj
  induction j using Fin.addCases with
  | right j2 => simp only [label, Fin.append_right]
  | left j1 =>
    induction j1 using Fin.addCases with
    | right j12 => simp only [label, Fin.append_left, Fin.append_right]
    | left j11 =>
      induction j11 using Fin.addCases with
      | left j111 => exact (hj j111 rfl).elim
      | right j112 => simp only [label, Fin.append_left, Fin.append_right]

/-- `amp` on `out ⊗ data` adds the value to `data`. -/
lemma act_embed_amp_label {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U)
    (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    act (embed (edW k n) U) (ket (label e b x f c)) = ket (label e (b + val e) x f c) := by
  rw [AA.act_embed_ket_of_perm (edW k n) (ampPerm val) (act_amp_ket h), label_comp_edW,
    ampPerm_append, ← label_comp_edW e (b + val e) x f c,
    fill_of_agree (agree_edW e b (b + val e) x f c)]

lemma ancZero_amp {U : Op (k + n)} {ψ : State (Size k n)}
    (hψ : AncZero ψ) : AncZero (act (embed (edW k n) U) ψ) :=
  ancZero_embed (edW k n) edW_ne_ancW U hψ

lemma embed_amp_conjTranspose {val : Qubits k → Qubits n} {U : Op (k + n)} (h : IsAmp val U) :
    (embed (edW k n) U)ᴴ = embed (edW k n) U := by
  rw [← embed_conjTranspose, amp_conjTranspose h]

/-! ## Unitary circuits that are involutions -/

lemma evalG_unitary {M : ℕ} (C : Circuit Gate M) : evalG C ∈ unitaryGroup (Qubits M) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) C

/-- A unitary involution is self-adjoint. -/
lemma conjTranspose_of_sq {M : ℕ} {A : Op M} (hA : A ∈ unitaryGroup (Qubits M) ℂ)
    (h2 : A * A = 1) : Aᴴ = A := by
  have h1 : Aᴴ * A = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hA
  calc Aᴴ = Aᴴ * (A * A) := by rw [h2, mul_one]
    _ = (Aᴴ * A) * A := by rw [mul_assoc]
    _ = A := by rw [h1, one_mul]

/-- Hadamards on distinct wires, twice, give the identity. -/
lemma hadamards_sq {M : ℕ} (l : List (Fin M)) (hl : l.Nodup) :
    evalG (l.map QFT.hInstr) * evalG (l.map QFT.hInstr) = 1 := by
  refine AA.op_ext fun y => ?_
  rw [QFT.act_mul_apply, act_one, ContinuousLinearMap.one_apply, QFT.ket_eq_prodState]
  unfold evalG
  rw [QPE.act_hadamards_list l hl, QPE.act_hadamards_list l hl]
  congr 1
  funext t
  by_cases ht : t ∈ l
  · simp only [if_pos ht, Matrix.mulVec_mulVec, hadamardMat_mul_self, Matrix.one_mulVec]
  · simp only [if_neg ht]

lemma outH_eq : outH k n = ((List.finRange k).map (outW k n)).map QFT.hInstr := by
  rw [outH, List.map_map]
  rfl

lemma outH_sq : evalG (outH k n) * evalG (outH k n) = 1 := by
  rw [outH_eq]
  exact hadamards_sq _ ((List.nodup_finRange k).map (outW k n).injective)

lemma outH_conjTranspose : (evalG (outH k n))ᴴ = evalG (outH k n) :=
  conjTranspose_of_sq (evalG_unitary _) outH_sq

lemma refH_sq : evalG (refH k n) * evalG (refH k n) = 1 := by
  rw [refH_eq]
  exact hadamards_sq _ refH_nodup

lemma ancZero_outH {ψ : State (Size k n)} (hψ : AncZero ψ) : AncZero (act (evalG (outH k n)) ψ) := by
  refine ancZero_evalG _ (fun ins hins i i' => ?_) hψ
  rw [outH, List.mem_map] at hins
  obtain ⟨t, -, rfl⟩ := hins
  exact outW_ne_ancW t i'

lemma ancZero_refH {ψ : State (Size k n)} (hψ : AncZero ψ) : AncZero (act (evalG (refH k n)) ψ) := by
  refine ancZero_evalG _ (fun ins hins i i' => ?_) hψ
  rw [refH, List.mem_map] at hins
  obtain ⟨t, -, rfl⟩ := hins
  exact refW_ne_ancW t i'

/-! ## The comparator and the transduction on states with `anc` in `|0⟩` -/

lemma act_compU_label (e : Qubits k) (b x : Qubits n) (f : Fin 2) :
    act (evalG (comparatorU k n)) (ket (label e b x f 0)) =
      ket (label e b x (f + flagBit x b) 0) :=
  (comparison k n e b x f).2

lemma ancZero_compU {ψ : State (Size k n)} (hψ : AncZero ψ) :
    AncZero (act (evalG (comparatorU k n)) ψ) :=
  ancZero_act_of_basis (fun e b x f => by
    rw [act_compU_label]
    exact ancZero_ket_label _ _ _ _) hψ

lemma act_comp_eq {m : Fin n → Fin 2} {ψ : State (Size k n)} (hψ : AncZero ψ) :
    act (evalM (comparator k n m)) ψ = branchScale n • act (evalG (comparatorU k n)) ψ := by
  have h := act_eq_of_ancZero (A := evalM (comparator k n m))
    (B := branchScale n • evalG (comparatorU k n)) (fun e b x f => by
      rw [act_smul, ContinuousLinearMap.smul_apply, (comparison k n e b x f).1 m,
        act_compU_label]) hψ
  rw [h, act_smul, ContinuousLinearMap.smul_apply]

lemma compU_compU {ψ : State (Size k n)} (hψ : AncZero ψ) :
    act (evalG (comparatorU k n)) (act (evalG (comparatorU k n)) ψ) = ψ := by
  rw [← QFT.act_mul_apply]
  have h := act_eq_of_ancZero (A := evalG (comparatorU k n) * evalG (comparatorU k n)) (B := 1)
    (fun e b x f => by
      rw [QFT.act_mul_apply, act_compU_label, act_compU_label, bit_restore_b, act_one]
      rfl) hψ
  rw [h, act_one]
  rfl

lemma evalG_runU : evalG (runU k n) = evalG (refH k n) * evalG (comparatorU k n) * evalG (refH k n) := by
  rw [runU, evalG_append, evalG_append, mul_assoc]

lemma evalM_run (m : Fin n → Fin 2) :
    evalM (run k n m) = evalG (refH k n) * evalM (comparator k n m) * evalG (refH k n) := by
  rw [run, evalM_append, evalM_append]
  simp only [evalM_lift, mul_assoc]

/-- The measured transduction is `2^{−n/2}` times the unitary one, with `anc` in `|0⟩`. -/
lemma act_run_eq (m : Fin n → Fin 2) {ψ : State (Size k n)} (hψ : AncZero ψ) :
    act (evalM (run k n m)) ψ = branchScale n • act (evalG (runU k n)) ψ := by
  rw [evalM_run, evalG_runU, QFT.act_mul_apply, QFT.act_mul_apply, QFT.act_mul_apply,
    QFT.act_mul_apply, act_comp_eq (ancZero_refH hψ), map_smul]

lemma ancZero_runU {ψ : State (Size k n)} (hψ : AncZero ψ) : AncZero (act (evalG (runU k n)) ψ) := by
  rw [evalG_runU, QFT.act_mul_apply, QFT.act_mul_apply]
  exact ancZero_refH (ancZero_compU (ancZero_refH hψ))

lemma runU_runU {ψ : State (Size k n)} (hψ : AncZero ψ) :
    act (evalG (runU k n)) (act (evalG (runU k n)) ψ) = ψ := by
  rw [evalG_runU, QFT.act_mul_apply, QFT.act_mul_apply, QFT.act_mul_apply, QFT.act_mul_apply,
    ← QFT.act_mul_apply (evalG (refH k n)) (evalG (refH k n)), refH_sq, act_one,
    ContinuousLinearMap.one_apply, compU_compU (ancZero_refH hψ), ← QFT.act_mul_apply, refH_sq,
    act_one]
  rfl

/-- `runU` equals its adjoint on states with `anc` in `|0⟩`. -/
lemma runU_conjTranspose {ψ : State (Size k n)} (hψ : AncZero ψ) :
    act (evalG (runU k n))ᴴ ψ = act (evalG (runU k n)) ψ := by
  have h1 : (evalG (runU k n))ᴴ * evalG (runU k n) = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 (evalG_unitary _)
  conv_lhs => rw [← runU_runU hψ]
  rw [← QFT.act_mul_apply, h1, act_one]
  rfl

/-! ## The reflections -/

lemma eval_reflGood : evalG (reflGood k n) = phaseOracle (goodχ k n) := by
  have hC : evalG (AA.zeroRefl (n + 1) ++ AA.negOne n) = 1 - (2 : ℂ) • proj 0 := by
    unfold evalG
    rw [Circuit.eval_append, AA.eval_negOne, AA.eval_zeroRefl, neg_one_mul, neg_sub]
  have hD : ∀ z : Qubits (n + 1), act (1 - (2 : ℂ) • proj 0) (ket z) =
      (if z = 0 then (-1 : ℂ) else 1) • ket z := by
    intro z
    rw [AA.act_sub, act_one, act_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, act_proj_ket]
    split_ifs <;> module
  refine AA.op_ext fun y => ?_
  rw [reflGood]
  unfold evalG
  rw [AE.eval_mapWires]
  have := hC
  unfold evalG at this
  rw [this, AA.act_embed_ket_of_diag (rfW k n) _ hD, AA.act_phaseOracle_ket]
  congr 1
  by_cases hy : y ∘ rfW k n = 0
  · rw [if_pos hy, (goodχ_eq_one_iff y).2 hy]
    norm_num
  · rw [if_neg hy]
    have : goodχ k n y = 0 := by
      have h' := (goodχ_eq_one_iff y).not.2 hy
      unfold goodχ at h' ⊢
      split_ifs at h' ⊢ <;> simp_all
    rw [this]
    norm_num

lemma ancZero_reflGood {ψ : State (Size k n)} (hψ : AncZero ψ) :
    AncZero (act (evalG (reflGood k n)) ψ) := by
  rw [eval_reflGood]
  exact ancZero_act_of_diag _ (AA.act_phaseOracle_ket _) hψ

lemma eval_reflZero : evalG (reflZero k n) = -AA.refl0 (Size k n) := by
  unfold evalG
  rw [reflZero, AA.eval_zeroRefl, AA.refl0]
  noncomm_ring

lemma ancZero_reflZero {ψ : State (Size k n)} (hψ : AncZero ψ) :
    AncZero (act (evalG (reflZero k n)) ψ) :=
  ancZero_act_of_diag _ (AA.act_zeroRefl_ket (Size k n)) hψ

end

end QCertBench.BBSTATEPREP
