import QCertBench.CROT.Statement
import QCertBench.QFT.Main
import QCertBench.KICKBACK.Main
import QCertBench.FIXEDPOINT.Main

/-!
# CROT: the controlled rotation

Proofs of `RyConvention`, `MultiplexedRotation` and `ControlledRotation`. The circuit is tracked
on product states (QFT's `prodState`): a controlled `R_y(φ)` whose control factor is the basis
vector `|c⟩` replaces the signal factor `u` by `R_y(cφ) u` (`act_ctrlRy_prodState`), rotations
about one axis add (`ryMat_mul`, the angle-addition formulas behind Lin Lin (4.47)), and the
angles `κ/2^i` of the bits `x_i` add up to `2κ · fracVal x` (`sum_bits_mul`, Lin Lin (4.48)).
-/

namespace QCertBench.CROT

open QCertBench.CIRCUIT QCertBench.FIXEDPOINT QCertBench.QFT Matrix

noncomputable section

variable {n : ℕ}

/-! ## `R_y` -/

lemma ryMat_mul (a b : ℝ) : ryMat a * ryMat b = ryMat (a + b) := by
  have h : (a + b) / 2 = a / 2 + b / 2 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryMat, Matrix.mul_apply, Fin.sum_univ_two, h, Real.cos_add, Real.sin_add] <;> ring

lemma ryMat_zero : ryMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ryMat]

lemma ryMat_two_mul (τ : ℝ) : ryMat (2 * τ) =
    !![(Real.cos τ : ℂ), -(Real.sin τ : ℂ); (Real.sin τ : ℂ), (Real.cos τ : ℂ)] := by
  rw [ryMat, show 2 * τ / 2 = τ by ring]

lemma act_ryMat_ket_zero (τ : ℝ) : act (op1 (ryMat (2 * τ))) (ket ![0]) = rotState τ := by
  rw [act_op1_ket, ryMat_two_mul]
  simp [rotState]

lemma op1_ryMat_mem_unitaryGroup (φ : ℝ) : op1 (ryMat φ) ∈ unitaryGroup (Qubits 1) ℂ :=
  op1_mem_unitaryGroup (by rw [ryMat_conjTranspose, ryMat_mul_neg])

/-- **Claim `RyConvention`**. -/
theorem ry_convention : RyConvention :=
  ⟨ryMat_two_mul, act_ryMat_ket_zero⟩

/-- **Claim `MultiplexedRotation`** (Dervovic Lemma 4), with KICKBACK's conditional operator. -/
theorem multiplexed_rotation : MultiplexedRotation := fun _ e =>
  ⟨KICKBACK.condOp_mem_unitaryGroup fun x => op1_ryMat_mem_unitaryGroup (2 * e x), fun x => by
    rw [KICKBACK.act_condOp_tensor, act_ryMat_ket_zero]⟩

/-! ## Product states -/

/-- A one-qubit state is the product state of its own vector. -/
lemma prodState_state1 (v : State 1) : prodState ![fun b => v ![b]] = v := by
  ext x
  rw [prodState_apply, Fin.prod_univ_one]
  conv_rhs => rw [qubits1_eq x]
  rfl

lemma act_op1_state1 (A : Matrix (Fin 2) (Fin 2) ℂ) (v : State 1) :
    act (op1 A) v = prodState ![A *ᵥ fun b => v ![b]] := by
  conv_lhs => rw [← prodState_state1 v]
  rw [act_op1_prodState]
  congr 1
  funext j
  fin_cases j
  rfl

lemma update_append_natAdd {α : Type*} {m k : ℕ} (u : Fin m → α) (v : Fin k → α) (j : Fin k)
    (a : α) :
    Function.update (Fin.append u v) (Fin.natAdd m j) a = Fin.append u (Function.update v j a) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Function.update_of_ne (castAdd_ne_natAdd i j), Fin.append_left]
  · rw [Fin.append_right]
    by_cases h : i = j
    · subst h
      rw [Function.update_self, Function.update_self]
    · have h' : Fin.natAdd m i ≠ Fin.natAdd m j := fun h' =>
        h (Fin.ext (by simpa using congrArg Fin.val h'))
      rw [Function.update_of_ne h', Fin.append_right, Function.update_of_ne h]

lemma update_vec1 {α : Type*} (p q : α) : Function.update ![p] 0 q = ![q] := by
  funext j
  fin_cases j
  rfl

/-- Two wires as QFT's `wire2`. -/
lemma eq_wire2 (e : Fin 2 ↪ Fin n) : e = wire2 (e 0) (e 1) (e.injective.ne (by decide)) :=
  Function.Embedding.ext fun j => by fin_cases j <;> rfl

lemma extend_emb2 (e : Fin 2 ↪ Fin n) (p q : Fin 2 → ℂ) (w : Fin n → Fin 2 → ℂ) :
    Function.extend e ![p, q] w = Function.update (Function.update w (e 0) p) (e 1) q := by
  have h := extend_wire2 (e 0) (e 1) (e.injective.ne (by decide)) p q w
  rwa [← eq_wire2 e] at h

/-! ## Controlled rotations on product states -/

/-- A controlled `R_y(φ)` on the wires `e` (control `e 0`, target `e 1`) of a product state whose
control factor is the basis vector `|c⟩`: the target factor `u` becomes `R_y(cφ) u`. -/
lemma act_ctrlRy_prodState (e : Fin 2 ↪ Fin n) (φ : ℝ) (w : Fin n → Fin 2 → ℂ) (c : Fin 2)
    (hc : w (e 0) = basisVec c) :
    act (embed e (controlled (op1 (ryMat φ)))) (prodState w) =
      prodState (Function.update w (e 1) (ryMat ((c : ℕ) * φ) *ᵥ w (e 1))) := by
  have hwe : w ∘ e = ![basisVec c, w (e 1)] := by
    funext j
    fin_cases j
    · exact hc
    · rfl
  rw [act_embed_prodState e _ w ![basisVec c, if c = 1 then ryMat φ *ᵥ w (e 1) else w (e 1)]
    (by rw [hwe]; exact act_controlled_op1_prodState (ryMat φ) c (w (e 1))), extend_emb2, ← hc,
    Function.update_eq_self]
  fin_cases c <;> simp [ryMat_zero]

/-- The circuit of controlled rotations `R_y(φ)` on the wires `e` (control `e 0`, target `e 1`),
one for each pair `(e, φ)` of the list, in its order. -/
def ctrlRyList (L : List ((Fin 2 ↪ Fin n) × ℝ)) : Circuit Gate n :=
  L.map fun p => ⟨Gate.ctrl (Gate.Ry p.2), p.1⟩

/-- Controlled rotations with a common target `s`, on a product state whose control factors are
basis vectors `|b_ℓ⟩`: the target factor `u` becomes `R_y(∑ b_{control} φ) u`. -/
lemma act_ctrlRyList (s : Fin n) (b : Fin n → Fin 2) :
    ∀ (L : List ((Fin 2 ↪ Fin n) × ℝ)) (w : Fin n → Fin 2 → ℂ),
      (∀ p ∈ L, p.1 1 = s) → (∀ p ∈ L, w (p.1 0) = basisVec (b (p.1 0))) →
      act (Circuit.eval (fun _ g => g.mat) (ctrlRyList L)) (prodState w) =
        prodState (Function.update w s
          (ryMat (L.map fun p => ((b (p.1 0) : ℕ) : ℝ) * p.2).sum *ᵥ w s))
  | [], w, _, _ => by
    show act 1 (prodState w) = _
    rw [act_one, List.map_nil, List.sum_nil, ryMat_zero, one_mulVec, Function.update_eq_self]
    rfl
  | p :: L, w, hs, hc => by
    have hp1 : p.1 1 = s := hs p List.mem_cons_self
    have hne : ∀ q : (Fin 2 ↪ Fin n) × ℝ, q.1 1 = s → q.1 0 ≠ s := fun q hq h =>
      absurd (q.1.injective (h.trans hq.symm)) (by decide)
    show act (Circuit.eval (fun _ g => g.mat) (ctrlRyList L) *
        embed p.1 (controlled (op1 (ryMat p.2)))) (prodState w) = _
    rw [KICKBACK.act_mul_apply, act_ctrlRy_prodState p.1 p.2 w _ (hc p List.mem_cons_self), hp1,
      act_ctrlRyList s b L _ (fun q hq => hs q (List.mem_cons_of_mem _ hq)) (fun q hq => by
        rw [Function.update_of_ne (hne q (hs q (List.mem_cons_of_mem _ hq)))]
        exact hc q (List.mem_cons_of_mem _ hq)),
      Function.update_idem, Function.update_self, mulVec_mulVec, ryMat_mul, List.map_cons,
      List.sum_cons, add_comm]

/-! ## Lin Lin's circuit -/

lemma rotCircuit_eq (κ : ℝ) (d : ℕ) :
    rotCircuit κ d = ctrlRyList ((List.finRange d).map fun i => (rotWires d i, κ / 2 ^ (i : ℕ))) := by
  rw [rotCircuit, ctrlRyList, List.map_map]
  rfl

lemma rotWires_zero (d : ℕ) (i : Fin d) : rotWires d i 0 = Fin.castAdd 1 i :=
  rfl

lemma rotWires_one (d : ℕ) (i : Fin d) : rotWires d i 1 = Fin.natAdd d 0 :=
  rfl

/-- Lin Lin (4.48): the angles `κ/2^i` of the bits `x_i` add up to `2κ · fracVal x`. -/
lemma sum_bits_mul (κ : ℝ) (x : Qubits n) :
    ∑ i : Fin n, ((x i : ℕ) : ℝ) * (κ / 2 ^ (i : ℕ)) = 2 * κ * fracVal x := by
  rw [fracVal_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  field_simp

/-- The angle sum of the controlled rotations `R_y(κ/2^i)` controlled by the wires `f i`, for the
bits `b`. -/
lemma sum_rot_angles {m : ℕ} (κ : ℝ) (d : ℕ) (f : Fin d → Fin 2 ↪ Fin m) (b : Fin m → Fin 2)
    (x : Qubits d) (hb : ∀ i, b (f i 0) = x i) :
    (((List.finRange d).map fun i => (f i, κ / 2 ^ (i : ℕ))).map
      fun p => ((b (p.1 0) : ℕ) : ℝ) * p.2).sum = 2 * κ * fracVal x := by
  rw [List.map_map, ← sum_bits_mul, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, hb]

/-- **Lin Lin (4.49), Dervovic (63)**: the circuit maps `|x⟩ ⊗ v` to `|x⟩ ⊗ R_y(2κ fracVal x) v`. -/
lemma act_rotCircuit (κ : ℝ) (d : ℕ) (x : Qubits d) (v : State 1) :
    act (Circuit.eval (fun _ g => g.mat) (rotCircuit κ d)) (tensor (ket x) v) =
      tensor (ket x) (act (op1 (ryMat (2 * κ * fracVal x))) v) := by
  have hW : tensor (ket x) v =
      prodState (Fin.append (fun i => basisVec (x i)) ![fun b => v ![b]]) := by
    rw [prodState_append, ← ket_eq_prodState, prodState_state1]
  rw [hW, rotCircuit_eq, act_ctrlRyList (Fin.natAdd d 0) (Fin.append x ![0]) _ _
      (fun p hp => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
        rfl)
      (fun p hp => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
        show Fin.append _ _ (Fin.castAdd 1 i) = basisVec (Fin.append x ![0] (Fin.castAdd 1 i))
        rw [Fin.append_left, Fin.append_left]),
    sum_rot_angles κ d (rotWires d) _ x (fun i => Fin.append_left _ _ _), update_append_natAdd,
    Fin.append_right, update_vec1, prodState_append, ← ket_eq_prodState, act_op1_state1]
  rfl

/-- **Claim `ControlledRotation`**. -/
theorem controlled_rotation : ControlledRotation := by
  intro κ d
  have hop : Circuit.eval (fun _ g => g.mat) (rotCircuit κ d) =
      KICKBACK.condOp (fun x => op1 (ryMat (2 * κ * fracVal x))) := by
    ext z y
    have h := congrArg (fun φ : State (d + 1) => φ z)
      (show act (Circuit.eval (fun _ g => g.mat) (rotCircuit κ d)) (ket y) =
          act (KICKBACK.condOp (fun x => op1 (ryMat (2 * κ * fracVal x)))) (ket y) by
        rw [← Fin.append_castAdd_natAdd (f := y), ← tensor_ket, act_rotCircuit,
          KICKBACK.act_condOp_tensor])
    simpa [act_ket] using h
  refine ⟨?_, fun i hi => ?_, hop, ?_, fun x => ?_⟩
  · simp [Circuit.size, rotCircuit]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi
    exact ⟨_, j, rfl⟩
  · exact Circuit.eval_mem_unitaryGroup _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) _
  · rw [act_rotCircuit, show 2 * κ * fracVal x = 2 * (κ * fracVal x) by ring, act_ryMat_ket_zero]

end

end QCertBench.CROT
