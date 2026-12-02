import QCertBench.MEANBOUNDED.Basic
import QCertBench.AA.Main

/-!
# MEANBOUNDED: the multiplexed rotation of `W`

* `mc_act`: `R_y(θ)` with `k` controls rotates its last qubit exactly when every control is `1`.
* `act_mc_wires`: the same on the wires `0, …, b` of `selRy`.
* `act_flips`, `act_selRy`: `selRy θ y` rotates the last qubit exactly when the value bits are `y`.
* `act_muxRy`: `muxRy f` rotates the last qubit by `R_y(wAngle (f v))` when the value bits are `v`.
* `act_rot_lab`: the same inside `𝒜′`'s registers.
* `ry_wAngle`: `R_y(2 arcsin √φ)|0⟩ = √(1 − φ)|0⟩ + √φ|1⟩` for `0 ≤ φ ≤ 1`.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix

noncomputable section

/-! ## `R_y` with `k` controls -/

/-- The rotated (last) qubit of `mcRy θ k`. -/
def tgt (θ : ℝ) : (k : ℕ) → Fin (mcRy θ k).1
  | 0 => (0 : Fin 1)
  | k + 1 => Fin.natAdd 1 (tgt θ k)

lemma tgt_val (θ : ℝ) : ∀ k : ℕ, (tgt θ k : ℕ) = k
  | 0 => rfl
  | k + 1 => by
    show ((Fin.natAdd 1 (tgt θ k) : Fin (1 + (mcRy θ k).1)) : ℕ) = k + 1
    rw [Fin.val_natAdd, tgt_val θ k, Nat.add_comm]

lemma update_append_right {m n : ℕ} (c : Qubits m) (t : Qubits n) (j : Fin n) (r : Fin 2) :
    Function.update (Fin.append c t) (Fin.natAdd m j) r = Fin.append c (Function.update t j r) := by
  funext x
  induction x using Fin.addCases with
  | left i =>
    rw [Function.update_of_ne (fun h => by
      have := congrArg Fin.val h
      simp at this
      omega), Fin.append_left, Fin.append_left]
  | right i =>
    rw [Fin.append_right]
    by_cases h : i = j
    · subst h
      simp
    · rw [Function.update_of_ne (fun h' => h ((Fin.natAdd_inj _).1 h')), Function.update_of_ne h,
        Fin.append_right]

lemma act_op1_ket' (A : Matrix (Fin 2) (Fin 2) ℂ) (z : Qubits 1) :
    act (op1 A) (ket z) = A 0 (z 0) • ket ![0] + A 1 (z 0) • ket ![1] := by
  rw [qubits1_eq z, act_op1_ket]
  rfl

/-- **`R_y(θ)` with `k` controls** on a basis state: it rotates the last qubit when every other
qubit is `1`, and fixes the state otherwise. -/
theorem mc_act (θ : ℝ) : ∀ (k : ℕ) (z : Qubits (mcRy θ k).1),
    act (mcRy θ k).2.mat (ket z) =
      if (∀ i, i ≠ tgt θ k → z i = 1) then
        ∑ r : Fin 2, ryMat θ r (z (tgt θ k)) • ket (Function.update z (tgt θ k) r)
      else ket z
  | 0, z => by
    have hz : ∀ r : Fin 2, (Function.update z (tgt θ 0) r : Qubits (mcRy θ 0).1) =
        (![r] : Qubits (mcRy θ 0).1) := fun r => by
      funext i
      fin_cases i
      exact Function.update_self _ _ _
    rw [ite_eq_left (fun (i : Fin (mcRy θ 0).1) (hi : i ≠ tgt θ 0) => absurd (Fin.fin_one_eq_zero i) hi),
      Fin.sum_univ_two, hz, hz]
    exact act_op1_ket' (ryMat θ) z
  | k + 1, z => by
    obtain ⟨c, t, rfl⟩ := AE.exists_append_one (n := (mcRy θ k).1) z
    have htgt : tgt θ (k + 1) = Fin.natAdd 1 (tgt θ k) := rfl
    have hcond : (∀ i, i ≠ tgt θ (k + 1) → (Fin.append ![c] t : Qubits (1 + (mcRy θ k).1)) i = 1) ↔
        c = 1 ∧ ∀ i, i ≠ tgt θ k → t i = 1 := by
      rw [htgt]
      constructor
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have := h (Fin.castAdd _ 0) (fun h' => by
            have := congrArg Fin.val h'
            simp at this
            omega)
          simpa using this
        · have := h (Fin.natAdd 1 i) (fun h' => hi ((Fin.natAdd_inj _).1 h'))
          simpa using this
      · rintro ⟨hc, ht⟩ i hi
        induction i using Fin.addCases with
        | left i₀ =>
          rw [Fin.fin_one_eq_zero i₀, Fin.append_left]
          simpa using hc
        | right i₁ =>
          rw [Fin.append_right]
          exact ht i₁ fun h' => hi (by rw [h'])
    have hpow : act ((mcRy θ k).2.mat ^ (c : ℕ)) (ket t) =
        if c = 1 then act (mcRy θ k).2.mat (ket t) else ket t := by
      fin_cases c
      · simp [act_one]
      · simp
    have happ : (Fin.append ![c] t : Qubits (1 + (mcRy θ k).1)) (tgt θ (k + 1)) = t (tgt θ k) := by
      rw [htgt, Fin.append_right]
    show act (controlled (mcRy θ k).2.mat) (ket (Fin.append ![c] t)) = _
    rw [← tensor_ket, act_controlled_tensor, hpow, happ]
    by_cases hc : c = 1
    · subst hc
      rw [ite_eq_left rfl, mc_act θ k t]
      by_cases ht : ∀ i, i ≠ tgt θ k → t i = 1
      · rw [ite_eq_left ht, ite_eq_left (hcond.2 ⟨rfl, ht⟩), tensor_sum_right]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [tensor_smul_right, tensor_ket, ← update_append_right]
        rfl
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht (hcond.1 h).2), tensor_ket]
        rfl
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.1 h).1), tensor_ket]
      rfl

/-- The multi-controlled gate's wires inside `selRy`. -/
abbrev mcW (θ : ℝ) (b : ℕ) : Fin (mcRy θ b).1 ↪ Fin (b + 1) :=
  (finCongr (mcRy_arity θ b)).toEmbedding

lemma mcW_tgt (θ : ℝ) (b : ℕ) : mcW θ b (tgt θ b) = Fin.last b :=
  Fin.ext (by simp [tgt_val])

lemma mcW_ne_tgt {θ : ℝ} {b : ℕ} {i : Fin (mcRy θ b).1} (hi : i ≠ tgt θ b) :
    ((mcW θ b i : Fin (b + 1)) : ℕ) < b := by
  have h1 : ((mcW θ b i : Fin (b + 1)) : ℕ) < b + 1 := (mcW θ b i).isLt
  have h2 : ((mcW θ b i : Fin (b + 1)) : ℕ) ≠ b := by
    intro h
    apply hi
    apply (mcW θ b).injective
    rw [mcW_tgt]
    exact Fin.ext h
  omega

/-- **`R_y(θ)` with `b` controls on the wires of `selRy`**: it rotates the last qubit when the value
bits are all `1`. -/
theorem act_mc_wires (θ : ℝ) {b : ℕ} (v : Qubits b) (r : Fin 2) :
    act (embed (mcW θ b) (mcRy θ b).2.mat) (ket (Fin.append v ![r])) =
      if (∀ i, v i = 1) then ∑ r' : Fin 2, ryMat θ r' r • ket (Fin.append v ![r'])
      else ket (Fin.append v ![r]) := by
  set x : Qubits (b + 1) := Fin.append v ![r] with hx
  have hxt : (x ∘ mcW θ b) (tgt θ b) = r := by
    have hl : Fin.last b = Fin.natAdd b (0 : Fin 1) := Fin.ext (by simp)
    rw [Function.comp_apply, mcW_tgt, hx, hl, Fin.append_right]
    rfl
  have hall : (∀ i, i ≠ tgt θ b → (x ∘ mcW θ b) i = 1) ↔ ∀ i, v i = 1 := by
    constructor
    · intro h j
      have hj : (finCongr (mcRy_arity θ b)).symm (Fin.castSucc j) ≠ tgt θ b := by
        intro h'
        have := congrArg (mcW θ b) h'
        rw [mcW_tgt] at this
        have h2 : (mcW θ b) ((finCongr (mcRy_arity θ b)).symm (Fin.castSucc j)) = Fin.castSucc j :=
          (finCongr (mcRy_arity θ b)).apply_symm_apply _
        rw [h2] at this
        exact Fin.castSucc_ne_last j this
      have := h _ hj
      rw [Function.comp_apply] at this
      have h2 : (mcW θ b) ((finCongr (mcRy_arity θ b)).symm (Fin.castSucc j)) = Fin.castSucc j :=
        (finCongr (mcRy_arity θ b)).apply_symm_apply _
      rw [h2, hx] at this
      exact (Fin.append_left v ![r] j).symm.trans this
    · intro h i hi
      have hlt := mcW_ne_tgt hi
      rw [Function.comp_apply, hx]
      have : (mcW θ b i : Fin (b + 1)) = Fin.castAdd 1 ⟨_, hlt⟩ := Fin.ext rfl
      rw [this, Fin.append_left]
      exact h _
  have hagree : ∀ y y' : Qubits (b + 1), Agree (mcW θ b) y y' := by
    intro y y' j hj
    exact absurd ((finCongr (mcRy_arity θ b)).apply_symm_apply j) (hj _)
  have hfill : ∀ r' : Fin 2, fill (mcW θ b) (Function.update (x ∘ mcW θ b) (tgt θ b) r') x =
      Fin.append v ![r'] := by
    intro r'
    have hc : Function.update (x ∘ mcW θ b) (tgt θ b) r' = (Fin.append v ![r']) ∘ mcW θ b := by
      funext i
      by_cases hi : i = tgt θ b
      · subst hi
        have hl : Fin.last b = Fin.natAdd b (0 : Fin 1) := Fin.ext (by simp)
        rw [Function.update_self, Function.comp_apply, mcW_tgt, hl, Fin.append_right]
        rfl
      · rw [Function.update_of_ne hi, Function.comp_apply, Function.comp_apply]
        have hlt := mcW_ne_tgt hi
        have : (mcW θ b i : Fin (b + 1)) = Fin.castAdd 1 ⟨_, hlt⟩ := Fin.ext rfl
        rw [this, hx, Fin.append_left, Fin.append_left]
    rw [hc]
    exact fill_of_agree (hagree _ _)
  by_cases hv : ∀ i, v i = 1
  · rw [ite_eq_left hv]
    have := act_embed_of_col (mcW θ b) (mcRy θ b).2.mat x Finset.univ
      (fun r' => ryMat θ r' r) (fun r' => Function.update (x ∘ mcW θ b) (tgt θ b) r')
      (by rw [mc_act, ite_eq_left (hall.2 hv), hxt])
    rw [this]
    simp_rw [hfill]
  · rw [ite_eq_right hv]
    have := act_embed_of_col (mcW θ b) (mcRy θ b).2.mat x {()} (fun _ => 1)
      (fun _ => x ∘ mcW θ b) (by rw [mc_act, ite_eq_right (fun h => hv (hall.1 h))]; simp)
    rw [this]
    simp only [Finset.sum_singleton, one_smul]
    rw [fill_of_agree (hagree _ _)]

/-! ## The flips and one selected rotation -/

/-- The value bits after `flips y`: `v i` flipped where `y i = 0`. -/
def flipv {b : ℕ} (y v : Qubits b) : Qubits b :=
  fun i => if y i = 0 then 1 - v i else v i

lemma flipv_flipv {b : ℕ} (y v : Qubits b) : flipv y (flipv y v) = v := by
  funext i
  unfold flipv
  split_ifs <;> omega

lemma flipv_eq_one {b : ℕ} (y v : Qubits b) : (∀ i, flipv y v i = 1) ↔ v = y := by
  constructor
  · intro h
    funext i
    have := h i
    unfold flipv at this
    split_ifs at this with hy <;> omega
  · rintro rfl i
    unfold flipv
    split_ifs with hy <;> omega

lemma act_flips {b : ℕ} (y v : Qubits b) (r : Fin 2) :
    act (Circuit.eval (fun _ s => s.mat) (flips y)) (ket (Fin.append v ![r])) =
      ket (Fin.append (flipv y v) ![r]) := by
  have hl : flips y = (((List.finRange b).filter fun i => y i = 0).map Fin.castSucc).map
      fun j => (⟨Gate.X, AA.wire j⟩ : Instr Gate (b + 1)) := by
    rw [flips, List.map_map]
    rfl
  have hnd : (((List.finRange b).filter fun i => y i = 0).map Fin.castSucc).Nodup :=
    ((List.nodup_finRange b).filter _).map (Fin.castSucc_injective b)
  rw [hl, AA.act_xList _ hnd]
  congr 1
  funext j
  induction j using Fin.addCases with
  | left i =>
    have hm : (Fin.castAdd 1 i ∈ ((List.finRange b).filter fun i => y i = 0).map Fin.castSucc) ↔
        y i = 0 := by
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨i', hi', he⟩
        rw [← Fin.castSucc_inj.1 he]
        exact hi'
      · intro h
        exact ⟨i, h, rfl⟩
    rw [Fin.append_left, Fin.append_left]
    unfold flipv
    by_cases h : y i = 0
    · rw [ite_eq_left (hm.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hm.1 h')), ite_eq_right h]
  | right k =>
    have hm : Fin.natAdd b k ∉ ((List.finRange b).filter fun i => y i = 0).map Fin.castSucc := by
      simp only [List.mem_map, not_exists, not_and]
      intro i _ he
      have := congrArg Fin.val he
      simp at this
      omega
    rw [ite_eq_right hm, Fin.append_right, Fin.append_right]

/-- **`selRy θ y`** rotates the last qubit exactly when the value bits are `y`. -/
theorem act_selRy (θ : ℝ) {b : ℕ} (y v : Qubits b) (r : Fin 2) :
    act (Circuit.eval (fun _ s => s.mat) (selRy θ y)) (ket (Fin.append v ![r])) =
      if v = y then ∑ r' : Fin 2, ryMat θ r' r • ket (Fin.append v ![r'])
      else ket (Fin.append v ![r]) := by
  have hev : Circuit.eval (fun _ s => s.mat) (selRy θ y) =
      Circuit.eval (fun _ s => s.mat) (flips y) *
        (embed (mcW θ b) (mcRy θ b).2.mat * Circuit.eval (fun _ s => s.mat) (flips y)) := by
    rw [selRy, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, one_mul]
    rfl
  rw [hev, act_mul, act_mul, mul_apply_eq_comp, mul_apply_eq_comp, act_flips, act_mc_wires]
  by_cases h : v = y
  · rw [ite_eq_left ((flipv_eq_one y v).2 h), ite_eq_left h, map_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [map_smul, act_flips, flipv_flipv, h]
  · rw [ite_eq_right (fun h' => h ((flipv_eq_one y v).1 h')), ite_eq_right h, act_flips, flipv_flipv]

/-! ## The multiplexed rotation -/

lemma act_flatMap_selRy {b : ℕ} (θ : Qubits b → ℝ) (L : List (Qubits b)) (hL : L.Nodup) (v : Qubits b)
    (r : Fin 2) :
    act (Circuit.eval (fun _ s => s.mat) (L.flatMap fun y => selRy (θ y) y)) (ket (Fin.append v ![r])) =
      if v ∈ L then ∑ r' : Fin 2, ryMat (θ v) r' r • ket (Fin.append v ![r'])
      else ket (Fin.append v ![r]) := by
  induction L generalizing r with
  | nil => simp [act_one]
  | cons y L ih =>
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, Circuit.eval_append, act_mul, mul_apply_eq_comp, act_selRy]
    by_cases hv : v = y
    · subst hv
      rw [ite_eq_left rfl, ite_eq_left List.mem_cons_self, map_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [map_smul, ih hL.2, ite_eq_right hL.1]
    · rw [ite_eq_right hv, ih hL.2]
      simp only [List.mem_cons, hv, false_or]

/-- **`muxRy f`** rotates the last qubit by `R_y(wAngle (f v))` when the value bits are `v`. -/
theorem act_muxRy {b : ℕ} (f : Qubits b → ℝ) (v : Qubits b) (r : Fin 2) :
    act (Circuit.eval (fun _ s => s.mat) (muxRy f)) (ket (Fin.append v ![r])) =
      ∑ r' : Fin 2, ryMat (wAngle (f v)) r' r • ket (Fin.append v ![r']) := by
  rw [muxRy, act_flatMap_selRy (fun y => wAngle (f y)) _ (Finset.nodup_toList _),
    ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ v))]

/-- The multiplexed rotation inside `𝒜′`'s registers. -/
theorem act_rot_lab {a g b c : ℕ} (f : Qubits b → ℝ) (ℓ : Qubits a) (z : Qubits g) (v : Qubits b)
    (u : Qubits c) (r : Fin 2) :
    act (embed (rotW a g b c) (Circuit.eval (fun _ s => s.mat) (muxRy f))) (ket (lab ℓ z v u r)) =
      ∑ r' : Fin 2, ryMat (wAngle (f v)) r' r • ket (lab ℓ z v u r') := by
  rw [act_embed_of_col (rotW a g b c) _ (lab ℓ z v u r) Finset.univ (fun r' => ryMat (wAngle (f v)) r' r)
    (fun r' => Fin.append v ![r']) (by rw [lab_comp_rotW, act_muxRy])]
  simp_rw [fill_rotW]

/-- `R_y(2 arcsin √φ)|0⟩ = √(1 − φ)|0⟩ + √φ|1⟩` for `0 ≤ φ ≤ 1`. -/
lemma ry_wAngle {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    ryMat (wAngle φ) 0 0 = ((Real.sqrt (1 - φ) : ℝ) : ℂ) ∧
      ryMat (wAngle φ) 1 0 = ((Real.sqrt φ : ℝ) : ℂ) := by
  have hs0 : 0 ≤ Real.sqrt φ := Real.sqrt_nonneg φ
  have hs1 : Real.sqrt φ ≤ 1 := Real.sqrt_le_one.mpr h1
  have hhalf : wAngle φ / 2 = Real.arcsin (Real.sqrt φ) := by
    unfold wAngle
    ring
  refine ⟨?_, ?_⟩
  · simp only [ryMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [hhalf, Real.cos_arcsin, Real.sq_sqrt h0]
  · simp only [ryMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hhalf, Real.sin_arcsin (by linarith) hs1]

end

end QCertBench.MEANBOUNDED
