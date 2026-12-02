import QCertBench.GAPPEDPE.Runs

/-!
# GAPPEDPE: the vote into `C`

* `act_patternPhase`: the gates for a pattern `w` multiply `|y⟩` by `−1` exactly when `C` is `1` and `P` is `w`
  (item AA's `X` layers and `mcz`).
* `act_patterns`: for all patterns with vote `1`, `|y⟩` gets `−1` exactly when `C` is `1` and the vote of `P` is `1`.
* `act_voteCircuit`: with `H` on `C` before and after, `|0⟩_C ⊗ Γ ⊗ ψ` becomes `|0⟩_C ⊗ Γ₀ ⊗ ψ + |1⟩_C ⊗ Γ₁ ⊗ ψ`,
  where `Γ_c` keeps the patterns with vote `c`.
-/

namespace QCertBench.GAPPEDPE

open QCertBench.CIRCUIT QCertBench.QPE Matrix

noncomputable section

variable {R m q : ℕ}

lemma pPart_apply (y : Qubits (1 + (R * m + q))) (i : Fin (R * m)) : pPart y i = y (pWire R m q i) :=
  congrArg y (Fin.ext rfl)

lemma cPart_eq (y : Qubits (1 + (R * m + q))) : cPart y = ![y (cWire R m q)] :=
  funext fun i => by fin_cases i; exact congrArg y (Fin.ext rfl)

lemma pWire_injective : Function.Injective (pWire R m q) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [pWire] at this; omega)

lemma pWire_ne_cWire (i : Fin (R * m)) : pWire R m q i ≠ cWire R m q := fun h => by
  have := congrArg Fin.val h
  simp only [pWire, cWire] at this
  omega

/-! ## One pattern -/

/-- The wires flipped by the `X` layer of `w`: the bits of `P` where `w` has a `0`. -/
def flipSet (w : Qubits (R * m)) : List (Fin (1 + (R * m + q))) :=
  ((List.finRange (R * m)).filter fun i => w i = 0).map (pWire R m q)

lemma flipSet_nodup (w : Qubits (R * m)) : (flipSet (q := q) w).Nodup :=
  ((List.nodup_finRange _).filter _).map pWire_injective

lemma mem_flipSet_pWire (w : Qubits (R * m)) (i : Fin (R * m)) :
    pWire R m q i ∈ flipSet (q := q) w ↔ w i = 0 := by
  rw [flipSet, List.mem_map]
  constructor
  · rintro ⟨i', hi', he⟩
    rw [pWire_injective he] at hi'
    simpa using hi'
  · intro h
    exact ⟨i, by simpa using h, rfl⟩

lemma cWire_not_mem_flipSet (w : Qubits (R * m)) : cWire R m q ∉ flipSet (q := q) w := by
  rw [flipSet, List.mem_map]
  rintro ⟨i, -, he⟩
  exact pWire_ne_cWire i he

/-- The label after the `X` layer of `w`. -/
def flipP (w : Qubits (R * m)) (y : Qubits (1 + (R * m + q))) : Qubits (1 + (R * m + q)) :=
  fun j => if j ∈ flipSet (q := q) w then 1 - y j else y j

lemma flipP_flipP (w : Qubits (R * m)) (y : Qubits (1 + (R * m + q))) : flipP w (flipP w y) = y := by
  funext j
  unfold flipP
  split_ifs with h
  · rw [sub_sub_cancel]
  · rfl

lemma act_xPattern (w : Qubits (R * m)) (y : Qubits (1 + (R * m + q))) :
    act (Circuit.eval (fun _ g => g.mat) (xPattern (q := q) w)) (ket y) = ket (flipP w y) := by
  have hx : xPattern (q := q) w =
      (flipSet (q := q) w).map fun j => (⟨Gate.X, AA.wire j⟩ : Instr Gate (1 + (R * m + q))) := by
    rw [flipSet, List.map_map]
    rfl
  rw [hx, AA.act_xList _ (flipSet_nodup w)]
  rfl

lemma flipP_pWire (w : Qubits (R * m)) (y : Qubits (1 + (R * m + q))) (i : Fin (R * m)) :
    flipP w y (pWire R m q i) = 1 ↔ y (pWire R m q i) = w i := by
  unfold flipP
  by_cases hw : w i = 0
  · rw [ite_eq_left ((mem_flipSet_pWire w i).2 hw), hw]
    generalize y (pWire R m q i) = b
    fin_cases b <;> decide
  · rw [ite_eq_right fun h => hw ((mem_flipSet_pWire w i).1 h)]
    have hw1 : w i = 1 := by
      generalize w i = b at hw ⊢
      fin_cases b <;> simp_all
    rw [hw1]

lemma flipP_cWire (w : Qubits (R * m)) (y : Qubits (1 + (R * m + q))) :
    flipP w y (cWire R m q) = y (cWire R m q) := by
  unfold flipP
  rw [ite_eq_right (cWire_not_mem_flipSet w)]

/-- The wires of `mcz` for the vote. -/
def mczWires (R m q : ℕ) : Fin (AA.mcz (R * m)).1 ↪ Fin (1 + (R * m + q)) :=
  (finCongr (AA.mcz_arity (R * m))).toEmbedding.trans (pcWires R m q)

lemma pcWires_lt (k : Fin (R * m + 1)) (hk : (k : ℕ) < R * m) :
    pcWires R m q k = pWire R m q ⟨k, hk⟩ := by
  show (if h : (k : ℕ) < R * m then pWire R m q ⟨k, h⟩ else cWire R m q) = _
  rw [dite_eq_left_of_eq_true (eq_true hk)]

lemma pcWires_last : pcWires R m q ⟨R * m, by omega⟩ = cWire R m q := by
  show (if h : R * m < R * m then pWire R m q ⟨R * m, h⟩ else cWire R m q) = _
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl _))]

lemma all_mczWires (y : Qubits (1 + (R * m + q))) :
    (∀ k, (y ∘ mczWires R m q) k = 1) ↔ (∀ i, y (pWire R m q i) = 1) ∧ y (cWire R m q) = 1 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h ((finCongr (AA.mcz_arity (R * m))).symm ⟨i, by omega⟩)
      simp only [Function.comp_apply, mczWires, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at this
      rwa [pcWires_lt _ i.2] at this
    · have := h ((finCongr (AA.mcz_arity (R * m))).symm ⟨R * m, by omega⟩)
      simp only [Function.comp_apply, mczWires, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at this
      rwa [pcWires_last] at this
  · rintro ⟨hp, hc⟩ k
    simp only [Function.comp_apply, mczWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    set k' := finCongr (AA.mcz_arity (R * m)) k
    by_cases hk : (k' : ℕ) < R * m
    · rw [pcWires_lt k' hk]
      exact hp _
    · have hk' : k' = ⟨R * m, by omega⟩ := Fin.ext (by show (k' : ℕ) = R * m; have := k'.2; omega)
      rw [hk', pcWires_last]
      exact hc

/-- The sign of pattern `w` on `|y⟩`: `−1` when `C` is `1` and `P` is `w`. -/
def patternSign (w : Qubits (R * m)) (y : Qubits (1 + (R * m + q))) : ℂ :=
  if pPart y = w ∧ y (cWire R m q) = 1 then -1 else 1

/-- **One pattern**: the gates for `w` multiply `|y⟩` by `patternSign w y`. -/
theorem act_patternPhase (w : Qubits (R * m)) (y : Qubits (1 + (R * m + q))) :
    act (Circuit.eval (fun _ g => g.mat) (patternPhase (q := q) w)) (ket y) =
      patternSign w y • ket y := by
  rw [patternPhase, Circuit.eval_append, Circuit.eval_append, AA.act_mul_apply, AA.act_mul_apply,
    act_xPattern, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  show act _ (act (embed (mczWires R m q) (AA.mcz (R * m)).2.mat) (ket (flipP w y))) = _
  rw [AA.act_embed_ket_of_diag _ AA.allOnesSign (AA.act_mcz (R * m)), map_smul, act_xPattern,
    flipP_flipP]
  congr 1
  unfold AA.allOnesSign patternSign
  congr 1
  apply propext
  rw [all_mczWires, flipP_cWire]
  constructor
  · rintro ⟨hp, hc⟩
    exact ⟨funext fun i => by rw [pPart_apply]; exact (flipP_pWire w y i).1 (hp i), hc⟩
  · rintro ⟨hp, hc⟩
    exact ⟨fun i => (flipP_pWire w y i).2 (by rw [show y (pWire R m q i) = pPart y i from
      (pPart_apply y i).symm, hp]), hc⟩

/-! ## All patterns with vote `1` -/

lemma act_patternList (l : List (Qubits (R * m))) (y : Qubits (1 + (R * m + q))) :
    act (Circuit.eval (fun _ g => g.mat) (l.flatMap (patternPhase (q := q)))) (ket y) =
      (l.map fun w => patternSign w y).prod • ket y := by
  induction l with
  | nil => simp [act_one]
  | cons w l ih =>
    rw [List.flatMap_cons, Circuit.eval_append, AA.act_mul_apply, act_patternPhase, map_smul, ih,
      smul_smul, List.map_cons, List.prod_cons]

/-- The sign of the vote on `|y⟩`: `−1` when `C` is `1` and the vote of `P` is `1`. -/
def voteSign (φ : ℝ) (y : Qubits (1 + (R * m + q))) : ℂ :=
  if vote φ (pPart y) = 1 ∧ y (cWire R m q) = 1 then -1 else 1

lemma prod_patternSign (φ : ℝ) (y : Qubits (1 + (R * m + q))) :
    (((Finset.univ.filter fun w : Qubits (R * m) => vote φ w = 1).toList.map fun w =>
      patternSign w y).prod) = voteSign φ y := by
  rw [Finset.prod_map_toList]
  unfold patternSign voteSign
  by_cases hc : y (cWire R m q) = 1
  · simp only [hc, and_true]
    rw [Finset.prod_ite_eq]
    simp
  · simp [hc]

/-! ## `H` on `C` -/

lemma wire_cWire_eq : AA.wire (cWire R m q) = Fin.castAddEmb (R * m + q) :=
  Function.Embedding.ext fun i => by fin_cases i; rfl

lemma act_Hc (u : State 1) (v : State (R * m + q)) :
    act (embed (AA.wire (cWire R m q)) Gate.H.mat) (tensor u v) = tensor (act Gate.H.mat u) v := by
  rw [wire_cWire_eq, embed_castAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

/-- `H|0⟩ = 2^{-1/2}(|0⟩ + |1⟩)` and `H|1⟩ = 2^{-1/2}(|0⟩ − |1⟩)`. -/
lemma act_H_ket (b : Fin 2) :
    act Gate.H.mat (ket ![b]) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ((-1 : ℂ) ^ (b : ℕ)) • ket ![1]) := by
  rw [act_ket]
  ext x
  have hx : x = ![x 0] := funext fun i => by fin_cases i; rfl
  simp only [Gate.mat, op1, hadamardMat, of_apply, PiLp.add_apply, PiLp.smul_apply, ket_apply,
    smul_eq_mul]
  rw [hx]
  generalize x 0 = c
  fin_cases b <;> fin_cases c <;> simp [funext_iff]

/-! ## The vote -/

/-- The part of `Γ` with vote `c`. -/
def Gsel (φ : ℝ) (Γ : State (R * m)) (c : Fin 2) : State (R * m) :=
  WithLp.toLp 2 fun w => if vote φ w = c then Γ w else 0

/-- A gate circuit that multiplies each `|y⟩` by `d y` multiplies each amplitude by it. -/
lemma act_diag {n : ℕ} (D : Op n) (d : Qubits n → ℂ) (hD : ∀ y, act D (ket y) = d y • ket y)
    (s : State n) (z : Qubits n) : act D s z = d z * s z := by
  rw [act_apply, Finset.sum_eq_single z]
  · rw [AA.entry_of_diag d hD, ite_eq_left rfl]
  · intro b _ hb
    rw [AA.entry_of_diag d hD, ite_eq_right (Ne.symm hb), zero_mul]
  · simp

/-- **The vote into `C`**: `|0⟩_C ⊗ Γ ⊗ ψ` becomes `|0⟩_C ⊗ Γ₀ ⊗ ψ + |1⟩_C ⊗ Γ₁ ⊗ ψ`. -/
theorem act_voteCircuit (φ : ℝ) (Γ : State (R * m)) (ψ : State q) :
    act (Circuit.eval (fun _ g => g.mat) (voteCircuit φ R m q)) (tensor (ket 0) (tensor Γ ψ)) =
      tensor (ket ![0]) (tensor (Gsel φ Γ 0) ψ) + tensor (ket ![1]) (tensor (Gsel φ Γ 1) ψ) := by
  set D := Circuit.eval (fun _ g => g.mat)
    ((Finset.univ.filter fun w : Qubits (R * m) => vote φ w = 1).toList.flatMap
      (patternPhase (q := q)))
  have hD : ∀ y, act D (ket y) = voteSign φ y • ket y := fun y => by
    rw [act_patternList, prod_patternSign]
  have h0 : (ket (0 : Qubits 1)) = ket ![0] := congrArg ket (funext fun i => by fin_cases i; rfl)
  rw [voteCircuit, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    one_mul, AA.act_mul_apply, AA.act_mul_apply]
  show act (embed _ Gate.H.mat) (act D (act (embed _ Gate.H.mat) _)) = _
  rw [h0, act_Hc, act_H_ket]
  -- `D` on `2^{-1/2}(|0⟩ + |1⟩) ⊗ Γ ⊗ ψ`, coordinate by coordinate
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hD1 : act D (tensor (r • (ket ![0] + ((-1 : ℂ) ^ ((0 : Fin 2) : ℕ)) • ket ![1])) (tensor Γ ψ)) =
      tensor (r • ket ![0]) (tensor Γ ψ) +
        tensor (r • ket ![1]) (tensor (WithLp.toLp 2 fun w =>
          (if vote φ w = 1 then (-1 : ℂ) else 1) * Γ w) ψ) := by
    ext z
    rw [act_diag D _ hD, PiLp.add_apply, tensor3_apply, tensor3_apply, tensor3_apply]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply, voteSign, cPart_eq]
    by_cases hc : z (cWire R m q) = 1
    · simp [hc]
    · have hc0 : z (cWire R m q) = 0 := by
        generalize z (cWire R m q) = b at hc ⊢
        fin_cases b <;> simp_all
      simp [hc0]
  rw [hD1, map_add, tensor_smul_left, tensor_smul_left, map_smul, map_smul, act_Hc, act_Hc,
    act_H_ket, act_H_ket]
  ext z
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tensor3_apply, ket_apply, Gsel]
  have hs : r * r = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [cPart_eq]
  have hv2 : vote φ (pPart z) = 0 ∨ vote φ (pPart z) = 1 := by
    generalize vote φ (pPart z) = v
    fin_cases v <;> simp
  generalize z (cWire R m q) = b
  fin_cases b <;> rcases hv2 with hv | hv <;> simp [hv, funext_iff] <;>
    linear_combination 2 * (Γ (pPart z) * ψ (sysPart z)) * hs

end

end QCertBench.GAPPEDPE
