import QAlgLib.BOOLORCL.Statement
import QAlgLib.CTMODEL.Sanity
import QAlgLib.AA.PhaseFromBit
import QAlgLib.ARITH.Sanity

/-!
# BOOLORCL: sanity checks

The definitions of `QAlgLib.BOOLORCL.Statement` mean what the sources print, the hypotheses of
the two claims hold together for every parameter range the sources cover, and the conclusions are
not trivial:

* **`U_f` is the printed map.** `act_boolOracle_ket`: `U_f |x⟩|y⟩ = |x⟩|y ⊕ f(x)⟩` (Tan25
  Lemma 2.3); `boolOracle_mem_unitaryGroup`: it is unitary ("the unitary mapping"); it is item
  `EXACTUNIV`'s basis permutation `perm (oracleMap f)` (`boolOracle_eq_perm`); for one output bit it
  is item `AA`'s bit oracle (`boolOracle_eq_bitOracle`, accepted definition
  `QAlgLib.Query.bitOracle`).
* **`S_σ` is the printed matrix.** `act_signOracle_ket`: `S_σ |x⟩ = σ_x |x⟩` (Liu26 p. 3);
  `signOracle_mem_unitaryGroup`: unitary when `σ` takes values `±1`; YZZ26's Boolean phase oracle
  (a diagonal matrix with entries `±1`) is exactly some `S_σ` (`phaseOracle_form`); every `S_σ` is
  item `AA`'s phase oracle of the Boolean function `f(x) = (1 − σ_x)/2` that Liu26 uses for the
  kickback (`signOracle_eq_phaseOracle`).
* **Hypotheses.** For every `n` and every `r ≥ 1` there is a Boolean function `f` with `U_f ≠ I`
  (`booleanOracle_hyps`); for every `n` there is a sign vector with `S_σ ≠ I`, already for `n = 0`
  (`signOracle_hyps`).
* **Conclusions are not trivial.** The empty program implements neither `U_f` for `f ≠ 0`
  (`not_exactImpl_nil_bool`) nor `S_σ` for `σ ≡ -1` (`not_exactImpl_nil_sign`; at `n = 0` this is
  the global sign `-1`, so the phase counts).
* **The conclusions hold for small cases, in the stated wire layout** (added after the draft
  reviews of 2026-12-07): `U_f` for `f = id` is `CNOT` from the `x` wire to the `y` wire
  (`hasExactImpl_boolOracle_id`); the AND oracle is the Toffoli gate with controls on the `x` wires
  and target the `y` wire, 7 T gates (`hasExactImpl_boolOracle_and`), and the Toffoli gate with its
  target on an `x` wire is rejected (`not_exactImpl_boolOracle_and_swapped`); for `n = 0`, `f ≡ 1`
  gives `X` on the `y` wire (`hasExactImpl_boolOracle_const`); for `n = 0`, `S_σ = -1` has an exact
  implementation with one ancilla and no T gate (`hasExactImpl_signOracle_neg_one`).
* **The bounds.** `sqrt_two_pow`: `√(2^n) = 2^{n/2}`, the sources' form in `SignOracle`.
  `booleanOracle_blockForm` and `signOracle_blockForm`: the block's printed bounds
  `c (√(r 2^n) + r + n)` and `c (2^{n/2} + n)` (issue USYN-2) follow from the claims, so the
  statement is at least as strong as the block's (T).
-/

namespace QAlgLib.BOOLORCL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

variable {n r : ℕ}

/-! ## `U_f` -/

lemma oracleMap_append (f : Qubits n → Qubits r) (x : Qubits n) (y : Qubits r) :
    oracleMap f (Fin.append x y) = Fin.append x (y + f x) := by
  simp [oracleMap]

lemma oracleMap_oracleMap (f : Qubits n → Qubits r) (z : Qubits (n + r)) :
    oracleMap f (oracleMap f z) = z := by
  have hz : z = Fin.append (fun i => z (Fin.castAdd r i)) (fun j => z (Fin.natAdd n j)) :=
    Fin.append_castAdd_natAdd.symm
  rw [hz, oracleMap_append, oracleMap_append, add_assoc]
  have h : ∀ c : Qubits r, c + c = 0 := fun c => funext fun j => by
    have : ∀ a : Fin 2, a + a = 0 := by decide
    exact this (c j)
  rw [h, add_zero]

lemma act_boolOracle_ket' (f : Qubits n → Qubits r) (z : Qubits (n + r)) :
    act (boolOracle f) (ket z) = ket (oracleMap f z) := by
  rw [act_ket]
  ext z'
  simp [boolOracle, ket_apply]

/-- **`U_f |x⟩|y⟩ = |x⟩|y ⊕ f(x)⟩`** (Tan25 Lemma 2.3, GKW24 Lemma 2.1, Liu26 Lemma 1). -/
theorem act_boolOracle_ket (f : Qubits n → Qubits r) (x : Qubits n) (y : Qubits r) :
    act (boolOracle f) (ket (Fin.append x y)) = ket (Fin.append x (y + f x)) := by
  rw [act_boolOracle_ket', oracleMap_append]

lemma boolOracle_conjTranspose (f : Qubits n → Qubits r) : (boolOracle f)ᴴ = boolOracle f := by
  ext z z'
  simp only [conjTranspose_apply, boolOracle, of_apply]
  have h : z' = oracleMap f z ↔ z = oracleMap f z' := by
    constructor
    · rintro rfl
      rw [oracleMap_oracleMap]
    · rintro rfl
      rw [oracleMap_oracleMap]
  by_cases hz : z = oracleMap f z'
  · rw [ite_eq_left (h.2 hz), ite_eq_left hz, star_one]
  · rw [ite_eq_right (fun h' => hz (h.1 h')), ite_eq_right hz, star_zero]

/-- **`U_f` is unitary.** -/
theorem boolOracle_mem_unitaryGroup (f : Qubits n → Qubits r) :
    boolOracle f ∈ unitaryGroup (Qubits (n + r)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, boolOracle_conjTranspose]
  refine AA.op_ext fun z => ?_
  rw [AA.act_mul_apply, act_boolOracle_ket', act_boolOracle_ket', oracleMap_oracleMap, act_one,
    one_apply_eq_self]

/-- **`U_f` is item `EXACTUNIV`'s basis permutation of `oracleMap f`**, by definition, so the
lemmas on `EXACTUNIV.perm` apply to it. -/
theorem boolOracle_eq_perm (f : Qubits n → Qubits r) :
    boolOracle f = EXACTUNIV.perm (oracleMap f) :=
  rfl

/-- **For one output bit, `U_f` is item `AA`'s bit oracle** `|i, b⟩ ↦ |i, b ⊕ f(i)⟩`. -/
theorem boolOracle_eq_bitOracle (f : Qubits n → Qubits 1) :
    boolOracle f = Query.bitOracle (fun x => f x 0) := by
  ext z z'
  simp only [boolOracle, Query.bitOracle, of_apply]
  congr 2
  simp only [oracleMap, Query.bitFlip, Query.target]
  congr 1
  funext j
  fin_cases j
  rfl

lemma boolOracle_ne_one (f : Qubits n → Qubits r) (hf : f ≠ 0) : boolOracle f ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra hc
    exact hf (funext fun x => by_contra fun h => hc ⟨x, h⟩)
  have h1 := congrFun (congrFun h (Fin.append x (0 + f x))) (Fin.append x 0)
  rw [boolOracle, of_apply, oracleMap_append, ite_eq_left rfl] at h1
  have hne : Fin.append x (0 + f x) ≠ Fin.append x (0 : Qubits r) := by
    intro he
    apply hx
    funext j
    have := congrFun he (Fin.natAdd n j)
    simpa using this
  rw [one_apply_ne hne] at h1
  exact one_ne_zero h1

/-- **The hypotheses of `BooleanOracle` hold in every range**: for every `n` and every `r ≥ 1`
there is a Boolean function `f` (all outputs `1`) with `U_f ≠ I`. -/
theorem booleanOracle_hyps (n r : ℕ) (hr : 1 ≤ r) :
    ∃ f : Qubits n → Qubits r, f ≠ 0 ∧ boolOracle f ≠ 1 := by
  refine ⟨fun _ _ => 1, fun h => ?_, boolOracle_ne_one _ fun h => ?_⟩
  · have := congrFun (congrFun h 0) ⟨0, hr⟩
    exact one_ne_zero this
  · have := congrFun (congrFun h 0) ⟨0, hr⟩
    exact one_ne_zero this

/-- **The conclusion of `BooleanOracle` is not trivial**: for `f ≠ 0`, the empty program (with any
number of ancillas) is not an exact implementation of `U_f`. -/
theorem not_exactImpl_nil_bool (f : Qubits n → Qubits r) (hf : f ≠ 0) (m : ℕ) :
    ¬ ExactImpl ([] : Program ((n + r) + m)) (boolOracle f) := by
  rw [ExactImpl, MCGATE.cleanImpl_nil_iff]
  exact boolOracle_ne_one f hf

/-! ## `S_σ` -/

/-- **`S_σ |x⟩ = σ_x |x⟩`** (Liu26 p. 3). -/
theorem act_signOracle_ket (σ : Qubits n → ℂ) (x : Qubits n) :
    act (signOracle σ) (ket x) = σ x • ket x := by
  rw [act_ket]
  ext z
  by_cases h : z = x
  · subst h
    simp [signOracle, ket_apply]
  · simp [signOracle, ket_apply, h]

/-- **`S_σ` is unitary** when every `σ x` is `±1` (YZZ26: "`D ∈ U(2^n)`"). -/
theorem signOracle_mem_unitaryGroup (σ : Qubits n → ℂ) (hσ : ∀ x, σ x = 1 ∨ σ x = -1) :
    signOracle σ ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, signOracle, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rcases hσ x with h | h <;> simp [h]

/-- **YZZ26's Boolean phase oracle is an `S_σ`**: a matrix whose off-diagonal entries vanish and
whose diagonal entries are all `±1` is `S_σ` for the sign vector of its diagonal. -/
theorem phaseOracle_form (D : Op n) (hdiag : ∀ x y, x ≠ y → D x y = 0)
    (hpm : ∀ x, D x x = 1 ∨ D x x = -1) :
    ∃ σ : Qubits n → ℂ, (∀ x, σ x = 1 ∨ σ x = -1) ∧ D = signOracle σ := by
  refine ⟨fun x => D x x, hpm, ?_⟩
  ext x y
  by_cases h : x = y
  · subst h
    simp [signOracle]
  · simp [signOracle, diagonal_apply_ne _ h, hdiag x y h]

/-- **Every `S_σ` is the phase oracle of `f(x) = (1 − σ_x)/2`** (item `AA`'s
`QAlgLib.Query.phaseOracle`, `|x⟩ ↦ (-1)^{f(x)}|x⟩`): the Boolean function of Liu26's
kickback. -/
theorem signOracle_eq_phaseOracle (σ : Qubits n → ℂ) (hσ : ∀ x, σ x = 1 ∨ σ x = -1) :
    signOracle σ = Query.phaseOracle (fun x => if σ x = 1 then 0 else 1) := by
  rw [signOracle, Query.phaseOracle]
  congr 1
  funext x
  rcases hσ x with h | h
  · simp [h]
  · have h1 : σ x ≠ 1 := by
      rw [h]
      norm_num
    rw [ite_eq_right h1, h]
    simp

lemma signOracle_ne_one (n : ℕ) : signOracle (fun _ : Qubits n => (-1 : ℂ)) ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp only [signOracle, diagonal_apply_eq, one_apply_eq] at h1
  norm_num at h1

/-- **The hypotheses of `SignOracle` hold in every range**: for every `n` (also `n = 0`) the sign
vector `σ ≡ -1` has values `±1` and `S_σ ≠ I`. -/
theorem signOracle_hyps (n : ℕ) :
    ∃ σ : Qubits n → ℂ, (∀ x, σ x = 1 ∨ σ x = -1) ∧ signOracle σ ≠ 1 :=
  ⟨fun _ => -1, fun _ => Or.inr rfl, signOracle_ne_one n⟩

/-- **The conclusion of `SignOracle` is not trivial**: the empty program (with any number of
ancillas) is not an exact implementation of `S_σ` for `σ ≡ -1`; at `n = 0` this `S_σ` is the
global sign `-1`, which the model counts. -/
theorem not_exactImpl_nil_sign (n m : ℕ) :
    ¬ ExactImpl ([] : Program (n + m)) (signOracle (fun _ : Qubits n => (-1 : ℂ))) := by
  rw [ExactImpl, MCGATE.cleanImpl_nil_iff]
  exact signOracle_ne_one n

/-! ## Small cases in the stated wire layout

`x` on the first `n` wires, `y` on the next `r`, the ancillas after them (`Statement.lean`). These
instances check that `oracleMap`'s `Fin.append` order and item `CTMODEL`'s wire numbering agree. -/

/-- **`U_f` for `f = id`** (`n = r = 1`) is `CNOT` with control the `x` wire `0` and target the
`y` wire `1`: an exact implementation with no T gate and no ancilla. -/
theorem hasExactImpl_boolOracle_id :
    HasExactImpl (boolOracle (n := 1) (r := 1) (fun x => x)) 0 0 := by
  refine ⟨ctCNOT 0 1, tCount_ctCNOT _ _, ?_⟩
  apply MCGATE.cleanImpl_of_ket
  intro z
  change act (progOp (ctCNOT (0 : Fin ((1 + 1) + 0)) 1)) _ = _
  rw [act_ctCNOT (by decide), act_boolOracle_ket', tensor_ket]
  congr 1
  revert z
  decide

/-- The AND function `(x₀, x₁) ↦ x₀ x₁`, one output bit. -/
def AND2 : Qubits 2 → Qubits 1 := fun x => ![x 0 * x 1]

/-- **The AND oracle is the Toffoli gate** with controls on the `x` wires `0`, `1` and target the
`y` wire `2`: an exact implementation with 7 T gates and no ancilla. -/
theorem hasExactImpl_boolOracle_and : HasExactImpl (boolOracle AND2) 7 0 := by
  refine ⟨ctToffoli 0 1 2, tCount_ctToffoli _ _ _, ?_⟩
  apply MCGATE.cleanImpl_of_ket
  intro z
  change act (progOp (ctToffoli (0 : Fin ((2 + 1) + 0)) 1 2)) _ = _
  rw [progOp_ctToffoli, MCGATE.act_ncToffoli_ket (by decide) (by decide) (by decide),
    act_boolOracle_ket', tensor_ket]
  congr 1
  revert z
  decide

/-- **The layout is checked**: the Toffoli gate with its target on the `x` wire `0` (controls on
wires `1` and `2`) is not an exact implementation of the AND oracle. -/
theorem not_exactImpl_boolOracle_and_swapped :
    ¬ ExactImpl (ctToffoli (1 : Fin ((2 + 1) + 0)) 2 0) (boolOracle AND2) := by
  intro h
  have h1 := h (ket ![1, 1, 0])
  change act (progOp (ctToffoli (1 : Fin ((2 + 1) + 0)) 2 0)) _ = _ at h1
  rw [tensor_ket, progOp_ctToffoli, MCGATE.act_ncToffoli_ket (by decide) (by decide) (by decide),
    act_boolOracle_ket', tensor_ket] at h1
  have h2 := ARITH.ket_injective h1
  revert h2
  decide

/-- **`n = 0`, `r = 1`, `f ≡ 1`**: `U_f = X` on the single `y` wire, an exact implementation with
no T gate and no ancilla. -/
theorem hasExactImpl_boolOracle_const :
    HasExactImpl (boolOracle (n := 0) (r := 1) (fun _ => ![1])) 0 0 := by
  refine ⟨ctX 0, ?_, ?_⟩
  · simp [ctX, ctZ, tCount_append, tCount_ct1, isT]
  · apply MCGATE.cleanImpl_of_ket
    intro z
    change act (progOp (ctX (0 : Fin ((0 + 1) + 0)))) _ = _
    rw [progOp_ctX, show (op1 pauliXMat : Op 1) = Gate.X.mat from rfl, AA.act_X_wire,
      act_boolOracle_ket', tensor_ket]
    congr 1
    revert z
    decide

/-- **`n = 0`, `σ ≡ -1`: one ancilla is enough** for the global sign `S_σ = -1`: `X`, `Z`, `X` on
the ancilla, no T gate. (On `0 + 0` wires the only program is the empty one, which fails,
`not_exactImpl_nil_sign`.) -/
theorem hasExactImpl_signOracle_neg_one :
    HasExactImpl (signOracle (n := 0) (fun _ => (-1 : ℂ))) 0 1 := by
  refine ⟨ctX 0 ++ ctZ 0 ++ ctX 0, ?_, ?_⟩
  · simp [ctX, ctZ, tCount_append, tCount_ct1, isT]
  · apply MCGATE.cleanImpl_of_ket
    intro z
    have hz : z = 0 := Subsingleton.elim _ _
    subst hz
    have hX : ∀ y : Qubits (0 + 1), act (progOp (ctX (0 : Fin (0 + 1)))) (ket y) =
        ket (Function.update y 0 (1 - y 0)) := by
      intro y
      rw [progOp_ctX, show (op1 pauliXMat : Op 1) = Gate.X.mat from rfl, AA.act_X_wire]
    have hZ : ∀ y : Qubits (0 + 1), act (progOp (ctZ (0 : Fin (0 + 1)))) (ket y) =
        MBU.pv Real.pi (y 0) • ket y := by
      intro y
      rw [progOp_ctZ, show (op1 (phaseMat Real.pi) : Op 1) = (Gate.phase Real.pi).mat from rfl,
        ← MBU.act_oneC, MBU.act_phase_wire]
    change act (progOp (ctX (0 : Fin (0 + 1)) ++ ctZ 0 ++ ctX 0)) _ = _
    rw [progOp_append, progOp_append, AA.act_mul_apply, AA.act_mul_apply, hX, hZ, map_smul, hX,
      act_signOracle_ket, MCGATE.tensor_smul_ket]
    have e1 : Function.update (Fin.append (0 : Qubits 0) (0 : Qubits 1)) 0
        (1 - Fin.append (0 : Qubits 0) (0 : Qubits 1) 0) 0 = 1 := by decide
    have e2 : Function.update (Function.update (Fin.append (0 : Qubits 0) (0 : Qubits 1)) 0
        (1 - Fin.append (0 : Qubits 0) (0 : Qubits 1) 0)) 0
        (1 - Function.update (Fin.append (0 : Qubits 0) (0 : Qubits 1)) 0
          (1 - Fin.append (0 : Qubits 0) (0 : Qubits 1) 0) 0) =
        Fin.append (0 : Qubits 0) (0 : Qubits 1) := by decide
    rw [e2, e1, MBU.pv, ite_eq_left rfl, CTMODEL.exp_pi']

/-! ## The bounds -/

/-- `√(2^n) = 2^{n/2}`: the bound of `SignOracle` is the sources' `O(2^{n/2})`. -/
theorem sqrt_two_pow (n : ℕ) : Real.sqrt (2 ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- **The block's printed form of (a)** (issue USYN-2): `BooleanOracle` gives at most
`c (√(r 2^n) + r + n)` T gates and ancillas. -/
theorem booleanOracle_blockForm (h : BooleanOracle) :
    ∃ c : ℝ, ∀ (n r : ℕ), 1 ≤ r → ∀ f : Qubits n → Qubits r,
      ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ c * (Real.sqrt ((r : ℝ) * 2 ^ n) + r + n) ∧
        (m : ℝ) ≤ c * (Real.sqrt ((r : ℝ) * 2 ^ n) + r + n) ∧ HasExactImpl (boolOracle f) ℓ m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨max c 0, fun n r hr f => ?_⟩
  obtain ⟨ℓ, m, hℓ, hm, hE⟩ := hc n r hr f
  have hs : 0 ≤ Real.sqrt ((r : ℝ) * 2 ^ n) := Real.sqrt_nonneg _
  have key : c * Real.sqrt ((r : ℝ) * 2 ^ n) ≤
      max c 0 * (Real.sqrt ((r : ℝ) * 2 ^ n) + r + n) :=
    calc c * Real.sqrt ((r : ℝ) * 2 ^ n) ≤ max c 0 * Real.sqrt ((r : ℝ) * 2 ^ n) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs
      _ ≤ max c 0 * (Real.sqrt ((r : ℝ) * 2 ^ n) + r + n) :=
          mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r),
            (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (le_max_right _ _)
  exact ⟨ℓ, m, hℓ.trans key, hm.trans key, hE⟩

/-- **The block's printed form of (b)**: `SignOracle` gives at most `c (2^{n/2} + n)` T gates and
ancillas. -/
theorem signOracle_blockForm (h : SignOracle) :
    ∃ c : ℝ, ∀ (n : ℕ) (σ : Qubits n → ℂ), (∀ x, σ x = 1 ∨ σ x = -1) →
      ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ c * ((2 : ℝ) ^ ((n : ℝ) / 2) + n) ∧
        (m : ℝ) ≤ c * ((2 : ℝ) ^ ((n : ℝ) / 2) + n) ∧ HasExactImpl (signOracle σ) ℓ m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨max c 0, fun n σ hσ => ?_⟩
  obtain ⟨ℓ, m, hℓ, hm, hE⟩ := hc n σ hσ
  rw [sqrt_two_pow] at hℓ hm
  have hs : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have key : c * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ max c 0 * ((2 : ℝ) ^ ((n : ℝ) / 2) + n) :=
    calc c * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ max c 0 * (2 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs
      _ ≤ max c 0 * ((2 : ℝ) ^ ((n : ℝ) / 2) + n) :=
          mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
            (le_max_right _ _)
  exact ⟨ℓ, m, hℓ.trans key, hm.trans key, hE⟩

end

end QAlgLib.BOOLORCL
