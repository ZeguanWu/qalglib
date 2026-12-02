import QCertBench.SSOORACLE.Statement
import QCertBench.AA.Reflect0

/-!
# SSOORACLE: all hypotheses of `ControlledSelect` can hold together (Sanity)

* `oracle_hyps`: for every `n`, `p`, `d`, with the code whose only valid label is `0`, the matrix `A = 0`, the
  identity as value and position oracle (positions `f(j, l) = l`) and `U_b = 1`, `b = |0⟩`, the oracle
  hypotheses hold.
* `arith_hyps`: at `s = 1` with the same code, one `X` on the target wire is a circuit `M_x` and `M_y` with
  `C_M = 1`: every stored value of `A(1)` is `0`, `gX 0 = gY 0 = 0` and `√(1 − 0) = 1`, so `R = X`.
* `hyps`: all hypotheses of `ControlledSelect` together, for every `n`, `p`, `w` with `d = 1`.

The witness is at `s = 1` only; it shows that the statement is not vacuous (the deviation recorded in
`ITEM.md`: the statement was frozen before this part of the Sanity was written).
-/

namespace QCertBench.SSOORACLE.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.SSOORACLE
open QCertBench.SSOLCU (gX)

noncomputable section

/-- The code whose only valid label is `0`, with value `0`. -/
def zeroCode (p : ℕ) : Sparse.ValueCode p where
  dec := fun _ => 0
  Valid := fun z => z = 0
  zero := 0
  valid_zero := rfl
  dec_zero := rfl
  inj := fun c c' hc hc' _ => hc.trans hc'.symm
  conj_closed := fun c hc => ⟨c, hc, by simp⟩

theorem oracle_hyps (n p d : ℕ) :
    IsValXor (zeroCode p) (0 : Op n) (1 : Op (n + n + p)) ∧
      Sparse.IsPositionOracle (s := d) (0 : Op n) (fun _ l => l) (1 : Op (n + n)) ∧
      SSOLCU.IsU (1 : Op n) ∧ act (1 : Op n) (ket 0) = ket 0 := by
  refine ⟨⟨one_mem _, fun _ _ => 0, fun _ _ => ⟨rfl, by simp [zeroCode]⟩, fun j i z => ?_⟩,
    ⟨one_mem _, fun j l _ => by rw [act_one]; rfl, fun j => ⟨0, Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd rfl h⟩⟩, one_mem _, by rw [act_one]; rfl⟩
  rw [act_one]
  simp

/-! ## The arithmetic step at `s = 1` -/

/-- `Function.update` at a wire of the right block of `Fin.append` changes that block. -/
lemma update_append_right {α : Type*} {m k : ℕ} (x : Fin m → α) (y : Fin k → α) (i : Fin k) (v : α) :
    Function.update (Fin.append x y) (Fin.natAdd m i) v = Fin.append x (Function.update y i v) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · rw [Fin.append_left, Function.update_of_ne, Fin.append_left]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · rw [Fin.append_right]
    by_cases h : a = i
    · subst h
      rw [Function.update_self, Function.update_self]
    · have hne : Fin.natAdd m a ≠ Fin.natAdd m i := fun h' => h (Fin.ext (by
        have := congrArg Fin.val h'
        simp only [Fin.val_natAdd] at this
        omega))
      rw [Function.update_of_ne hne, Function.update_of_ne h, Fin.append_right]

/-- `Function.update` at a wire of the left block of `Fin.append` changes that block. -/
lemma update_append_left {α : Type*} {m k : ℕ} (x : Fin m → α) (y : Fin k → α) (i : Fin m) (v : α) :
    Function.update (Fin.append x y) (Fin.castAdd k i) v = Fin.append (Function.update x i v) y := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · rw [Fin.append_left]
    by_cases h : a = i
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h' => h (Fin.castAdd_inj.mp h')), Function.update_of_ne h,
        Fin.append_left]
  · rw [Fin.append_right, Function.update_of_ne, Fin.append_right]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega

/-- The target wire of `M`: wire `2 + p`, after `|β⟩|τ⟩|z⟩`. -/
def tgt (p w : ℕ) : Fin (((1 + 1 + p) + 1) + w) :=
  Fin.castAdd w (Fin.natAdd (1 + 1 + p) 0)

/-- One `X` on the target wire. -/
def xTarget (p w : ℕ) : Circuit Gate (((1 + 1 + p) + 1) + w) :=
  [⟨Gate.X, AA.wire (tgt p w)⟩]

lemma act_xTarget {p w : ℕ} (a : Qubits (1 + 1 + p)) (u : Fin 2) :
    act (Circuit.eval MCGATE.gateI (xTarget p w)) (tensor (tensor (ket a) (ket ![u])) (ket 0)) =
      tensor (tensor (ket a) (act (op1 pauliXMat) (ket ![u]))) (ket 0) := by
  have hX : act (op1 pauliXMat) (ket ![u]) = ket ![1 - u] := AA.act_X_ket ![u]
  rw [hX, tensor_ket, tensor_ket, tensor_ket, tensor_ket]
  show act (1 * embed (AA.wire (tgt p w)) Gate.X.mat) _ = _
  rw [one_mul, AA.act_X_wire, tgt, update_append_left, update_append_right]
  simp only [Fin.append_left, Fin.append_right]
  congr 3
  funext q
  fin_cases q
  rfl

lemma entryS_one_zero (β τ : Fin 2) : entryS 1 β τ 0 = 0 := by
  unfold entryS
  split_ifs <;> simp

lemma csqrt_zero : SSOLCU.csqrt 0 = 0 := by
  unfold SSOLCU.csqrt
  exact Complex.zero_cpow (by norm_num)

lemma pauliX_mem : pauliXMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliXMat_conjTranspose, pauliXMat_mul_self]

lemma isArith_xTarget (p w : ℕ) (g : ℂ → ℂ) (hg : g 0 = 0) :
    IsArith (zeroCode p) 1 g 1 (xTarget p w) := by
  refine ⟨?_, by rw [xTarget]; rfl, fun β τ z _ => ⟨pauliXMat, pauliX_mem, ?_, ?_, fun u => act_xTarget _ u⟩⟩
  · intro i hi
    rw [xTarget, List.mem_singleton] at hi
    subst hi
    show 1 ≤ 2
    omega
  · show pauliXMat 0 0 = g (entryS 1 β τ 0)
    rw [entryS_one_zero, hg]
    rfl
  · show pauliXMat 1 0 = _
    rw [show (zeroCode p).dec z = 0 from rfl, entryS_one_zero, norm_zero, sub_zero, Real.sqrt_one]
    rfl

theorem arith_hyps (p w : ℕ) :
    IsArith (zeroCode p) 1 gX 1 (xTarget p w) ∧ IsArith (zeroCode p) 1 gY 1 (xTarget p w) :=
  ⟨isArith_xTarget p w gX (by rw [gX, csqrt_zero, star_zero]),
    isArith_xTarget p w gY (by rw [gY, star_zero, csqrt_zero])⟩

/-- **All hypotheses of `ControlledSelect` hold together**: for every `n`, `p`, `w`, with `d = 1`, `s = 1`,
`C_M = 1`, `M_x = M_y = ` one `X` on the target, `A = 0`, the identity oracles and `b = |0⟩`. -/
theorem hyps (n p w : ℕ) :
    1 ≤ 1 ∧ 1 ≤ 2 ^ n ∧ IsArith (zeroCode p) 1 gX 1 (xTarget p w) ∧
      IsArith (zeroCode p) 1 gY 1 (xTarget p w) ∧
      (0 : Op n).IsHermitian ∧ IsValXor (zeroCode p) (0 : Op n) ((fun i => (1 : Op (size n p i))) .val) ∧
      Sparse.IsPositionOracle (s := 1) (0 : Op n) (fun _ l => l) ((fun i => (1 : Op (size n p i))) .pos) ∧
      SSOLCU.IsU ((fun i => (1 : Op (size n p i))) .ub) ∧
      act ((fun i => (1 : Op (size n p i))) .ub) (ket 0) = ket 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := oracle_hyps n p 1
  exact ⟨le_rfl, Nat.one_le_two_pow, (arith_hyps p w).1, (arith_hyps p w).2, isHermitian_zero, h1, h2, h3,
    h4⟩

end

end QCertBench.SSOORACLE.Sanity
