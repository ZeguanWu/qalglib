import QCertBench.MODEXP.Main

/-!
# MODEXP: sanity checks of the statement

* **The hypotheses hold together.** For every `n ≥ 2` and every `m`, the hypotheses of `ModExp`
  hold (`modexp_hyps`, with `N = 2` and `a = b = 1`); for `n = 4`, `N = 15`, `a = 7`, `b = 13`
  (`shor_example`). `n ≥ 2` is what `2 ≤ N < 2^n` forces.
* **A numerical test of the transcription.** `simulate` runs a network of NOT, CNOT and Toffoli
  gates on a basis label classically; `#eval`s below run Eq. (11) and Fig. 6 for `N = 15`, `a = 7`.
  It is a test, not a part of any proof.
* **The gate counts** of `ExactSize` on small cases, by evaluation.

These three were written before the freeze. Written after the proof:
* **The inverse cannot be dropped** (`inverse_needed`): if a stage returns the second register to
  `|0⟩` on `|1; 1, 0⟩`, then `a b ≡ 1` modulo `N`; so for `a = 2`, `N = 4` no `b` works
  (`no_inverse_two_four`).
* **`N ≥ 2` cannot be dropped** (`two_le_needed`): for `N = 1` and `m = 0` the output is `1`, and
  `a^0 mod 1 = 0`.
* **Issue ARITH-9** (`printed_load_too_large`): `2^3 · 7` does not fit in four qubits.
* **Worked example**: `7^3 mod 15 = 13` from the theorem (`example_seven_cubed`).
-/

namespace QCertBench.MODEXP

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.ADDERS

/-! ## The hypotheses hold together -/

/-- The label of the value `v < 2^n`, first wire most significant. -/
def labelOf (n v : ℕ) : Qubits n := fun i => digits n v i.rev

/-- For every `n ≥ 2` there is a modulus `N ≥ 2` of `n` qubits, and `a = b = 1` is an inverse pair
modulo it. -/
theorem modexp_hyps (n : ℕ) (hn : 2 ≤ n) :
    ∃ (N : Qubits n) (a b : ℕ), 2 ≤ toNat N ∧ a * b ≡ 1 [MOD toNat N] := by
  obtain ⟨N, _, hN⟩ := toNat_bijOn.surjOn (show 2 ∈ Set.Iio (2 ^ n) from by
    show 2 < 2 ^ n
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn)
  exact ⟨N, 1, 1, by rw [hN], Nat.ModEq.refl _⟩

/-- Shor's example: `N = 15`, `a = 7`, `b = 13`. -/
theorem shor_example : 2 ≤ toNat (labelOf 4 15) ∧ 7 * 13 ≡ 1 [MOD toNat (labelOf 4 15)] := by
  decide

/-! ## A classical simulator, for testing the networks -/

/-- One instruction on a basis label, as an array of bits. -/
def simInstr {M : ℕ} (y : Array ℕ) (i : Instr Gate M) : Array ℕ :=
  if h : i.arity = 1 then
    let t : ℕ := i.wires ⟨0, by omega⟩
    y.setIfInBounds t (1 - y[t]!)
  else if h : i.arity = 2 then
    let s : ℕ := i.wires ⟨0, by omega⟩
    let t : ℕ := i.wires ⟨1, by omega⟩
    y.setIfInBounds t ((y[t]! + y[s]!) % 2)
  else if h : i.arity = 3 then
    let a : ℕ := i.wires ⟨0, by omega⟩
    let b : ℕ := i.wires ⟨1, by omega⟩
    let t : ℕ := i.wires ⟨2, by omega⟩
    y.setIfInBounds t ((y[t]! + y[a]! * y[b]!) % 2)
  else y

/-- A network on a basis label. -/
def simulate {M : ℕ} (C : Circuit Gate M) (y : Qubits M) : Array ℕ :=
  C.foldl simInstr ((List.finRange M).map fun i => ((y i : Fin 2) : ℕ)).toArray

/-- The values of the registers `x, r, s, T, W, t, c` in a label given as an array. -/
def registers (m n : ℕ) (y : Array ℕ) : List ℕ :=
  let val (from_ len : ℕ) : ℕ :=
    (List.range len).foldl (fun acc j => 2 * acc + y[from_ + j]!) 0
  [val 0 m, val m n, val (m + n) (n + 1), val (m + 2 * n + 1) n, val (m + 3 * n + 1) n,
    val (m + 4 * n + 1) 1, val (m + 4 * n + 2) n]

/- `|c; x, 0⟩ ↦ |c; 7 x mod 15, 0⟩` for `c = 1` and `|c; x, x⟩` for `c = 0`: expected outputs
`[1, 3, 6, 0, 15, 0, 0]` and `[0, 3, 3, 0, 15, 0, 0]`. -/
#eval registers 1 4 (simulate (ctrlMult 4 (labelOf 4 15) 7)
  (label (labelOf 1 1) (labelOf 4 3) 0 0 (labelOf 4 15) 0 0))
#eval registers 1 4 (simulate (ctrlMult 4 (labelOf 4 15) 7)
  (label (labelOf 1 0) (labelOf 4 3) 0 0 (labelOf 4 15) 0 0))

/- One stage: `|1; 4, 0⟩ ↦ |1; 13, 0⟩` (`7 · 4 = 28 ≡ 13`), `|0; 4, 0⟩ ↦ |0; 4, 0⟩`. -/
#eval registers 1 4 (simulate (stage 4 (labelOf 4 15) 7 13)
  (label (labelOf 1 1) (labelOf 4 4) 0 0 (labelOf 4 15) 0 0))
#eval registers 1 4 (simulate (stage 4 (labelOf 4 15) 7 13)
  (label (labelOf 1 0) (labelOf 4 4) 0 0 (labelOf 4 15) 0 0))

/- Fig. 6 for `7^x mod 15`, `x = 0, 1, 2, 3`: the second entries are `1, 7, 4, 13`. -/
#eval (List.range 4).map fun x => registers 2 4 (simulate (modExp 4 2 (labelOf 4 15) 7 13)
  (label (labelOf 2 x) (labelOf 4 1) 0 0 (labelOf 4 15) 0 0))

/- The block's map from `|x⟩|0⟩`, every other register `0` before and after. -/
#eval (List.range 4).map fun x => registers 2 4 (simulate (modExpZero 4 2 (labelOf 4 15) 7 13)
  (label (labelOf 2 x) 0 0 0 0 0 0))

/-! ## Gate counts on small cases -/

/- `ExactSize` for the multiplier, by evaluating both sides. -/
#eval [(Circuit.size (ctrlMult 4 (labelOf 4 15) 7), multSize (labelOf 4 15) 7),
  (Circuit.size (ctrlMult 3 (labelOf 3 5) 2), multSize (labelOf 3 5) 2),
  (Circuit.size (stage 4 (labelOf 4 15) 7 13),
    multSize (labelOf 4 15) 7 + 3 * 4 + multSize (labelOf 4 15) 13)]

/-! ## After the proof: the hypotheses cannot be dropped -/

section AfterProof

open QCertBench.AA QCertBench.UNCOMPUTE Matrix

noncomputable section

lemma ket_inj {k : ℕ} {y z : Qubits k} (h : ket y = ket z) : y = z := by
  have := congrArg (fun φ => φ y) h
  by_contra hne
  simp [ket_apply, hne] at this

/-- If the reversed network maps `ket y` to `ket z`, the network maps `ket z` to `ket y`. -/
lemma act_of_act_reversed {M : ℕ} {C : Circuit Gate M} {y z : Qubits M}
    (h : act (Circuit.eval (fun _ s => s.mat) (reversed C)) (ket y) = ket z) :
    act (Circuit.eval (fun _ s => s.mat) C) (ket z) = ket y := by
  have hU : Circuit.eval (fun _ s => s.mat) (reversed C) ∈ unitaryGroup (Qubits M) ℂ :=
    Circuit.eval_mem_unitaryGroup _ (fun k g => (gates_unitary k g).1) _
  have h2 := act_conjTranspose_act hU (ket y)
  rw [h] at h2
  rw [reversed, Circuit.eval_inverse _ _ (fun k s => (gates_unitary k s).2),
    conjTranspose_conjTranspose] at h2
  exact h2

/-- **The inverse cannot be dropped.** If one stage with the multipliers `a` and `b` maps
`|1; 1, 0, 0, N, 0, 0⟩` to a label with the second register back at `|0⟩`, then `a b ≡ 1` modulo
`N`, so `a` and `N` are coprime. -/
theorem inverse_needed (n : ℕ) (N : Qubits n) (hN : 2 ≤ toNat N) (a b : ℕ) (v r : Qubits n)
    (hv : toNat v = 1)
    (h : act (Circuit.eval (fun _ g => g.mat) (stage n N a b))
        (ket (label (![1] : Qubits 1) v 0 0 N 0 0)) =
      ket (label (![1] : Qubits 1) r 0 0 N 0 0)) :
    a * b ≡ 1 [MOD toNat N] := by
  have hd := mult_distinct 1 n 0
  have hP0 : 0 < toNat N := by omega
  have hc : label (![1] : Qubits 1) v 0 0 N 0 0 (xW 1 n 0) = 1 := by simp
  have hc' : label (![1] : Qubits 1) r 0 0 N 0 0 (xW 1 n 0) = 1 := by simp
  have hPv : regVal (label (![1] : Qubits 1) v 0 0 N 0 0 ∘ rW 1 n) = 1 := by
    rw [regVal_rev v (rW 1 n) _ (by simp), hv]
  obtain ⟨y1, e1, o1, v1⟩ := act_ctrlMultOn hd N hP0 a (label (![1] : Qubits 1) v 0 0 N 0 0)
    (atRest_label _ _ _ _) (fun j => by simp)
  rw [hc, ite_eq_left rfl, hPv, mul_one] at v1
  obtain ⟨y2, e2, o2, p2, q2⟩ := act_swapOn hd.injX (hd.mod.dA.injB.comp (Fin.castSucc_injective n))
    (fun i j => hd.XY i j.castSucc) y1
  have hstage := h
  rw [stage, stageOn, act_append_ket, act_append_ket, e1, e2] at hstage
  have hB := act_of_act_reversed hstage
  obtain ⟨y3, e3, o3, v3⟩ := act_ctrlMultOn hd N hP0 b (label (![1] : Qubits 1) r 0 0 N 0 0)
    (atRest_label _ _ _ _) (fun j => by simp)
  rw [e3] at hB
  have hy3 := ket_inj hB
  subst hy3
  rw [hc', ite_eq_left rfl] at v3
  have hlt : a % toNat N < 2 ^ n := (Nat.mod_lt _ hP0).trans (toNat_lt N)
  have ht1 : y1 (sW 1 n (Fin.last n)) = 0 :=
    lt_of_regVal_lt_top (f := y1 ∘ sW 1 n) (by rw [v1]; exact hlt)
  -- the input of the multiplier by `b` is the swapped register
  have hP3 : y3 ∘ rW 1 n = label (![1] : Qubits 1) r 0 0 N 0 0 ∘ rW 1 n :=
    funext fun i => o3 _ fun j => (hd.XY i j).symm
  have hP2 : regVal (y3 ∘ rW 1 n) = a % toNat N := by
    have h1 := regVal_castSucc (y1 ∘ sW 1 n)
    rw [v1, Function.comp_apply, ht1] at h1
    have h2 : y3 ∘ rW 1 n = (y1 ∘ sW 1 n) ∘ Fin.castSucc := funext p2
    rw [h2, h1]
    simp
  have hQ : regVal (y3 ∘ sW 1 n) = 1 := by
    have htop : y3 (sW 1 n (Fin.last n)) = 0 := by
      rw [o2 _ (fun j => hd.XY j _) fun j => hd.mod.dA.injB.ne (Fin.castSucc_lt_last j).ne, ht1]
    have h1 := regVal_castSucc (y3 ∘ sW 1 n)
    rw [Function.comp_apply, htop] at h1
    have h2 : (y3 ∘ sW 1 n) ∘ Fin.castSucc = label (![1] : Qubits 1) v 0 0 N 0 0 ∘ rW 1 n := by
      funext j
      exact (q2 j).trans (o1 _ fun i => (hd.XY j i).symm)
    rw [h1, h2, hPv]
    simp
  rw [hP3] at hP2
  rw [hQ, hP2] at v3
  -- `1 = b (a mod N) mod N`
  have h1 : b * (a % toNat N) ≡ b * a [MOD toNat N] := (Nat.mod_modEq _ _).mul_left b
  have h2 : (b * a) % toNat N = 1 % toNat N := by
    rw [← show b * (a % toNat N) % toNat N = b * a % toNat N from h1, ← v3,
      Nat.mod_eq_of_lt (by omega)]
  show a * b % toNat N = 1 % toNat N
  rw [Nat.mul_comm, h2]

/-- For `a = 2` and `N = 4`, no `b` lets a stage return its second register to `|0⟩`: `2` has no
inverse modulo `4`. -/
theorem no_inverse_two_four (b : ℕ) (v r : Qubits 3) (hv : toNat v = 1) :
    act (Circuit.eval (fun _ g => g.mat) (stage 3 (labelOf 3 4) 2 b))
        (ket (label (![1] : Qubits 1) v 0 0 (labelOf 3 4) 0 0)) ≠
      ket (label (![1] : Qubits 1) r 0 0 (labelOf 3 4) 0 0) := by
  intro h
  have h4 : toNat (labelOf 3 4) = 4 := by decide
  have := inverse_needed 3 (labelOf 3 4) (by rw [h4]; norm_num) 2 b v r hv h
  rw [h4] at this
  have h2 : 2 * b % 4 = 1 % 4 := this
  omega

/-- **`N ≥ 2` cannot be dropped.** For `N = 1` and `m = 0` the network has no gate, so the output
register holds `1`, while `a^0 mod 1 = 0`. -/
theorem two_le_needed (a b : ℕ) : ¬ ∃ r : Qubits 1,
    toNat r = a ^ toNat (0 : Qubits 0) % toNat (![1] : Qubits 1) ∧
      act (Circuit.eval (fun _ g => g.mat) (modExp 1 0 ![1] a b))
          (ket (label (0 : Qubits 0) ![1] 0 0 ![1] 0 0)) =
        ket (label (0 : Qubits 0) r 0 0 ![1] 0 0) := by
  rintro ⟨r, hr, e⟩
  have hnil : modExp 1 0 ![1] a b = [] := rfl
  rw [hnil, Circuit.eval_nil, act_one] at e
  have hy := ket_inj e
  have h0 := congrFun hy (rW 0 1 0)
  rw [label_r, label_r] at h0
  have hr0 : toNat r = 0 := by
    rw [hr]
    have : toNat (![1] : Qubits 1) = 1 := by decide
    rw [this, Nat.mod_one]
  have hr1 : toNat r = 1 := by
    have : r = ![1] := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact h0.symm
    rw [this]
    decide
  omega

/-- **Issue ARITH-9.** VBE §III C loads "`2^i a`". For `n = 4`, `N = 15`, `a = 7`, `i = 3` this does
not fit in the register; `2^i a mod N` does, as §IV says, and it meets the adder's precondition. -/
theorem printed_load_too_large : 2 ^ 4 ≤ 2 ^ 3 * 7 ∧ 2 ^ 3 * 7 % 15 = 11 ∧ 11 < 15 := by
  norm_num

/-- **Worked example**: `7^3 mod 15 = 13`, on four qubits with a two-qubit exponent. -/
theorem example_seven_cubed : ∃ r : Qubits 4, toNat r = 13 ∧
    act (Circuit.eval (fun _ g => g.mat) (modExp 4 2 (labelOf 4 15) 7 13))
        (ket (label (labelOf 2 3) (labelOf 4 1) 0 0 (labelOf 4 15) 0 0)) =
      ket (label (labelOf 2 3) r 0 0 (labelOf 4 15) 0 0) := by
  obtain ⟨r, hr, e⟩ := mod_exp 4 2 (labelOf 4 15) 7 13 (by decide) (by decide) (labelOf 2 3)
    (labelOf 4 1) (by decide)
  refine ⟨r, ?_, e⟩
  rw [hr]
  decide

end

end AfterProof

end QCertBench.MODEXP
