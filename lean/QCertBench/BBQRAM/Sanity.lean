import QCertBench.BBQRAM.Statement

/-!
# BBQRAM: sanity checks

Written before the freeze, from the definitions alone (no proof module is imported). The runs on
basis labels are computed by `decide +kernel`.

* **`n = 1` (`N = 2`), one call on a superposed address.** With cells `D_0 = 0` and `D_1 = 1`,
  the bucket brigade takes `(|0⟩ + |1⟩)/√2 ⊗ |wait⟩ ⊗ |0⟩` to `(|0⟩|wait⟩|0⟩ + |1⟩|wait⟩|1⟩)/√2`
  (`call_superposed`), an entangled state, so it is not the input (`call_changes`). The run on each
  branch is `run_addr0`, `run_addr1`; after the load, the root switch holds the address bit and
  the address qubit holds `|f⟩` (`load_addr1`).
* **Eq. (1) is not trivial**: the empty program fails its basis form (`empty_fails`).
* **The hypothesis of `Entangle` holds** for that superposed state, which is not zero, with `S` the
  two addresses (`entangle_hyp`, `input_ne_zero`).
* **Fig. 2**: the address `010` is the third cell, `toNat 010 = 2` (`fig2_cell`), so the cell index
  reads the first address bit as the most significant.
* **Counts**: at `n = 1` the bucket brigade activates the one switch (`bb_active_one`); at `n = 2`
  (`N = 4`) the conventional qRAM activates all 3 (`fan_active_two`).

`decide +kernel` cannot evaluate a bucket-brigade run at `n ≥ 2`: the decidable equality of
`Node n = Σ k, Qubits k` matches an equality proof of two bit functions, which reduces only when
they are definitionally equal, and functions built by different routes are not. The general
claims (`ActiveSwitches`, `Routing`) cover those sizes.
-/

namespace QCertBench.BBQRAM.Sanity

open QCertBench.BBQRAM
open QCertBench.CIRCUIT (Qubits toNat)

/-! ## Lemmas on basis states and permutation matrices (local to this file) -/

variable {n w : ℕ}

lemma cket_apply (c x : Config n w) : cket c x = if x = c then 1 else 0 := by
  simp [cket]

lemma cact_apply (U : COp n w) (φ : Space n w) (x : Config n w) :
    cact U φ x = ∑ y, U x y * φ y := by
  rw [cact, Matrix.toEuclideanCLM_toLp]
  rfl

lemma permOp_mul (g h : Config n w → Config n w) : permOp g * permOp h = permOp (g ∘ h) := by
  ext x y
  simp [permOp, Matrix.mul_apply, mul_ite, Finset.sum_ite_eq']

lemma progOp_eq (f : Fin 2) (D : ℕ → Qubits w) (P : List Step) :
    progOp (n := n) f D P = permOp (run f D P) := by
  induction P with
  | nil =>
    ext x y
    by_cases h : x = y <;> simp [progOp, run, permOp, Matrix.one_apply, h]
  | cons s P ih =>
    rw [progOp, ih, permOp_mul]
    rfl

lemma cact_permOp_cket (g : Config n w → Config n w) (c : Config n w) :
    cact (permOp g) (cket c) = cket (g c) := by
  ext x
  rw [cact_apply, cket_apply]
  simp [permOp, cket_apply, mul_ite, Finset.sum_ite_eq']

lemma cket_ne {c c' : Config n w} (h : c ≠ c') : cket c ≠ cket c' := by
  intro hc
  have := congrArg (fun φ : Space n w => φ c) hc
  simp [cket_apply, h] at this

/-! ## `n = 1`: one call on a superposed address -/

/-- Two cells of one bit: `D_0 = 0`, `D_1 = 1`. -/
def D2 : ℕ → Qubits 1 := fun j => if j = 1 then ![1] else ![0]

/-- Address `0`, switches waiting, data `0`. -/
def c00 : Config 1 1 := ⟨![0], allWait, ![0]⟩
/-- Address `1`, switches waiting, data `0`. -/
def c10 : Config 1 1 := ⟨![1], allWait, ![0]⟩
/-- Address `1`, switches waiting, data `1`. -/
def c11 : Config 1 1 := ⟨![1], allWait, ![1]⟩

lemma run_addr0 : run 0 D2 (bbProgram 1) c00 = c00 := by
  decide +kernel

lemma run_addr1 : run 0 D2 (bbProgram 1) c10 = c11 := by
  decide +kernel

/-- After `load 0` on the address `1`: the root holds `right` and the address qubit holds
`|f⟩ = |0⟩`. -/
lemma load_addr1 : (Step.load 0).fn 0 D2 c10 = ⟨![0], fun _ => Trit.right, ![0]⟩ := by
  decide +kernel

lemma c00_ne_c10 : c00 ≠ c10 := by decide +kernel
lemma c00_ne_c11 : c00 ≠ c11 := by decide +kernel
lemma c10_ne_c11 : c10 ≠ c11 := by decide +kernel

/-- `1/√2`. -/
noncomputable def s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma s_ne_zero : s ≠ 0 := by
  simp [s]

/-- The input `(|0⟩ + |1⟩)/√2 ⊗ |wait⟩ ⊗ |0⟩`. -/
noncomputable def input : Space 1 1 :=
  s • (cket c00 + cket c10)

lemma call_superposed :
    cact (progOp 0 D2 (bbProgram 1)) input = s • (cket c00 + cket c11) := by
  rw [input, progOp_eq, map_smul, map_add, cact_permOp_cket, cact_permOp_cket, run_addr0,
    run_addr1]

lemma call_changes : cact (progOp 0 D2 (bbProgram 1)) input ≠ input := by
  rw [call_superposed, input]
  intro h
  have := congrArg (fun φ : Space 1 1 => φ c11) h
  simp [cket_apply, c00_ne_c11.symm, c10_ne_c11.symm, s_ne_zero] at this

lemma input_ne_zero : input c00 ≠ 0 := by
  simp [input, cket_apply, c00_ne_c10, s_ne_zero]

/-- The empty program does not satisfy Eq. (1): `D_1 = 1` is not read. -/
lemma empty_fails :
    cact (progOp (n := 1) 0 D2 []) (cket c10) ≠
      cket ⟨![1], allWait, ![0] + D2 (toNat (![1] : Qubits 1))⟩ := by
  rw [progOp_eq, cact_permOp_cket]
  exact cket_ne (by decide +kernel)

lemma entangle_hyp :
    ∀ c, input c ≠ 0 → c.tree = allWait ∧ c.addr ∈ (Finset.univ : Finset (Qubits 1)) := by
  intro c hc
  refine ⟨?_, Finset.mem_univ _⟩
  by_contra ht
  apply hc
  have h0 : c ≠ c00 := fun h => ht (by rw [h]; rfl)
  have h1 : c ≠ c10 := fun h => ht (by rw [h]; rfl)
  simp [input, cket_apply, h0, h1]

/-! ## Fig. 2: the address `010` -/

lemma fig2_cell : toNat (![0, 1, 0] : Qubits 3) = 2 := by
  decide +kernel

/-! ## Counts -/

lemma bb_active_one :
    (active 0 D2 (bbProgram 1) c10).card = 1 := by
  decide +kernel

lemma fan_active_two :
    (active (n := 2) 0 (fun _ => (![0] : Qubits 1)) (fanProgram 2) ⟨![0, 1], allWait, ![0]⟩).card
      = 3 := by
  decide +kernel

end QCertBench.BBQRAM.Sanity
