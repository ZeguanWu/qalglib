import QCertBench.HADAMARDTEST.Tests
import QCertBench.CIRCUIT.Circuits

/-!
# HADAMARDTEST: the swap of two registers and the SWAP test

Proofs of `RegSwap` and `SwapTest` of `QCertBench.HADAMARDTEST.Statement`.
* A `SWAP` gate on two wires is the permutation matrix that exchanges those two bits of every
  label (`embed_swapMat`). Permutation matrices multiply by composing the relabellings
  (`permOp_mul`), so the circuit of `n` SWAP gates is the permutation matrix of the composite wire
  map (`eval_map_swaps`). Since the indices are distinct, that map exchanges wire `i` with wire
  `n + i` for every `i` (`wireMap_apply`), which is the swap `|u⟩|v⟩ ↦ |v⟩|u⟩`.
* The SWAP test is `RealTest` with `U = regSwap n`, and
  `⟨φ ⊗ ψ, ψ ⊗ φ⟩ = ⟨φ, ψ⟩⟨ψ, φ⟩ = |⟨φ, ψ⟩|²` (Lin Lin's "direct calculation" of (3.7)).
-/

namespace QCertBench.HADAMARDTEST

open QCertBench.CIRCUIT QCertBench.KICKBACK Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {N n : ℕ}

/-! ## Permutation matrices -/

/-- The permutation matrix of a relabelling `f`: entry `(x, y)` is `1` when `y = f x`, so that
`(permOp f) v = v ∘ f`. -/
def permOp (f : Qubits N → Qubits N) : Op N :=
  Matrix.of fun x y => if y = f x then 1 else 0

lemma act_permOp (f : Qubits N → Qubits N) (v : State N) (x : Qubits N) :
    act (permOp f) v x = v (f x) := by
  rw [act_apply]
  simp [permOp]

lemma permOp_mul (f g : Qubits N → Qubits N) : permOp f * permOp g = permOp (g ∘ f) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp [permOp]
  · intro z _ hz
    simp [permOp, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma permOp_id : permOp (fun x : Qubits N => x) = 1 := by
  ext x y
  simp [permOp, Matrix.one_apply, eq_comm]

/-- A `SWAP` gate on the wires `w 0` and `w 1` exchanges those two bits of every label. -/
lemma embed_swapMat (w : Fin 2 ↪ Fin N) :
    embed w swapMat = permOp fun x => x ∘ Equiv.swap (w 0) (w 1) := by
  have hw01 : w 0 ≠ w 1 := fun e => absurd (w.injective e) (by decide)
  have hoff : ∀ j, j ≠ w 0 → j ≠ w 1 → ∀ i, w i ≠ j := by
    intro j h0 h1 i
    fin_cases i
    · exact fun e => h0 e.symm
    · exact fun e => h1 e.symm
  ext x y
  rw [embed_apply, swapMat_apply, permOp, of_apply]
  by_cases hy : y = x ∘ Equiv.swap (w 0) (w 1)
  · subst hy
    have hA : Agree w x (x ∘ Equiv.swap (w 0) (w 1)) := by
      intro j hj
      have h0 : j ≠ w 0 := fun e => hj 0 e.symm
      have h1 : j ≠ w 1 := fun e => hj 1 e.symm
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
    have hx : x ∘ w = swapLabel ((x ∘ Equiv.swap (w 0) (w 1)) ∘ w) := by
      funext i
      fin_cases i <;> simp [swapLabel]
    rw [ite_eq_left hA, ite_eq_left hx, ite_eq_left rfl]
  · rw [ite_eq_right hy]
    split_ifs with hA hx
    · exfalso
      apply hy
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      simp only [Function.comp_apply, swapLabel] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      funext j
      by_cases hj0 : j = w 0
      · subst hj0
        rw [Function.comp_apply, Equiv.swap_apply_left, h1]
      · by_cases hj1 : j = w 1
        · subst hj1
          rw [Function.comp_apply, Equiv.swap_apply_right, h0]
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          exact (hA j (hoff j hj0 hj1)).symm
    · rfl
    · rfl

/-! ## The circuit of SWAP gates -/

/-- The wire map of the SWAP gates on the wires `i`, `n + i` for the indices `i` of `l`, the first
index of `l` acting first: a label `x` becomes `x ∘ wireMap l`. -/
def wireMap : List (Fin n) → Fin (n + n) → Fin (n + n)
  | [] => id
  | i :: l => wireMap l ∘ Equiv.swap (Fin.castAdd n i) (Fin.natAdd n i)

lemma eval_map_swaps (l : List (Fin n)) :
    Circuit.eval (fun _ g => g.mat)
        (l.map fun i => (⟨Gate.SWAP, pairWires i⟩ : Instr Gate (n + n))) =
      permOp fun x => x ∘ wireMap l := by
  induction l with
  | nil =>
    rw [List.map_nil, Circuit.eval, ← permOp_id]
    rfl
  | cons i l ih =>
    rw [List.map_cons, Circuit.eval, ih, Instr.eval]
    show _ * embed (pairWires i) swapMat = _
    rw [embed_swapMat, permOp_mul]
    rfl

/-- For distinct indices, the wire map exchanges wire `j` and wire `n + j` exactly when `j` is
in the list. -/
lemma wireMap_apply {l : List (Fin n)} (hl : l.Nodup) (j : Fin n) :
    wireMap l (Fin.castAdd n j) = (if j ∈ l then Fin.natAdd n j else Fin.castAdd n j) ∧
    wireMap l (Fin.natAdd n j) = (if j ∈ l then Fin.castAdd n j else Fin.natAdd n j) := by
  induction l with
  | nil => simp [wireMap]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hil, hl⟩ := hl
    obtain ⟨ih1, ih2⟩ := ih hl
    by_cases hji : j = i
    · subst hji
      simp only [wireMap, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        List.mem_cons, true_or, ite_true]
      rw [ih1, ih2, ite_eq_right hil, ite_eq_right hil]
      exact ⟨rfl, rfl⟩
    · have h1 : Fin.castAdd n j ≠ Fin.castAdd n i := fun e => hji (Fin.castAdd_injective _ _ e)
      have h2 : Fin.castAdd n j ≠ Fin.natAdd n i := castAdd_ne_natAdd j i
      have h3 : Fin.natAdd n j ≠ Fin.castAdd n i := (castAdd_ne_natAdd i j).symm
      have h4 : Fin.natAdd n j ≠ Fin.natAdd n i := fun e => hji (Fin.natAdd_injective _ _ e)
      simp only [wireMap, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne h3 h4, List.mem_cons, hji, false_or]
      exact ⟨ih1, ih2⟩

/-- The swap of two `n`-qubit registers is the permutation matrix of `wireMap (finRange n)`. -/
lemma regSwap_eq : regSwap n = permOp fun x => x ∘ wireMap (List.finRange n) :=
  eval_map_swaps _

theorem reg_swap : RegSwap := by
  intro n
  refine ⟨(sequential Gate (fun _ g => g.mat) (n + n)).2 (fun k g => (gates_unitary k g).1) _,
    fun u v => ?_⟩
  have hc : ∀ j : Fin n, wireMap (List.finRange n) (Fin.castAdd n j) = Fin.natAdd n j := fun j => by
    rw [(wireMap_apply (List.nodup_finRange n) j).1, ite_eq_left (List.mem_finRange j)]
  have hn : ∀ j : Fin n, wireMap (List.finRange n) (Fin.natAdd n j) = Fin.castAdd n j := fun j => by
    rw [(wireMap_apply (List.nodup_finRange n) j).2, ite_eq_left (List.mem_finRange j)]
  rw [regSwap_eq]
  ext z
  rw [act_permOp, tensor_apply, tensor_apply]
  simp only [Function.comp_apply, hc, hn]
  ring

/-! ## The SWAP test -/

theorem swap_test : SwapTest := by
  intro n φ ψ hφ hψ
  obtain ⟨hU, hsw⟩ := reg_swap n
  have hnorm : ‖tensor φ ψ‖ = 1 := by rw [norm_tensor, hφ, hψ, one_mul]
  refine ⟨?_, ?_⟩
  · rw [((real_test (n + n) (regSwap n) (tensor φ ψ) hU).2.2.2 hnorm).1, hsw]
  · rw [inner_tensor, ← inner_conj_symm ψ φ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast

end

end QCertBench.HADAMARDTEST
