import QCertBench.UNCOMPUTE.Main

/-!
# UNCOMPUTE: sanity checks of the statement

* **Non-vacuity for every register size.** The identity `U = I` satisfies the hypotheses of
  `UncomputeCopy` (with `f = 0`) and of `UncomputeError` (with `ε = 0`) for all `n`, `m`, `w`;
  any unitary `U` and any result `z` and garbage `γ` have a state `s` with `U s = |z⟩ ⊗ γ`, and the
  identity is a use, for `UncomputeControlled` with all `r`, `w`, `t`.
* **A real `U_f`.** For every Boolean circuit `c`, item `ARITH`'s reversible circuit satisfies the
  hypotheses of `UncomputeCopy`, with `f` the function of `c` and the garbage in the work register
  (`arith_uncompute`).
* **Every error `ε ∈ [0, 1]`** (Dervovic (59)). A rotation `R_y(θ)` on the output and a CNOT into
  the work register give `U_f|x, 0, 0⟩ = cos(θ/2)|x, 0, 0⟩ + sin(θ/2)|x, 1, 1⟩`, whose error is
  `ε = sin²(θ/2)`, any value in `[0, 1]` (`error_example`).
* **The reading of "within error `ε`"** (`ITEM.md`, reading R4). In that example the final state
  has inner product `1 − ε` with the ideal state, as `UncomputeError` says, but measuring all
  wires gives the ideal outcome with probability `(1 − ε)²` only (`ideal_prob`), which is less than
  `1 − ε` for `0 < ε < 1`. So "the ideal outcome with probability `1 − ε`" would be false.
* **Garbage-free NOT with `|0⟩` ancillas.** Bennett's circuit for the one-gate NOT circuit maps
  `|0⟩|0⟩|0⟩` to `|0⟩|1⟩|0⟩` (`bennett_not`); compare issue REV-2 of item `ARITH`.
-/

namespace QCertBench.UNCOMPUTE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.ARITH QCertBench.AA Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## Non-vacuity for every register size -/

lemma one_mem_unitaryGroup' (k : ℕ) : (1 : Op k) ∈ unitaryGroup (Qubits k) ℂ :=
  one_mem _

/-- `U = I` is a `U_f` for `f = 0`, with garbage `|0⟩`. -/
example (n m w : ℕ) (x : Qubits n) :
    act (1 : Op (n + m + w)) (ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))) =
      tensor (ket (Fin.append x ((fun _ => 0) x : Qubits m))) (ket (0 : Qubits w)) := by
  rw [act_one, one_apply_eq_self, tensor_ket]

/-- `U = I` in Dervovic's form, with `α = δ₀`, `f_y = 0` and `ε = 0` for `z = 0`. -/
example (n m w : ℕ) (x : Qubits n) :
    act (1 : Op (n + m + w)) (ket (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits w))) =
        ∑ y : Qubits w, (if y = 0 then (1 : ℂ) else 0) •
          ket (Fin.append (Fin.append x ((fun _ => (0 : Qubits m)) y)) y) ∧
      ∑ y ∈ Finset.univ.filter (fun y : Qubits w => (fun _ => (0 : Qubits m)) y = 0),
        ‖(if y = 0 then (1 : ℂ) else 0)‖ ^ 2 = 1 - 0 := by
  refine ⟨?_, ?_⟩
  · rw [act_one, one_apply_eq_self]
    simp [ite_smul]
  · rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.sum_eq_single (0 : Qubits w)]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The hypotheses of `UncomputeControlled` hold together for all `r`, `w`, `t`: for any unitary
`U`, any `z` and `γ`, the state `s = U†(|z⟩ ⊗ γ)` has `U s = |z⟩ ⊗ γ`, and the identity is the
use with `V_z = I`. -/
example (r w t : ℕ) (U : Op (r + w)) (hU : U ∈ unitaryGroup (Qubits (r + w)) ℂ) (z : Qubits r)
    (γ : State w) :
    act U (act Uᴴ (tensor (ket z) γ)) = tensor (ket z) γ ∧
      ∀ (z' : Qubits r) (γ' : State w) (τ : State t),
        act (1 : Op (r + w + t)) (tensor (tensor (ket z') γ') τ) =
          tensor (tensor (ket z') γ') (act (1 : Op t) τ) := by
  refine ⟨?_, fun z' γ' τ => ?_⟩
  · have hUU : U * Uᴴ = 1 := by
      rw [← star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.1 hU
    rw [← act_mul_apply, hUU, act_one, one_apply_eq_self]
  · rw [act_one, one_apply_eq_self, act_one, one_apply_eq_self]

/-! ## A real `U_f`: item `ARITH`'s reversible circuit -/

/-- Item `ARITH`'s circuit satisfies the hypotheses of `UncomputeCopy`, so the copy program
computes `f` with clean work and ancilla registers. -/
theorem arith_uncompute {n m g : ℕ} (c : BoolCircuit n m g) (x : Qubits n) :
    (copyProgram n m g).run (fun _ => Circuit.eval (fun _ s => s.mat) (revCircuit c))
        (ket (Fin.append (Fin.append (Fin.append x (0 : Qubits m)) (0 : Qubits g))
          (0 : Qubits m))) =
      ket (Fin.append (Fin.append (Fin.append x (c.eval x)) (0 : Qubits g)) (0 : Qubits m)) := by
  refine ((uncompute_copy n m g).2.2.2.2 _ c.eval (fun x => ket (garbage c x))
    (Circuit.eval_mem_unitaryGroup _ (fun k s => (gates_unitary k s).1) _) (fun x => ?_)).1 x
  rw [act_revCircuit, tensor_ket]

/-! ## Every error `ε ∈ [0, 1]` -/

section Error

variable {n : ℕ}

lemma tensor_add_right {a b : ℕ} (u : State a) (v v' : State b) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

/-- The output wire and the work wire, for one output and one work qubit. -/
def oW (n : ℕ) : Fin (n + 1 + 1) := Fin.castAdd 1 (Fin.natAdd n 0)

def kW (n : ℕ) : Fin (n + 1 + 1) := Fin.natAdd (n + 1) 0

lemma oW_ne_kW (n : ℕ) : oW n ≠ kW n :=
  castAdd_ne_natAdd _ _

/-- `R_y(θ)` on the output wire, then a CNOT from the output wire to the work wire. -/
def ryU (n : ℕ) (θ : ℝ) : Op (n + 1 + 1) :=
  Circuit.eval (fun _ s => s.mat) (cnotC (oW n) (kW n)) *
    embed (Fin.castAddEmb 1) (embed (Fin.natAddEmb n) (Gate.Ry θ).mat)

lemma ryU_mem (n : ℕ) (θ : ℝ) : ryU n θ ∈ unitaryGroup (Qubits (n + 1 + 1)) ℂ :=
  mul_mem (Circuit.eval_mem_unitaryGroup _ (fun k s => (gates_unitary k s).1) _)
    (embed_mem_unitaryGroup _ (embed_mem_unitaryGroup _ (gates_unitary 1 (Gate.Ry θ)).1))

/-- The amplitudes: `α_y = cos(θ/2)` for work label `0`, `sin(θ/2)` for `1`. -/
def ryAmp (θ : ℝ) (y : Qubits 1) : ℂ :=
  ryMat θ (y 0) 0

lemma zero_qubits1 : (0 : Qubits 1) = ![0] := by
  funext i
  fin_cases i
  rfl

lemma cnot_lab (x : Qubits n) (b : Fin 2) :
    act (Circuit.eval (fun _ s => s.mat) (cnotC (oW n) (kW n)))
        (ket (Fin.append (Fin.append x ![b]) ![0])) =
      ket (Fin.append (Fin.append x ![b]) ![b]) := by
  rw [act_cnotC (oW_ne_kW n)]
  congr 1
  funext z
  induction z using Fin.addCases with
  | left z =>
    rw [Function.update_of_ne (show Fin.castAdd 1 z ≠ kW n from castAdd_ne_natAdd z 0)]
    simp only [Fin.append_left]
  | right j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    rw [show (Fin.natAdd (n + 1) (0 : Fin 1) : Fin (n + 1 + 1)) = kW n from rfl,
      Function.update_self]
    simp [oW, kW, Fin.append_left, Fin.append_right]

lemma act_ryU (θ : ℝ) (x : Qubits n) :
    act (ryU n θ) (ket (Fin.append (Fin.append x (0 : Qubits 1)) (0 : Qubits 1))) =
      ∑ y : Qubits 1, ryAmp θ y • ket (Fin.append (Fin.append x ((fun y => y) y)) y) := by
  rw [ryU, act_mul_apply, ← tensor_ket, ← tensor_ket, act_embed_castAdd_tensor,
    embed_natAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self, zero_qubits1]
  show act (Circuit.eval _ (cnotC (oW n) (kW n)))
    (tensor (tensor (ket x) (act (op1 (ryMat θ)) (ket ![0]))) (ket ![0])) = _
  rw [act_op1_ket, tensor_add_right, tensor_add_left, tensor_smul_right, tensor_smul_right,
    tensor_smul_left, tensor_smul_left, tensor_ket, tensor_ket, tensor_ket, tensor_ket, map_add,
    map_smul, map_smul, cnot_lab, cnot_lab,
    ← Fintype.sum_equiv qubit1Equiv (fun b => ryAmp θ (qubit1Equiv b) •
      ket (Fin.append (Fin.append x (qubit1Equiv b)) (qubit1Equiv b))) _ (fun _ => rfl),
    Fin.sum_univ_two, qubit1Equiv_apply, qubit1Equiv_apply]
  rfl

/-- Dervovic's hypotheses with error `ε = sin²(θ/2)`, and the conclusion of `UncomputeError`. -/
theorem error_example (θ : ℝ) (x : Qubits n) :
    ∑ y ∈ Finset.univ.filter (fun y : Qubits 1 => (fun y => y) y = 0), ‖ryAmp θ y‖ ^ 2 =
        1 - Real.sin (θ / 2) ^ 2 ∧
      ⟪ket (Fin.append (Fin.append (Fin.append x (0 : Qubits 1)) (0 : Qubits 1)) (0 : Qubits 1)),
        (copyProgram n 1 1).run (fun _ => ryU n θ)
          (ket (Fin.append (Fin.append (Fin.append x (0 : Qubits 1)) (0 : Qubits 1))
            (0 : Qubits 1)))⟫_ℂ = ((1 - Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hε : ∑ y ∈ Finset.univ.filter (fun y : Qubits 1 => (fun y => y) y = 0), ‖ryAmp θ y‖ ^ 2 =
      1 - Real.sin (θ / 2) ^ 2 := by
    rw [Finset.filter_eq' Finset.univ (0 : Qubits 1), ite_eq_left (Finset.mem_univ _),
      Finset.sum_singleton, ryAmp]
    simp only [Pi.zero_apply, ryMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  exact ⟨hε, uncompute_error n 1 1 (ryU n θ) (ryU_mem n θ) x (ryAmp θ) (fun y => y) 0 _
    (act_ryU θ x) hε⟩

/-- Every `ε ∈ [0, 1]` is the error `sin²(θ/2)` of some `θ`. -/
lemma exists_angle (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ∃ θ : ℝ, Real.sin (θ / 2) ^ 2 = ε := by
  refine ⟨2 * Real.arcsin (Real.sqrt ε), ?_⟩
  have hs : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 h1
  have hs' : -1 ≤ Real.sqrt ε := le_trans (by norm_num) (Real.sqrt_nonneg ε)
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin hs' hs, Real.sq_sqrt h0]

/-- In the example, measuring all wires gives the ideal outcome with probability `(1 − ε)²`. -/
theorem ideal_prob (θ : ℝ) (x : Qubits n) :
    prob (measProj (Function.Embedding.refl (Fin (n + 1 + 1 + 1))))
        ((copyProgram n 1 1).run (fun _ => ryU n θ)
          (ket (Fin.append (Fin.append (Fin.append x (0 : Qubits 1)) (0 : Qubits 1))
            (0 : Qubits 1))))
        (Fin.append (Fin.append (Fin.append x (0 : Qubits 1)) (0 : Qubits 1)) (0 : Qubits 1)) =
      (1 - Real.sin (θ / 2) ^ 2) ^ 2 := by
  rw [prob_measProj_refl, ← inner_ket_left, (error_example θ x).2, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- For `ε = 1/2` (`θ = π/2`), the inner product is `1/2` but the probability is `1/4`. -/
example : 1 - Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end Error

/-! ## Garbage-free NOT with `|0⟩` ancillas -/

/-- NOT of one input: node `1` is `¬x₀`, the output. -/
def notCircuit : BoolCircuit 1 1 1 where
  gates := BoolGates.nil.snoc (.not 0)
  out := fun _ => 1

lemma notCircuit_eval : ![0] + notCircuit.eval ![0] = (![1] : Qubits 1) := by
  funext i
  fin_cases i
  decide

theorem bennett_not :
    act (Circuit.eval (fun _ s => s.mat) (bennett notCircuit))
        (ket (Fin.append (Fin.append ![0] ![0]) (0 : Qubits 1))) =
      ket (Fin.append (Fin.append ![0] ![1]) (0 : Qubits 1)) := by
  rw [act_bennett, notCircuit_eval]

end

end QCertBench.UNCOMPUTE
