import QCertBench.APPROXREFL.Statement
import QCertBench.QPE.Main
import QCertBench.AA.Reflect0
import QCertBench.AE.Program

/-!
# APPROXREFL: the operators of the program

* `eval_phaseEst`: `phaseEst s q` with the box `U` has the operator of item QPE's `qpeProgram s q`
  with device `j` equal to controlled `U^{2^j}` (`2^j` calls of controlled `U` multiply to it).
  `act_phaseEst` is then QPE's `InverseQFT52`: on `|0⟩|ψ⟩` with `U|ψ⟩ = e^{2πiφ}|ψ⟩` it gives
  `(∑_x amp s φ x |x⟩)|ψ⟩`.
* `eval_dagger`: the inverse program has the conjugate-transposed operator.
* `eval_flip`: the flip is `2|0⟩⟨0| − I` on the estimate wires.
* `act_embed_factor`: an operator on the wires `e` acts on a state `φ(w ∘ e) ζ(w)`, where `ζ`
  depends only on the other wires, through `φ` alone.
-/

namespace QCertBench.APPROXREFL

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {q : ℕ} (U : Op q)

/-! ## Elementary pieces -/

lemma eval_ofCircuit {ι : Type} {size : ι → ℕ} {acc : ι → Access} {n : ℕ}
    (V : ∀ i, Op (size i)) (C : Circuit Gate n) :
    Program.eval V (Program.ofCircuit C : Program ι size acc n) =
      Circuit.eval (fun _ g => g.mat) C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    show Circuit.eval (interp V) (Program.ofCircuit C) * _ = Circuit.eval _ C * _
    rw [show Circuit.eval (interp V) (Program.ofCircuit C) = Program.eval V (Program.ofCircuit C)
      from rfl, ih]
    rfl

lemma eval_replicate_ctrlW {n : ℕ} (w : Fin (1 + q) ↪ Fin n) (m : ℕ) :
    Program.eval (fun _ => U) (List.replicate m (ctrlW w) : WProgram q n) =
      embed w (controlled (U ^ m)) := by
  induction m with
  | zero =>
    show (1 : Op n) = _
    rw [pow_zero, controlled_one, embed_one]
  | succ m ih =>
    rw [List.replicate_succ]
    show Circuit.eval (interp fun _ => U) (List.replicate m (ctrlW w)) *
      embed w (controlled U) = _
    rw [show Circuit.eval (interp fun _ => U) (List.replicate m (ctrlW w)) =
      Program.eval (fun _ => U) (List.replicate m (ctrlW w) : WProgram q n) from rfl, ih,
      ← embed_mul, controlled_mul, pow_succ]

lemma eval_ctrlPow (s : ℕ) (j : Fin s) :
    Program.eval (fun _ => U) (ctrlPow s q j) =
      embed (QPE.devWires s q j) (controlled (U ^ 2 ^ (j : ℕ))) :=
  eval_replicate_ctrlW U _ _

lemma eval_flatMap_ctrlPow (s : ℕ) (l : List (Fin s)) :
    Program.eval (fun _ => U) (l.flatMap (ctrlPow s q)) =
      Program.eval (fun j : Fin s => controlled (U ^ 2 ^ (j : ℕ)))
        (l.map (QPE.devCall s q) : QPE.QPEProgram s q) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons, List.map_cons]
    show Circuit.eval (interp fun _ => U) (ctrlPow s q j ++ l.flatMap (ctrlPow s q)) =
      Circuit.eval _ (QPE.devCall s q j :: l.map (QPE.devCall s q))
    rw [Circuit.eval_append, Circuit.eval_cons]
    have h1 : Circuit.eval (interp fun _ : Unit => U) (l.flatMap (ctrlPow s q)) = _ := ih
    have h2 : Circuit.eval (interp fun _ : Unit => U) (ctrlPow s q j) = _ := eval_ctrlPow U s j
    rw [h1, h2]
    rfl

/-- **Phase estimation of the box**: the operator of item QPE's program with the devices
controlled `U^{2^j}`. -/
theorem eval_phaseEst (s : ℕ) :
    Program.eval (fun _ => U) (phaseEst s q) =
      Program.eval (fun j : Fin s => controlled (U ^ 2 ^ (j : ℕ))) (QPE.qpeProgram s q) := by
  unfold phaseEst QPE.qpeProgram QPE.hLayer QPE.powers QPE.iqft
  simp only [Program.eval, Circuit.eval_append]
  rw [← Program.eval, ← Program.eval, ← Program.eval, ← Program.eval, ← Program.eval,
    ← Program.eval, eval_ofCircuit, eval_ofCircuit, eval_ofCircuit, eval_ofCircuit,
    eval_flatMap_ctrlPow]

/-- **Item QPE's (5.2)** for the box: on `|0⟩|ψ⟩` with `U|ψ⟩ = e^{2πiφ}|ψ⟩`, `0 ≤ φ < 1`. -/
theorem act_phaseEst (s : ℕ) (hU : U ∈ unitaryGroup (Qubits q) ℂ) {ψ : State q} {φ : ℝ}
    (hψ : act U ψ = Complex.exp (2 * Real.pi * Complex.I * φ) • ψ) (h0 : 0 ≤ φ) (h1 : φ < 1) :
    act (Program.eval (fun _ => U) (phaseEst s q)) (tensor (ket 0) ψ) =
      tensor (∑ x : Qubits s, QPE.amp s φ (toNat x) • ket x) ψ := by
  rw [eval_phaseEst]
  exact QPE.inverseQFT52 s q U _ ψ φ ⟨hU, fun _ => rfl, hψ, h0, h1⟩

/-! ## The inverse program and unitarity -/

lemma interp_symAdj (k : ℕ) (g : WSym q k) :
    interp (fun _ : Unit => U) k (symAdj q k g) = (interp (fun _ : Unit => U) k g)ᴴ := by
  rcases g with g | ⟨i, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).2
  · cases b with
    | fwd => rfl
    | inv _ => exact (conjTranspose_conjTranspose _).symm
    | ctrl _ => exact (controlled_conjTranspose _).symm
    | ctrlInv _ _ =>
      show controlled _ = (controlled _)ᴴ
      rw [controlled_conjTranspose, conjTranspose_conjTranspose]

/-- The inverse program has the conjugate-transposed operator. -/
theorem eval_dagger {n : ℕ} (C : WProgram q n) :
    Program.eval (fun _ => U) (dagger C) = (Program.eval (fun _ => U) C)ᴴ :=
  Circuit.eval_inverse _ _ (interp_symAdj U) C

/-- The operator of a program is unitary when the box is. -/
theorem eval_mem_unitaryGroup (hU : U ∈ unitaryGroup (Qubits q) ℂ) {n : ℕ} (C : WProgram q n) :
    Program.eval (fun _ => U) C ∈ unitaryGroup (Qubits n) ℂ := by
  refine Circuit.eval_mem_unitaryGroup _ (fun k g => ?_) C
  have hUd : Uᴴ ∈ unitaryGroup (Qubits q) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    show Uᴴ * star Uᴴ = 1
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  rcases g with g | ⟨i, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · cases b with
    | fwd => exact hU
    | inv _ => exact hUd
    | ctrl _ => exact controlled_mem_unitaryGroup hU
    | ctrlInv _ _ => exact controlled_mem_unitaryGroup hUd

/-! ## The flip -/

lemma embed_sub {k n : ℕ} (w : Fin k ↪ Fin n) (A B : Op k) :
    embed w (A - B) = embed w A - embed w B := by
  rw [sub_eq_add_neg, embed_add, ← neg_one_smul ℂ B, embed_smul, neg_one_smul, ← sub_eq_add_neg]

/-- The flip is `2|0⟩⟨0| − I` on the estimate wires. -/
theorem eval_flip (k s : ℕ) :
    Program.eval (fun _ => U) (flip k s q) = embed (Fin.castAddEmb q) ((2 : ℂ) • proj 0 - 1) := by
  rw [flip, eval_ofCircuit, AE.eval_mapWires, AA.eval_zeroRefl]

/-- `F + I = 2 (|0⟩⟨0| ⊗ I)`. -/
theorem eval_flip_add_one (k s : ℕ) :
    Program.eval (fun _ => U) (flip k s q) + 1 =
      (2 : ℂ) • embed (Fin.castAddEmb q) (proj (0 : Qubits (k * s))) := by
  rw [eval_flip, embed_sub, embed_smul, embed_one, sub_add_cancel]

/-! ## An operator on some wires -/

/-- **An operator on the wires `e`** acts on `φ(w ∘ e) ζ(w)`, with `ζ` depending only on the other
wires, as `(Mφ)(w ∘ e) ζ(w)`. -/
theorem act_embed_factor {m n : ℕ} (e : Fin m ↪ Fin n) (M : Op m) (φ : State m)
    (ζ : Qubits n → ℂ) (hζ : ∀ w w' : Qubits n, Agree e w w' → ζ w = ζ w') :
    act (embed e M) (WithLp.toLp 2 fun w => φ (w ∘ e) * ζ w) =
      WithLp.toLp 2 fun w => (act M φ) (w ∘ e) * ζ w := by
  ext w
  rw [act_apply, sum_agree e w _ fun z hz => by
    rw [embed_apply, ite_eq_right hz, zero_mul]]
  change ∑ v, embed e M w (fill e v w) * (φ (fill e v w ∘ e) * ζ (fill e v w)) =
    (act M φ) (w ∘ e) * ζ w
  simp only [embed_apply, fill_comp, ite_eq_left (agree_fill e _ w)]
  rw [act_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← hζ w (fill e v w) (agree_fill e v w)]
  ring

end

end QCertBench.APPROXREFL
