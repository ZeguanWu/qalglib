import QCertBench.KODIST.Spectral
import QCertBench.KODIST.Round
import QCertBench.QPE.Claims

/-!
# KODIST: the program is phase estimation of `W`

* `roundW_mem_unitaryGroup`: the round's operator `W` is unitary.
* `eval_koProgram`: the program is `P` on the code register followed by item QPE's program with the
  devices controlled-`W^{2^j}` (`devOps`): each block of `2^j` rounds is controlled-`W^{2^j}`.
* `run_koProgram`: so the program runs QPE on `|0⟩^{⊗m}|1⟩|0⟩`.
* `prob_koProgram`: for an orthogonal eigendecomposition `|1⟩ = ∑_i u_i` of `𝒰 = REFL · ROT_{κy}`
  with eigenphases `θ_i`, the outcome `x` has probability `∑_i |a_x(φ_i)|² ‖u_i‖²`, where
  `φ_i ∈ [0, 1)` is `θ_i/2π` modulo `1` (item QPE's `Coherent`; the `u_i ⊗ |0⟩` are eigenvectors
  of `W` by `act_roundW`).
* `amp_mass`: item QPE's `Amplified` with `δ = 1/9`: the outcomes within `1/2^n` of `φ` carry
  weight at least `8/9`.
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {a g b c : ℕ}

/-! ## `W` is unitary -/

lemma roundW_mem_unitaryGroup (dec : Qubits b → ℝ) (κ : ℝ) {P : Op (a + g)}
    {Y : Op (a + (b + c))} (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ)
    (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    roundW a g b c dec κ P Y ∈ unitaryGroup (Qubits ((a + g) + (b + c))) ℂ := by
  have hPd : Pᴴ ∈ unitaryGroup (Qubits (a + g)) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hP
  have hYd : Yᴴ ∈ unitaryGroup (Qubits (a + (b + c))) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hY
  have hD : ((2 : ℂ) • proj (0 : Qubits (a + g)) - 1 : Op (a + g)) ∈
      unitaryGroup (Qubits (a + g)) ℂ := by
    rw [reflCore_eq]
    exact diag_mem_unitaryGroup fun x => by by_cases hx : x = 0 <;> simp [hx]
  have hR : (Matrix.diagonal fun v : Qubits b =>
      Complex.exp ((angle (κ * dec v) : ℂ) * Complex.I)) ∈ unitaryGroup (Qubits b) ℂ :=
    diag_mem_unitaryGroup fun v => Complex.norm_exp_ofReal_mul_I _
  unfold roundW
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (embed_mem_unitaryGroup _ hP)
    (embed_mem_unitaryGroup _ hD)) (embed_mem_unitaryGroup _ hPd))
    (embed_mem_unitaryGroup _ hYd)) (embed_mem_unitaryGroup _ hR)) (embed_mem_unitaryGroup _ hY)

/-! ## The program -/

/-- The devices of item QPE that the blocks of rounds implement: device `j` is
controlled-`W^{2^j}`. -/
def devOps (dec : Qubits b → ℝ) (κ : ℝ) (P : Op (a + g)) (Y : Op (a + (b + c))) (m : ℕ) :
    Fin m → Op (1 + ((a + g) + (b + c))) :=
  fun j => controlled (roundW a g b c dec κ P Y ^ 2 ^ (j : ℕ))

lemma eval_roundBlock (dec : Qubits b → ℝ) (κ : ℝ) {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ)
    (m : ℕ) (j : Fin m) :
    Program.eval (boxes a g b c P Y)
        (List.replicate (2 ^ (j : ℕ))
          (Circuit.mapWires (QPE.devWires m ((a + g) + (b + c)) j) (round a g b c dec κ))).flatten =
      embed (QPE.devWires m ((a + g) + (b + c)) j)
        (controlled (roundW a g b c dec κ P Y ^ 2 ^ (j : ℕ))) := by
  rw [AA.Program.eval_flatten_replicate]
  have h : Program.eval (boxes a g b c P Y)
      (Circuit.mapWires (QPE.devWires m ((a + g) + (b + c)) j) (round a g b c dec κ)) =
      embed (QPE.devWires m ((a + g) + (b + c)) j) (controlled (roundW a g b c dec κ P Y)) := by
    rw [← eval_round dec κ P Y hP hY]
    exact AE.eval_mapWires _ _ _
  rw [h, ← AE.controlled_pow]
  generalize controlled (roundW a g b c dec κ P Y) = C
  generalize 2 ^ (j : ℕ) = k
  induction k with
  | zero => rw [pow_zero, pow_zero, embed_one]
  | succ k ih => rw [pow_succ, ih, pow_succ, embed_mul]

lemma eval_roundBlocks (dec : Qubits b → ℝ) (κ : ℝ) {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ)
    (m : ℕ) (l : List (Fin m)) :
    Program.eval (boxes a g b c P Y)
        ((l.map fun j : Fin m => (List.replicate (2 ^ (j : ℕ))
          (Circuit.mapWires (QPE.devWires m ((a + g) + (b + c)) j)
            (round a g b c dec κ))).flatten).flatten) =
      Program.eval (devOps dec κ P Y m) (l.map (QPE.devCall m ((a + g) + (b + c)))) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.flatten_cons, AA.Program.eval_append, ih,
      eval_roundBlock dec κ hP hY, List.map_cons, AA.Program.eval_cons]
    rfl

/-- **The program is `P` followed by phase estimation of `W`.** -/
theorem eval_koProgram (dec : Qubits b → ℝ) (κ ε : ℝ) {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    (koProgram a g b c dec κ ε).eval (boxes a g b c P Y) =
      (QPE.qpeProgram (estBits κ ε) ((a + g) + (b + c))).eval (devOps dec κ P Y (estBits κ ε)) *
        embed (progCodeW (estBits κ ε) a g b c) P := by
  have eP : (callOn (a := a) (g := g) (b := b) (c := c) Box.P BoxSym.fwd
      (progCodeW (estBits κ ε) a g b c)).eval (interp (boxes a g b c P Y)) =
      embed (progCodeW (estBits κ ε) a g b c) P := rfl
  rw [koProgram, QPE.qpeProgram, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_cons, AA.Program.eval_nil, one_mul, eP, eval_roundBlocks dec κ hP hY,
    AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit, QPE.hLayer, QPE.iqft, QPE.powers,
    AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit]
  simp only [mul_assoc]

lemma ket_zero_eq_tensor {k l : ℕ} : (ket (0 : Qubits (k + l)) : State (k + l)) =
    tensor (ket 0) (ket 0) := by
  rw [tensor_ket]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i => rw [Fin.append_right]; rfl

/-- **The program runs phase estimation of `W` on `|0⟩^{⊗m}|1⟩|0⟩`.** -/
theorem run_koProgram (dec : Qubits b → ℝ) (κ ε : ℝ) {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    (koProgram a g b c dec κ ε).run (boxes a g b c P Y) (ket 0) =
      (QPE.qpeProgram (estBits κ ε) ((a + g) + (b + c))).run (devOps dec κ P Y (estBits κ ε))
        (tensor (ket 0) (tensor (act P (ket 0)) (ket 0))) := by
  have hc : embed (Fin.castAddEmb (b + c)) P = embed (codeWork a g b c) P := rfl
  rw [AA.Program.run_eq, eval_koProgram dec κ ε hP hY, QFT.act_mul_apply, ← AA.Program.run_eq,
    ket_zero_eq_tensor, progCodeW, AE.embed_trans, AE.act_embed_natAdd, ket_zero_eq_tensor, hc,
    act_codeWork]

/-! ## The state and the outcome probabilities -/

/-- The phase `φ ∈ [0, 1)` with `e^{2πiφ} = e^{iθ}`, for `θ ∈ (−π, π]`. -/
def phaseOf (θ : ℝ) : ℝ :=
  if 0 ≤ θ then θ / (2 * Real.pi) else θ / (2 * Real.pi) + 1

lemma phaseOf_mem {θ : ℝ} (hθ : -Real.pi < θ ∧ θ ≤ Real.pi) :
    0 ≤ phaseOf θ ∧ phaseOf θ < 1 := by
  have hπ := Real.pi_pos
  unfold phaseOf
  by_cases h : 0 ≤ θ
  · rw [ite_eq_left_iff.2 (fun h' => absurd h h')]
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      linarith
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    have h1 : -1 / 2 < θ / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have h2 : θ / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    constructor <;> linarith

lemma exp_phaseOf (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (phaseOf θ : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold phaseOf
  by_cases h : 0 ≤ θ
  · rw [ite_eq_left_iff.2 (fun h' => absurd h h')]
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    have e : 2 * (Real.pi : ℂ) * Complex.I * (((θ / (2 * Real.pi) + 1 : ℝ)) : ℂ) =
        (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma norm_sq_sum_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    (s : Finset ι) (w : ι → E) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪w i, w j⟫_ℂ = 0) :
    ‖∑ i ∈ s, w i‖ ^ 2 = ∑ i ∈ s, ‖w i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  have hd : ∀ i ∈ s, ⟪w i, ∑ j ∈ s, w j⟫_ℂ = ⟪w i, w i⟫_ℂ := by
    intro i hi
    rw [inner_sum]
    exact Finset.sum_eq_single i (fun j hj hji => h i hi j hj (Ne.symm hji))
      (fun h' => absurd hi h')
  rw [Finset.sum_congr rfl hd, map_sum]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq _

/-- **The outcome probabilities.** For an orthogonal eigendecomposition `𝒫|0⟩ = ∑_i u_i` of
`𝒰 = REFL_p · ROT_{κy}`, the outcome `x` has probability `∑_i |a_x(φ_i)|² ‖u_i‖²`. -/
theorem prob_koProgram (dec : Qubits b → ℝ) (κ ε : ℝ) {P : Op (a + g)} {Y : Op (a + (b + c))}
    {code : Qubits a → Qubits b} (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ)
    (hY : IsValueOracle a b c Y code) {ι : Type} (s : Finset ι) (u : ι → State (a + g))
    (θ : ι → ℝ)
    (heig : ∀ i ∈ s, act (koU P fun ℓ => κ * value dec code ℓ) (u i) =
      Complex.exp ((θ i : ℂ) * Complex.I) • u i)
    (hθ : ∀ i ∈ s, -Real.pi < θ i ∧ θ i ≤ Real.pi)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫_ℂ = 0)
    (hsum : ∑ i ∈ s, u i = act P (ket 0)) (x : Qubits (estBits κ ε)) :
    prob (measProj (Fin.castAddEmb ((a + g) + (b + c))))
        ((koProgram a g b c dec κ ε).run (boxes a g b c P Y) (ket 0)) x =
      ∑ i ∈ s, ‖QPE.amp (estBits κ ε) (phaseOf (θ i)) (toNat x)‖ ^ 2 * ‖u i‖ ^ 2 := by
  have hW := roundW_mem_unitaryGroup dec κ hP hY.1
  have heigW : ∀ i ∈ s, act (roundW a g b c dec κ P Y) (tensor (u i) (ket 0)) =
      Complex.exp (2 * Real.pi * Complex.I * (phaseOf (θ i) : ℂ)) • tensor (u i) (ket 0) := by
    intro i hi
    rw [act_roundW dec κ hY, heig i hi, tensor_smul_left, exp_phaseOf]
  have hstate := QPE.coherent (estBits κ ε) ((a + g) + (b + c)) (roundW a g b c dec κ P Y)
    (devOps dec κ P Y (estBits κ ε)) s (fun i => tensor (u i) (ket 0)) (fun i => phaseOf (θ i))
    (fun _ => 1) hW (fun _ => rfl) heigW (fun i hi => phaseOf_mem (hθ i hi))
  simp only [one_smul] at hstate
  rw [run_koProgram dec κ ε hP hY.1, ← hsum, tensor_sum_left, hstate, prob, map_sum]
  simp only [QPE.measProj_tensor, QPE.sum_smul_ket_apply, tensor_smul_left]
  rw [norm_sq_sum_of_orth]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, norm_tensor, norm_tensor, norm_ket, norm_ket, one_mul, mul_one, mul_pow]
  · intro i _ j _ hij
    rw [inner_smul_left, inner_smul_right, inner_tensor, inner_tensor, horth i ‹_› j ‹_› hij]
    simp

/-! ## Item QPE's amplified estimate with `δ = 1/9` -/

/-- **The outcomes within `1/2^n` of `φ` carry weight at least `8/9`** (item QPE's `Amplified`
with `δ = 1/9`, applied to the phase `φ` on no qubits). -/
lemma amp_mass (κ ε : ℝ) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) :
    1 - 1 / 9 ≤ ∑ y ∈ Finset.univ.filter (fun y : Qubits (estBits κ ε) =>
        QPE.circDist (toNat y / 2 ^ estBits κ ε - φ) ≤ 1 / 2 ^ precBits κ ε),
      ‖QPE.amp (estBits κ ε) φ (toNat y)‖ ^ 2 := by
  let U0 : Op 0 := Matrix.diagonal fun _ => Complex.exp (2 * Real.pi * Complex.I * φ)
  have hU0 : U0 ∈ unitaryGroup (Qubits 0) ℂ := diag_mem_unitaryGroup fun _ => by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (φ : ℂ) = ((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hact : act U0 (ket 0) = Complex.exp (2 * Real.pi * Complex.I * φ) • ket 0 := by
    rw [act_ket]
    ext y
    rw [Subsingleton.elim y 0]
    simp [U0, ket_apply]
  have hS : QPE.Setup (estBits κ ε) 0 U0
      (fun j : Fin (estBits κ ε) => controlled (U0 ^ 2 ^ (j : ℕ))) (ket 0) φ :=
    ⟨hU0, fun _ => rfl, hact, h0, h1⟩
  have h := QPE.amplified 0 (precBits κ ε) (1 / 9) (by norm_num) U0
    (fun j : Fin (estBits κ ε) => controlled (U0 ^ 2 ^ (j : ℕ))) (ket 0) φ hS (norm_ket 0)
  refine le_trans h (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
  have e := QPE.outcomeProb_eq hS y
  rw [norm_ket, one_pow, mul_one] at e
  exact e

end

end QCertBench.KODIST
