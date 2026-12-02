import QCertBench.ELECWALK.Basic
import QCertBench.QPE.Main
import QCertBench.EFFGAP.Main
import QCertBench.AA.Theorem2

/-!
# ELECWALK: the programs and the phase-estimation formula

`phaseProgram` evaluates as QPE's `qpeProgram` with the devices `controlled-U^{2^j}`, and makes
`2^m - 1` calls. On an orthonormal eigenbasis of the walk, the probability of the estimate `0^m` on the
encoded vector `χ` is `∑_i |⟨b_i, χ⟩|² |amp(φ_i, 0)|²` (`accept_formula`), QPE's `Coherent` claim extended
by the orthogonality of the eigenvectors (reading R17).
-/

namespace QCertBench.ELECWALK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE QCertBench.JORDANROT QCertBench.EFFGAP
open QCertBench.MARKOV Matrix

universe u

noncomputable section

/-! ## The controlled powers -/

section Powers

variable {m q : ℕ}

lemma eval_replicate (V : Unit → Op q) (j : Fin m) (n : ℕ) :
    Program.eval V (List.replicate n (ctrlWalk m q j) : WalkProgram m q) =
      embed (devWires m q j) (controlled (V () ^ n)) := by
  induction n with
  | zero => simp only [List.replicate_zero, pow_zero, controlled_one, embed_one]; rfl
  | succ n ih =>
    rw [List.replicate_succ]
    show Program.eval V (List.replicate n (ctrlWalk m q j) : WalkProgram m q) *
      embed (devWires m q j) (controlled (V ())) = _
    rw [ih, ← embed_mul, controlled_mul, pow_succ]

lemma eval_flatMap (V : Unit → Op q) (W : Fin m → Op (1 + q))
    (hW : ∀ j, W j = controlled (V () ^ 2 ^ (j : ℕ))) (L : List (Fin m)) :
    Program.eval V (L.flatMap (fun j : Fin m => List.replicate (2 ^ (j : ℕ)) (ctrlWalk m q j)) :
        WalkProgram m q) =
      Program.eval W (L.map (devCall m q) : QPEProgram m q) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.flatMap_cons, AA.Program.eval_append, ih, eval_replicate, ← hW]
    rfl

/-- `phaseProgram` is QPE's program with device `j` written out as `2^j` controlled walk steps. -/
theorem eval_phaseProgram (U : Op q) :
    Program.eval (fun _ => U) (phaseProgram m q) =
      Program.eval (fun j : Fin m => controlled (U ^ 2 ^ (j : ℕ))) (qpeProgram m q) := by
  rw [phaseProgram, qpeProgram, hLayer, powers, iqft, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_ofCircuit,
    AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit,
    eval_flatMap (fun _ => U) _ (fun _ => rfl)]

lemma count_flatMap (L : List (Fin m)) :
    Program.queries (L.flatMap (fun j : Fin m => List.replicate (2 ^ (j : ℕ)) (ctrlWalk m q j)) :
        WalkProgram m q) = (L.map fun j : Fin m => 2 ^ (j : ℕ)).sum := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have ih' : Circuit.count (fun _ s => s.isRight)
        (L.flatMap (fun j : Fin m => List.replicate (2 ^ (j : ℕ)) (ctrlWalk m q j)) :
          WalkProgram m q) = _ := ih
    rw [List.flatMap_cons, Program.queries, AA.count_append, ih', List.map_cons, List.sum_cons]
    congr 1
    unfold Circuit.count
    rw [List.countP_eq_length.2]
    · exact List.length_replicate
    · intro i hi
      rw [List.eq_of_mem_replicate hi]
      rfl

lemma sum_pow_two (m : ℕ) : (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- **The step count of the program**: `2^m - 1` controlled walk steps. -/
theorem queries_phaseProgram : (phaseProgram m q).queries + 1 = 2 ^ m := by
  have hleft : ∀ C : Circuit Gate (m + q),
      Program.queries (Program.ofCircuit C : WalkProgram m q) = 0 := fun C =>
    AA.count_ofCircuit _ (fun _ _ => rfl) C
  rw [phaseProgram, Program.queries, AA.count_append, AA.count_append, ← Program.queries,
    ← Program.queries, ← Program.queries, hleft, hleft, count_flatMap, zero_add, add_zero,
    ← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) m]
  exact sum_pow_two m

/-- The check program calls its box once. -/
theorem queries_checkProgram : (checkProgram q).queries = 1 :=
  rfl

/-- The check program acts as its box. -/
theorem eval_checkProgram (Chk : Op (1 + q)) :
    Program.eval (fun _ => Chk) (checkProgram q) = Chk := by
  show 1 * embed (Function.Embedding.refl _) Chk = Chk
  rw [one_mul, embed_refl]

lemma toNat_zero : toNat (0 : Qubits m) = 0 := by
  have h := toNat_eq (0 : Qubits m)
  rw [h]
  have : (0 : Qubits m) ∘ Fin.rev = 0 := rfl
  rw [this]
  simp [finFunctionFinEquiv]

end Powers

/-! ## The phase of an eigenvalue -/

/-- The phase in `[0, 1)` of the eigenvalue `e^{iθ}`, `θ ∈ (-π, π]`: QPE's `φ` (reading R16). -/
def phaseOf (θ : ℝ) : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else θ / (2 * Real.pi) + 1

lemma phaseOf_mem {θ : ℝ} (h : θ ∈ Set.Ioc (-Real.pi) Real.pi) : 0 ≤ phaseOf θ ∧ phaseOf θ < 1 := by
  have hpi := Real.pi_pos
  have h2 : 0 < 2 * Real.pi := by positivity
  unfold phaseOf
  split_ifs with h0
  · refine ⟨by positivity, ?_⟩
    rw [div_lt_one h2]
    linarith [h.2]
  · push Not at h0
    constructor
    · have : -(1 / 2 : ℝ) ≤ θ / (2 * Real.pi) := by
        rw [le_div_iff₀ h2]
        nlinarith [h.1]
      linarith
    · have : θ / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos h0 h2
      linarith

lemma exp_phaseOf (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (phaseOf θ : ℝ)) = Complex.exp ((θ : ℂ) * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : 2 * Real.pi * Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
    push_cast
    field_simp
  unfold phaseOf
  split_ifs with h0
  · rw [key]
  · have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((θ / (2 * Real.pi) + 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.exp_add, key, Complex.exp_two_pi_mul_I, mul_one]

/-! ## The formula -/

section Formula

variable {V : Type u} [Fintype V] {w : V → V → ℝ} {σ : V → ℝ} {partA : Finset V} {s : ℝ}
  {M : Finset V} {q : ℕ} {enc : Site w σ partA ↪ Qubits q} {U : Op q}
  {n : ℕ} {b : OrthonormalBasis (Fin n) ℂ (WalkSpace w σ partA)} {θ : Fin n → ℝ}

lemma encode_sum {ι : Type*} (t : Finset ι) (c : ι → ℂ) (v : ι → WalkSpace w σ partA) :
    encode enc (∑ i ∈ t, c i • v i) = ∑ i ∈ t, c i • encode enc (v i) := by
  have h := map_sum (encodeL enc) (fun i => c i • v i) t
  simp only [map_smul, encodeL_apply] at h
  exact h

lemma encode_eq_sum (b : OrthonormalBasis (Fin n) ℂ (WalkSpace w σ partA)) (χ : WalkSpace w σ partA) :
    encode enc χ = ∑ i, ⟪b i, χ⟫_ℂ • encode enc (b i) := by
  conv_lhs => rw [← b.sum_repr' χ]
  exact encode_sum _ _ _

/-- **The estimate `0^m` on an encoded vector.** -/
theorem accept_formula (m : ℕ) (hU : IsWalkBox w σ partA s M enc U)
    (hb : IsPhaseEigenbasis (walkStep w σ partA s M) b θ) (χ : WalkSpace w σ partA) :
    prob (measProj (Fin.castAddEmb q))
        ((phaseProgram m q).run (fun _ => U) (tensor (ket 0) (encode enc χ))) 0 =
      ∑ i, ‖⟪b i, χ⟫_ℂ‖ ^ 2 * ‖amp m (phaseOf (θ i)) 0‖ ^ 2 := by
  have heig : ∀ i ∈ (Finset.univ : Finset (Fin n)), act U (encode enc (b i)) =
      Complex.exp (2 * Real.pi * Complex.I * (phaseOf (θ i) : ℝ)) • encode enc (b i) := by
    intro i _
    rw [hU.2, (hb i).2, encode_smul, exp_phaseOf]
  have hcoh := coherent m q U (fun j : Fin m => controlled (U ^ 2 ^ (j : ℕ))) Finset.univ
    (fun i => encode enc (b i)) (fun i => phaseOf (θ i)) (fun i => ⟪b i, χ⟫_ℂ) hU.1 (fun _ => rfl) heig
    (fun i _ => phaseOf_mem (hb i).1)
  rw [← encode_eq_sum b χ] at hcoh
  rw [AA.Program.run_eq, eval_phaseProgram, ← AA.Program.run_eq, hcoh, prob, map_sum]
  have hterm : ∀ i, measProj (Fin.castAddEmb q) (0 : Qubits m)
      (⟪b i, χ⟫_ℂ • tensor (∑ x : Qubits m, amp m (phaseOf (θ i)) (toNat x) • ket x)
        (encode enc (b i))) =
      (⟪b i, χ⟫_ℂ * amp m (phaseOf (θ i)) 0) • tensor (ket 0) (encode enc (b i)) := by
    intro i
    rw [map_smul, measProj_tensor, sum_smul_ket_apply, toNat_zero, tensor_smul_left, smul_smul]
  simp_rw [hterm]
  rw [← tensor_sum_smul_right, norm_tensor, norm_ket, one_mul]
  rw [← encode_sum, norm_encode, norm_sum_sq b.orthonormal]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]

/-! ## The amplitudes -/

lemma norm_amp_le_one (m : ℕ) (φ : ℝ) : ‖amp m φ 0‖ ^ 2 ≤ 1 := by
  have h := sum_norm_amp_sq (m := m) φ
  rw [← h]
  have := Finset.single_le_sum (f := fun y : Qubits m => ‖amp m φ (toNat y)‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Qubits m))
  simpa only [toNat_zero] using this

lemma amp_zero (m : ℕ) : ‖amp m (phaseOf 0) 0‖ ^ 2 = 1 := by
  have h0 : phaseOf 0 = 0 := by simp [phaseOf]
  rw [h0, amp_eq_geo]
  have := geo_int m 0
  simp only [Int.cast_zero] at this
  simp [this]

end Formula

end

end QCertBench.ELECWALK
