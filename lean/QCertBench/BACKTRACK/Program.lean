import QCertBench.BACKTRACK.Basic
import QCertBench.ELECWALK.Program

/-!
# BACKTRACK: one round, its calls, and the accept formula

* `eval_roundProgram`: a round evaluates as ELECWALK's `phaseProgram` with the single box `U_B U_A`
  (controlled `R_A` then controlled `R_B` is controlled `R_B R_A`).
* `calls_A`, `calls_B`, `queries_round`: a round calls controlled `R_A` and controlled `R_B` `2^s − 1`
  times each and makes no other call.
* `walkOp`: `R_B R_A` as JORDANROT's `reflProd (Π_B) (Π_A)`; `box_walk`: the box `U_B U_A` acts as it.
* `accept_formula`: on an orthonormal eigenbasis of the walk, the probability of the estimate `0^s` on
  an encoded vector `χ` is `∑_i |⟨b_i, χ⟩|² |amp(φ_i, 0)|²` (QPE's `Coherent` claim, as in ELECWALK).
-/

namespace QCertBench.BACKTRACK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE QCertBench.JORDANROT QCertBench.EFFGAP
open Matrix

universe u

set_option linter.unusedSectionVars false

noncomputable section

/-! ## The round as ELECWALK's program -/

section Eval

variable {s q : ℕ}

lemma eval_ctrlStep (UA UB : Op q) (j : Fin s) :
    Program.eval (reflBoxes UA UB) (ctrlStep s q j) =
      embed (devWires s q j) (controlled (UB * UA)) := by
  show (1 * embed (devWires s q j) (controlled UB)) * embed (devWires s q j) (controlled UA) = _
  rw [one_mul, ← embed_mul, controlled_mul]

lemma eval_powerBlock (UA UB : Op q) (j : Fin s) (m : ℕ) :
    Program.eval (reflBoxes UA UB) ((List.replicate m (ctrlStep s q j)).flatten : ReflProgram s q) =
      embed (devWires s q j) (controlled ((UB * UA) ^ m)) := by
  induction m with
  | zero => simp only [List.replicate_zero, List.flatten_nil, pow_zero, controlled_one, embed_one]; rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, AA.Program.eval_append, ih, eval_ctrlStep,
      ← embed_mul, controlled_mul, pow_succ]

lemma eval_flatMap (UA UB : Op q) (L : List (Fin s)) :
    Program.eval (reflBoxes UA UB)
        (L.flatMap fun j : Fin s => (List.replicate (2 ^ (j : ℕ)) (ctrlStep s q j)).flatten :
          ReflProgram s q) =
      Program.eval (fun _ => UB * UA)
        (L.flatMap fun j : Fin s => List.replicate (2 ^ (j : ℕ)) (ELECWALK.ctrlWalk s q j) :
          ELECWALK.WalkProgram s q) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, AA.Program.eval_append, AA.Program.eval_append, ih,
      eval_powerBlock, ELECWALK.eval_replicate]

/-- A round evaluates as ELECWALK's `phaseProgram` with the box `U_B U_A`. -/
theorem eval_roundProgram (UA UB : Op q) :
    Program.eval (reflBoxes UA UB) (roundProgram s q) =
      Program.eval (fun _ => UB * UA) (ELECWALK.phaseProgram s q) := by
  rw [roundProgram, ELECWALK.phaseProgram, AA.Program.eval_append, AA.Program.eval_append,
    AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_ofCircuit,
    AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit, AA.Program.eval_ofCircuit, eval_flatMap]

theorem run_roundProgram (UA UB : Op q) (φ : State (s + q)) :
    (roundProgram s q).run (reflBoxes UA UB) φ =
      (ELECWALK.phaseProgram s q).run (fun _ => UB * UA) φ := by
  rw [Program.run, Program.run, eval_roundProgram]

end Eval

/-! ## The calls of one round -/

section Count

variable {s q : ℕ}

lemma count_roundProgram (p : ∀ k, QSym Refl (fun _ => q) (fun _ => ⟨false, true⟩) k → Bool)
    (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false) (c : ℕ)
    (hc : ∀ j : Fin s, Circuit.count p (ctrlStep s q j) = c) :
    Circuit.count p (roundProgram s q) = (2 ^ s - 1) * c := by
  have hleft : ∀ C : Circuit Gate (s + q),
      Circuit.count p (Program.ofCircuit C : ReflProgram s q) = 0 :=
    fun C => AA.count_ofCircuit p hp C
  have hmid : ∀ L : List (Fin s),
      Circuit.count p (L.flatMap fun j : Fin s =>
        (List.replicate (2 ^ (j : ℕ)) (ctrlStep s q j)).flatten : ReflProgram s q) =
        (L.map fun j : Fin s => 2 ^ (j : ℕ)).sum * c := by
    intro L
    induction L with
    | nil => simp [Circuit.count]
    | cons j L ih =>
      rw [List.flatMap_cons, AA.count_append, ih, AA.count_flatten_replicate, hc, List.map_cons,
        List.sum_cons]
      ring
  rw [roundProgram, AA.count_append, AA.count_append, hleft, hleft, hmid, zero_add, add_zero,
    ← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) s]
  have h := ELECWALK.sum_pow_two s
  congr 1
  omega

/-- A round calls controlled `R_A` `2^s − 1` times. -/
theorem calls_A : (roundProgram s q).calls Refl.A Call.ctrl = 2 ^ s - 1 := by
  rw [Program.calls, count_roundProgram _ (fun _ _ => rfl) 1 (fun _ => rfl), mul_one]

/-- A round calls controlled `R_B` `2^s − 1` times. -/
theorem calls_B : (roundProgram s q).calls Refl.B Call.ctrl = 2 ^ s - 1 := by
  rw [Program.calls, count_roundProgram _ (fun _ _ => rfl) 1 (fun _ => rfl), mul_one]

/-- A round makes `2(2^s − 1)` calls in all. -/
theorem queries_round : (roundProgram s q).queries = 2 * (2 ^ s - 1) := by
  rw [Program.queries, count_roundProgram _ (fun _ _ => rfl) 2 (fun _ => rfl), mul_comm]

end Count

/-! ## The walk and the accept formula -/

section Formula

variable {V : Type u} [Fintype V] {root : V} {parent : V → V} {depth : V → ℕ}

variable (root parent depth) in
/-- `R_B R_A`, with `R_A` first. -/
def walkOp (n : ℕ) (M : Finset V) : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  reflProd (projB root parent depth n M) (projA root parent depth n M)

lemma walkOp_apply (n : ℕ) (M : Finset V) (v : EuclideanSpace ℂ V) :
    walkOp root parent depth n M v = reflB root parent depth n M (reflA root parent depth n M v) := by
  rw [walkOp, reflProd, ContinuousLinearMap.mul_apply, reflA_eq, reflB_eq]

lemma walkOp_inner (ht : IsRootedTree root parent depth) (n : ℕ) (M : Finset V)
    (x y : EuclideanSpace ℂ V) :
    ⟪walkOp root parent depth n M x, walkOp root parent depth n M y⟫_ℂ = ⟪x, y⟫_ℂ :=
  reflProd_inner (projA_isStarProjection ht n M) (projB_isStarProjection ht n M) x y

variable {q : ℕ} {enc : V ↪ Qubits q}

/-- The box `U_B U_A` is a unitary that acts as the walk on the encoded space. -/
lemma box_walk {n : ℕ} {M : Finset V} {UA UB : Op q}
    (hA : IsReflBox (reflA root parent depth n M) enc UA)
    (hB : IsReflBox (reflB root parent depth n M) enc UB) :
    UB * UA ∈ unitaryGroup (Qubits q) ℂ ∧
      ∀ v, act (UB * UA) (encode enc v) = encode enc (walkOp root parent depth n M v) := by
  refine ⟨mul_mem hB.1 hA.1, fun v => ?_⟩
  rw [act_mul, ContinuousLinearMap.mul_apply, hA.2, hB.2, walkOp_apply]

lemma encode_sum {ι : Type*} (t : Finset ι) (c : ι → ℂ) (v : ι → EuclideanSpace ℂ V) :
    encode enc (∑ i ∈ t, c i • v i) = ∑ i ∈ t, c i • encode enc (v i) := by
  have h := map_sum (encodeL enc) (fun i => c i • v i) t
  simp only [map_smul, encodeL_apply] at h
  exact h

lemma encode_eq_sum {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ V))
    (χ : EuclideanSpace ℂ V) : encode enc χ = ∑ i, ⟪b i, χ⟫_ℂ • encode enc (b i) := by
  conv_lhs => rw [← b.sum_repr' χ]
  exact encode_sum _ _ _

/-- **The estimate `0^s` on an encoded vector**, for a box `W` that acts on the encoded space as an
operator `U` with an orthonormal eigenbasis `b`, phases `θ`. -/
theorem accept_formula (s : ℕ) {W : Op q} {U : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
    (hW : W ∈ unitaryGroup (Qubits q) ℂ) (hWU : ∀ v, act W (encode enc v) = encode enc (U v))
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ V)} {θ : Fin m → ℝ}
    (hb : IsPhaseEigenbasis U b θ) (χ : EuclideanSpace ℂ V) :
    prob (measProj (Fin.castAddEmb q))
        ((ELECWALK.phaseProgram s q).run (fun _ => W) (tensor (ket 0) (encode enc χ))) 0 =
      ∑ i, ‖⟪b i, χ⟫_ℂ‖ ^ 2 * ‖amp s (ELECWALK.phaseOf (θ i)) 0‖ ^ 2 := by
  have heig : ∀ i ∈ (Finset.univ : Finset (Fin m)), act W (encode enc (b i)) =
      Complex.exp (2 * Real.pi * Complex.I * (ELECWALK.phaseOf (θ i) : ℝ)) • encode enc (b i) := by
    intro i _
    rw [hWU, (hb i).2, encode_smul, ELECWALK.exp_phaseOf]
  have hcoh := coherent s q W (fun j : Fin s => controlled (W ^ 2 ^ (j : ℕ))) Finset.univ
    (fun i => encode enc (b i)) (fun i => ELECWALK.phaseOf (θ i)) (fun i => ⟪b i, χ⟫_ℂ) hW
    (fun _ => rfl) heig (fun i _ => ELECWALK.phaseOf_mem (hb i).1)
  rw [← encode_eq_sum b χ] at hcoh
  rw [AA.Program.run_eq, ELECWALK.eval_phaseProgram, ← AA.Program.run_eq, hcoh, prob, map_sum]
  have hterm : ∀ i, measProj (Fin.castAddEmb q) (0 : Qubits s)
      (⟪b i, χ⟫_ℂ • tensor (∑ x : Qubits s, amp s (ELECWALK.phaseOf (θ i)) (toNat x) • ket x)
        (encode enc (b i))) =
      (⟪b i, χ⟫_ℂ * amp s (ELECWALK.phaseOf (θ i)) 0) • tensor (ket 0) (encode enc (b i)) := by
    intro i
    rw [map_smul, measProj_tensor, sum_smul_ket_apply, ELECWALK.toNat_zero, tensor_smul_left,
      smul_smul]
  simp_rw [hterm]
  rw [← tensor_sum_smul_right, norm_tensor, norm_ket, one_mul]
  rw [← encode_sum, norm_encode, norm_sum_sq b.orthonormal]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]

/-- The probability that a round accepts, as a sum over an eigenbasis of the walk. -/
theorem roundProb_formula (s n : ℕ) (M : Finset V)
    {UA UB : Op q} (hA : IsReflBox (reflA root parent depth n M) enc UA)
    (hB : IsReflBox (reflB root parent depth n M) enc UB)
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ V)} {θ : Fin m → ℝ}
    (hb : IsPhaseEigenbasis (walkOp root parent depth n M) b θ) :
    roundProb s q enc root UA UB 0 =
      ∑ i, ‖⟪b i, bvec root⟫_ℂ‖ ^ 2 * ‖amp s (ELECWALK.phaseOf (θ i)) 0‖ ^ 2 := by
  rw [roundProb, run_roundProgram]
  exact accept_formula s (box_walk hA hB).1 (box_walk hA hB).2 hb _

end Formula

end

end QCertBench.BACKTRACK
