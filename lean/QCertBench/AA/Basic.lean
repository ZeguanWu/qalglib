import QCertBench.AA.Statement
import QCertBench.CIRCUIT.Main
import QCertBench.ROT2.Main

/-!
# AA: basic facts about the definitions

The good subspace and its projection (a diagonal matrix), the success probability as `‖P_K φ‖²`,
the action of `S_χ`, `S₀` and the oracles on basis states, and how programs evaluate.
-/

namespace QCertBench.AA

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {n : ℕ}

/-! ## States -/

lemma act_sub (U V : Op n) : act (U - V) = act U - act V :=
  map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) U V

lemma act_neg (U : Op n) : act (-U) = -act U :=
  map_neg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) U

lemma act_pow (U : Op n) (m : ℕ) : act (U ^ m) = act U ^ m :=
  map_pow (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) U m

lemma inner_ket_left (x : Qubits n) (φ : State n) : ⟪ket x, φ⟫_ℂ = φ x := by
  rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul]

lemma inner_ket_right (φ : State n) (x : Qubits n) : ⟪φ, ket x⟫_ℂ = conj (φ x) := by
  rw [ket, EuclideanSpace.inner_single_right, one_mul]

/-- `|a⟩⟨a| φ = φ_a |a⟩`. -/
lemma act_proj (a : Qubits n) (φ : State n) : act (proj a) φ = φ a • ket a := by
  ext x
  rw [act_apply, PiLp.smul_apply, ket_apply]
  simp only [proj, single_apply]
  by_cases h : x = a
  · subst h
    simp
  · rw [ite_eq_right h, smul_zero]
    exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm h]

/-! ## The good subspace -/

lemma ket_mem_goodSub {χ : Qubits n → Fin 2} {x : Qubits n} (h : χ x = 1) :
    ket x ∈ goodSub χ :=
  Submodule.subset_span ⟨x, h, rfl⟩

/-- A vector whose good coordinates vanish is bad. -/
lemma mem_goodSub_orthogonal {χ : Qubits n → Fin 2} {φ : State n}
    (h : ∀ x, χ x = 1 → φ x = 0) : φ ∈ (goodSub χ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    rw [inner_ket_left, h x hx]
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

lemma ket_mem_goodSub_orthogonal {χ : Qubits n → Fin 2} {x : Qubits n} (h : χ x ≠ 1) :
    ket x ∈ (goodSub χ)ᗮ :=
  mem_goodSub_orthogonal fun y hy => by
    rw [ket_apply, ite_eq_right]
    rintro rfl
    exact h hy

/-- The good coordinates of a bad vector vanish. -/
lemma apply_eq_zero_of_mem_orthogonal {χ : Qubits n → Fin 2} {φ : State n}
    (hφ : φ ∈ (goodSub χ)ᗮ) {x : Qubits n} (hx : χ x = 1) : φ x = 0 := by
  rw [← inner_ket_left]
  exact (Submodule.mem_orthogonal _ _).1 hφ _ (ket_mem_goodSub hx)

/-- The diagonal matrix that keeps the good coordinates. -/
def goodMat (χ : Qubits n → Fin 2) : Op n :=
  diagonal fun x => if χ x = 1 then 1 else 0

lemma act_goodMat_apply (χ : Qubits n → Fin 2) (φ : State n) (x : Qubits n) :
    act (goodMat χ) φ x = if χ x = 1 then φ x else 0 := by
  rw [act_apply]
  simp only [goodMat, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  split_ifs <;> simp

lemma act_goodMat_mem (χ : Qubits n → Fin 2) (φ : State n) :
    act (goodMat χ) φ ∈ goodSub χ := by
  rw [← Submodule.orthogonal_orthogonal (goodSub χ), Submodule.mem_orthogonal]
  intro w hw
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [act_goodMat_apply]
  split_ifs with hx
  · rw [apply_eq_zero_of_mem_orthogonal hw hx, inner_zero_left]
  · exact inner_zero_right _

/-- The projection onto the good subspace keeps the good coordinates. -/
lemma starProjection_goodSub_apply (χ : Qubits n → Fin 2) (φ : State n) :
    (goodSub χ).starProjection φ = act (goodMat χ) φ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (act_goodMat_mem χ φ) fun w hw => ?_
  refine Submodule.inner_left_of_mem_orthogonal hw (mem_goodSub_orthogonal fun x hx => ?_)
  rw [PiLp.sub_apply, act_goodMat_apply, ite_eq_left hx, sub_self]

lemma starProjection_goodSub (χ : Qubits n → Fin 2) :
    (goodSub χ).starProjection = act (goodMat χ) :=
  ContinuousLinearMap.ext (starProjection_goodSub_apply χ)

/-! ## The probability of a good outcome -/

/-- Measuring all wires gives the label `a` with probability `|φ_a|²`. -/
lemma prob_measProj_refl (φ : State n) (a : Qubits n) :
    prob (measProj (Function.Embedding.refl (Fin n))) φ a = ‖φ a‖ ^ 2 := by
  rw [(register_measurement n n _).2 φ a]
  have h : Finset.univ.filter (fun x : Qubits n => x ∘ (Function.Embedding.refl (Fin n)) = a) =
      {a} := by
    ext x
    simp [Function.comp_def]
  rw [h, Finset.sum_singleton]

lemma goodProb_eq_sum (χ : Qubits n → Fin 2) (φ : State n) :
    goodProb χ φ = ∑ x ∈ Finset.univ.filter (fun x => χ x = 1), ‖φ x‖ ^ 2 :=
  Finset.sum_congr rfl fun x _ => prob_measProj_refl φ x

/-- The probability of a good outcome is `‖P_K φ‖²`, item `ROT2`'s `succProb`. -/
lemma goodProb_eq_succProb (χ : Qubits n → Fin 2) (φ : State n) :
    goodProb χ φ = ROT2.succProb (goodSub χ) φ := by
  rw [goodProb_eq_sum, ROT2.succProb, ROT2.good, starProjection_goodSub_apply,
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [act_goodMat_apply]
  split_ifs <;> simp

lemma goodProb_nonneg (χ : Qubits n → Fin 2) (φ : State n) : 0 ≤ goodProb χ φ := by
  rw [goodProb_eq_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ## The oracles and `S₀` -/

lemma phaseOracle_eq (χ : Qubits n → Fin 2) : phaseOracle χ = 1 - (2 : ℂ) • goodMat χ := by
  ext x y
  simp only [phaseOracle, goodMat, diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    rcases Fin.exists_fin_two.mp ⟨χ x, rfl⟩ with h0 | h1
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num
  · simp [h]

/-- `S_χ` is the reflection `R_K = I − 2P_K` of the good subspace. -/
lemma act_phaseOracle (χ : Qubits n → Fin 2) :
    act (phaseOracle χ) = ROT2.reflSub (goodSub χ) := by
  rw [phaseOracle_eq, act_sub, act_one, act_smul, ROT2.reflSub, starProjection_goodSub]

lemma act_phaseOracle_ket (f : Qubits n → Fin 2) (i : Qubits n) :
    act (phaseOracle f) (ket i) = ((-1 : ℂ) ^ (f i : ℕ)) • ket i := by
  ext x
  rw [act_ket, PiLp.smul_apply, ket_apply]
  simp only [phaseOracle, diagonal_apply]
  by_cases h : x = i
  · subst h
    simp
  · simp [h]

/-- For a unitary `U`, `U S₀ U† = I − 2|ψ⟩⟨ψ|` with `ψ = U|0⟩` (block `refl`). -/
lemma act_conj_refl0 {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    act (U * refl0 n * Uᴴ) = ROT2.reflState (act U (ket 0)) := by
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hU
  have h : U * refl0 n * Uᴴ = 1 - (2 : ℂ) • (U * proj 0 * Uᴴ) := by
    rw [refl0, mul_sub, sub_mul, mul_one, hUU, mul_smul_comm, smul_mul_assoc]
  refine ContinuousLinearMap.ext fun φ => ?_
  rw [ROT2.reflState_apply, h, act_sub, act_one, act_smul, _root_.sub_apply, one_apply_eq_self,
    _root_.smul_apply, act_mul, act_mul]
  change φ - (2 : ℂ) • act U (act (proj 0) (act Uᴴ φ)) = _
  rw [act_proj, map_smul, ← inner_ket_left, ← star_act, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-! ## Programs -/

section Programs

variable {ι : Type} {size : ι → ℕ} {acc : ι → Access}

lemma Program.eval_nil (U : ∀ i, Op (size i)) :
    Program.eval U ([] : Program ι size acc n) = 1 :=
  rfl

lemma Program.eval_cons (U : ∀ i, Op (size i)) (i : Instr (QSym ι size acc) n)
    (P : Program ι size acc n) :
    Program.eval U (i :: P) = Program.eval U P * i.eval (interp U) :=
  rfl

lemma Program.eval_append (U : ∀ i, Op (size i)) (P₁ P₂ : Program ι size acc n) :
    Program.eval U (P₁ ++ P₂) = Program.eval U P₂ * Program.eval U P₁ :=
  Circuit.eval_append _ P₁ P₂

lemma Program.eval_flatten_replicate (U : ∀ i, Op (size i)) (P : Program ι size acc n) (m : ℕ) :
    Program.eval U (List.replicate m P).flatten = Program.eval U P ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, Program.eval_append, ih, pow_succ]

lemma Program.eval_ofCircuit (U : ∀ i, Op (size i)) (C : Circuit Gate n) :
    Program.eval U (Program.ofCircuit C : Program ι size acc n) =
      Circuit.eval (fun _ g => g.mat) C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    show Program.eval U (Program.ofCircuit C) * _ = Circuit.eval _ C * _
    rw [ih]
    rfl

lemma Program.run_eq (U : ∀ i, Op (size i)) (P : Program ι size acc n) (φ : State n) :
    Program.run U P φ = act (Program.eval U P) φ :=
  rfl

end Programs

end

end QCertBench.AA
