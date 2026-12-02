import QCertBench.PATTERNSEM.Statement
import QCertBench.OPENGRAPH.Main
import QCertBench.PATTERN.Main

/-!
# PATTERNSEM: runs in coordinates

Proof module (not part of the frozen statement). The steps of a run on basis labels
(`step_N_apply`, `step_E_apply`, `step_M_apply`, `step_X_apply`, `step_Z_apply`), the unfolding of
runs (`run_nil_apply`, `run_cons_apply`) and of branch maps (`branchMap_apply_eq`, `castReg_apply`),
matrices of linear maps between registers (`linMat_*`), sums and equalities of labels of a register
with one qubit, and the `(X, Y)` plane in coordinates. Later items compute concrete runs with these:
rewrite at the top level with `rw` (`simp` does not rewrite a vector under `WithLp.ofLp`), then the
`step_*_apply` lemmas under binders with `simp only`.
-/

namespace QCertBench.PATTERNSEM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY QCertBench.VREG
  QCertBench.GRAPHSTATE QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.CPTP
open scoped InnerProductSpace

noncomputable section

/-! ## Runs in coordinates -/

section Steps

variable {Q : Type*} [DecidableEq Q]

lemma run_nil_apply (σ : Q → Fin 2) (S : Finset Q) (v : Reg S) : run σ [] S v = v :=
  rfl

lemma run_cons_apply (σ : Q → Fin 2) (c : Cmd Q) (l : List (Cmd Q)) (S : Finset Q) (v : Reg S) :
    run σ (c :: l) S v = run σ l (nextLive c S) (step σ c S v) :=
  rfl

/-- `N_i` in coordinates: `(q ⊗ |+⟩_i)(z) = q(z without i) / √2`. -/
lemma step_N_apply (σ : Q → Fin 2) {i : Q} {S : Finset Q} (hi : i ∉ S) (v : Reg S)
    (z : VQubits {a // a ∈ insert i S}) :
    step σ (.N i) S v z =
      v (fun a => z ⟨a.1, Finset.mem_insert_of_mem a.2⟩) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp only [step, hi, not_false_eq_true, ↓reduceDIte]
  rfl

/-- `E_ij` in coordinates: the phase `-1` when both bits are `1`. -/
lemma step_E_apply (σ : Q → Fin 2) {i j : Q} (hij : i ≠ j) {S : Finset Q} (hi : i ∈ S)
    (hj : j ∈ S) (v : Reg S) (z : VQubits {a // a ∈ S}) :
    step σ (.E i j hij) S v z =
      (if z ⟨i, hi⟩ = 1 ∧ z ⟨j, hj⟩ = 1 then (-1 : ℂ) else 1) * v z := by
  simp only [step, hi, hj, and_self, ↓reduceDIte]
  show vact (cz (V := {a // a ∈ S}) ⟨i, hi⟩ ⟨j, hj⟩) v z = _
  rw [vact_apply, Finset.sum_eq_single z]
  · simp [cz]
  · intro y _ hy
    simp [cz, Matrix.diagonal_apply, Ne.symm hy]
  · simp

/-- A measurement in coordinates: `(⟨b|_i q)(x) = Σ_c conj(b(c)) q(x, c_i)`, with `b` the plane
basis vector at the dependent angle for the outcome `σ i`. -/
lemma step_M_apply (σ : Q → Fin 2) {i : Q} (p : Plane) (α : ℝ) (s t : Signal Q) {S : Finset Q}
    (hi : i ∈ S) (v : Reg S) (x : VQubits {a // a ∈ S.erase i}) :
    step σ (.M i p α s t) S v x =
      ∑ c : Fin 2,
        starRingEnd ℂ (ketPlane p (planeAngle p α (s.eval σ) (t.eval σ)) (σ i) ![c]) *
          v (fun a => if h : a.1 ∈ S.erase i then x ⟨a.1, h⟩ else c) := by
  simp only [step, hi, ↓reduceDIte]
  show braR _ (relabel (addQubitEquiv (S := S.erase i) (T := S) (Finset.notMem_erase i S)
    (Finset.insert_erase hi).symm).symm v) x = _
  rw [braR_apply, sum_qubits_one]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [relabel_apply, starRingEnd_apply]
  refine congrArg (star _ * ·) (congrArg (WithLp.ofLp v) (funext fun a => ?_))
  by_cases h : a.1 ∈ S.erase i
  · have hne : a.1 ≠ i := (Finset.mem_erase.1 h).1
    simp [h, hne, addQubitEquiv]
  · have heq : a.1 = i := by_contra fun hne => h (Finset.mem_erase.2 ⟨hne, a.2⟩)
    simp [h, heq, addQubitEquiv]


/-- `X_i^s` in coordinates: the bit of `i` is flipped when the signal is `1`. -/
lemma step_X_apply (σ : Q → Fin 2) {i : Q} (s : Signal Q) {S : Finset Q} (hi : i ∈ S)
    (v : Reg S) (z : VQubits {a // a ∈ S}) :
    step σ (.X i s) S v z = v (Function.update z ⟨i, hi⟩ (z ⟨i, hi⟩ + s.eval σ)) := by
  simp only [step, hi, ↓reduceDIte]
  show vact (onSite (V := {a // a ∈ S}) ⟨i, hi⟩ (pauliXMat ^ (s.eval σ : ℕ))) v z = _
  rw [vact_apply]
  have key : ∀ y : VQubits {a // a ∈ S},
      onSite (V := {a // a ∈ S}) ⟨i, hi⟩ (pauliXMat ^ (s.eval σ : ℕ)) z y * v y =
        if y = Function.update z ⟨i, hi⟩ (z ⟨i, hi⟩ + s.eval σ) then v y else 0 := by
    intro y
    rw [onSite_apply]
    generalize hk : s.eval σ = k
    by_cases h : ∀ b, b ≠ (⟨i, hi⟩ : {a // a ∈ S}) → z b = y b
    · have hy : y = Function.update z ⟨i, hi⟩ (y ⟨i, hi⟩) := by
        funext b
        by_cases hb : b = ⟨i, hi⟩
        · subst hb
          simp
        · simp [Function.update, hb, h b hb]
      rw [if_pos h]
      have hiff : y = Function.update z ⟨i, hi⟩ (z ⟨i, hi⟩ + k) ↔
          y ⟨i, hi⟩ = z ⟨i, hi⟩ + k := by
        constructor
        · intro he
          rw [he]
          simp
        · intro he
          rw [hy, he]
      have hX : ∀ a b : Fin 2, (pauliXMat ^ (k : ℕ)) a b = if b = a + k then 1 else 0 := by
        intro a b
        fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [pauliXMat]
      rw [hX]
      by_cases hd : y ⟨i, hi⟩ = z ⟨i, hi⟩ + k
      · rw [if_pos hd, if_pos (hiff.2 hd), one_mul]
      · rw [if_neg hd, if_neg fun h' => hd (hiff.1 h'), zero_mul]
    · rw [if_neg h]
      have : y ≠ Function.update z ⟨i, hi⟩ (z ⟨i, hi⟩ + k) := by
        rintro rfl
        exact h fun b hb => by simp [Function.update, hb]
      rw [if_neg this, zero_mul]
  rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_ite_eq' Finset.univ]
  simp

/-- The identification of two equal registers in coordinates. -/
lemma castReg_apply {S T : Finset Q} (h : S = T) (v : Reg S) (y : VQubits {a // a ∈ T}) :
    castReg S T v y = v (fun a => y ⟨a.1, h ▸ a.2⟩) := by
  subst h
  rw [castReg, dif_pos rfl]
  rfl

/-- A linear map between registers is determined by its values on basis states. -/
lemma linearMap_ext_vket {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {f g : VState A →ₗ[ℂ] VState B} (h : ∀ x, f (vket x) = g (vket x)) : f = g := by
  ext v y
  rw [eq_sum_vket v]
  simp only [map_sum, map_smul, h]

/-- A linear map between registers is determined by its matrix. -/
lemma linMat_injective {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {f g : VState A →ₗ[ℂ] VState B} (h : linMat f = linMat g) : f = g :=
  linearMap_ext_vket fun x => by
    ext y
    exact congrFun (congrFun h y) x

/-- The image of a vector under a linear map, by the matrix. -/
lemma apply_eq_sum_linMat {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (f : VState A →ₗ[ℂ] VState B) (q : VState A) (y : VQubits B) :
    f q y = ∑ x, linMat f y x * q x := by
  conv_lhs => rw [eq_sum_vket q]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, linMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- `M |q⟩⟨q| M† = |Mq⟩⟨Mq|` for the matrix `M` of a linear map. -/
lemma linMat_mul_ketbra {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (f : VState A →ₗ[ℂ] VState B) (q : VState A) :
    linMat f * ketbra q * (linMat f)ᴴ = ketbra (f q) := by
  ext y y'
  simp only [Matrix.mul_apply, ketbra, Matrix.of_apply, conjTranspose_apply,
    apply_eq_sum_linMat f q, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  simp only [RCLike.star_def]
  ring

/-- Branch maps through any list equal to the run's command list. -/
lemma branchMap_apply_eq {P : Pattern Q} {l : List (Cmd Q)} (h : runCmds P = l)
    (s : Outcomes P) (v : Reg P.I) :
    branchMap P s v = castReg (liveAfter l P.I) P.O (run (outcomeMap P s) l P.I v) := by
  subst h
  rfl

/-- A sum over the labels of a register with one qubit. -/
lemma sum_labels_single {T : Finset Q} {i : Q} (hi : i ∈ T) (hT : ∀ a ∈ T, a = i)
    {M : Type*} [AddCommMonoid M] (f : VQubits {a // a ∈ T} → M) :
    ∑ w, f w = ∑ c : Fin 2, f (fun _ => c) := by
  have hw : ∀ w : VQubits {a // a ∈ T}, w = fun _ => w ⟨i, hi⟩ := fun w =>
    funext fun a => by rw [show a = ⟨i, hi⟩ from Subtype.ext (hT a.1 a.2)]
  refine Fintype.sum_equiv ⟨fun w => w ⟨i, hi⟩, fun c _ => c, fun w => (hw w).symm,
    fun c => rfl⟩ _ _ fun w => ?_
  conv_lhs => rw [hw w]
  rfl

/-- Two labels of a register with one qubit are equal when their bits are. -/
lemma label_eq_iff {T : Finset Q} {i : Q} (hi : i ∈ T) (hT : ∀ a ∈ T, a = i)
    (y w : VQubits {a // a ∈ T}) : y = w ↔ y ⟨i, hi⟩ = w ⟨i, hi⟩ := by
  refine ⟨fun h => h ▸ rfl, fun h => funext fun a => ?_⟩
  rw [show a = ⟨i, hi⟩ from Subtype.ext (hT a.1 a.2)]
  exact h

end Steps

/-! ## The plane basis `|±_{π/2,β}⟩` in coordinates -/

lemma ketTP_apply (θ φ : ℝ) (b c : Fin 2) :
    ketTP θ φ b ![c] =
      if b = 0 then (if c = 0 then ((Real.cos (θ / 2) : ℝ) : ℂ)
        else Complex.exp ((φ : ℂ) * Complex.I) * ((Real.sin (θ / 2) : ℝ) : ℂ))
      else (if c = 0 then ((Real.sin (θ / 2) : ℝ) : ℂ)
        else -(Complex.exp ((φ : ℂ) * Complex.I) * ((Real.cos (θ / 2) : ℝ) : ℂ))) := by
  fin_cases b <;> fin_cases c <;> simp [ketTP, ket]

lemma sqrt_two_div_two : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [this]
  push_cast
  rfl

/-- `⟨b_β|c⟩` in the `(X, Y)` plane: `(1/√2) ((-1)^b e^{-iβ})^c`. -/
lemma star_ketPlane_XY (β : ℝ) (b c : Fin 2) :
    starRingEnd ℂ (ketPlane .XY β b ![c]) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (-(β : ℂ) * Complex.I)) ^ (c : ℕ) := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  simp only [ketPlane, ketTP_apply, h4, Real.cos_pi_div_four, Real.sin_pi_div_four,
    sqrt_two_div_two]
  fin_cases b <;> fin_cases c <;> simp [← Complex.exp_conj, mul_comm]

lemma sqrt_two_inv_mul_self : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

lemma sqrt_two_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
  rw [sq, sqrt_two_inv_mul_self]


lemma planeAngle_zero_zero (p : Plane) (α : ℝ) : planeAngle p α 0 0 = α :=
  rfl

lemma eval_zero {Q : Type*} [DecidableEq Q] (σ : Q → Fin 2) : (Signal.zero : Signal Q).eval σ = 0 := by
  simp [Signal.eval, Signal.zero]

lemma eval_out {Q : Type*} [DecidableEq Q] (σ : Q → Fin 2) (i : Q) : (Signal.out i).eval σ = σ i := by
  simp [Signal.eval, Signal.out]

/-- `Z_i^s` in coordinates: the phase `(-1)^{s z_i}`. -/
lemma step_Z_apply {Q : Type*} [DecidableEq Q] (σ : Q → Fin 2) {i : Q} (s : Signal Q)
    {S : Finset Q} (hi : i ∈ S) (v : Reg S) (z : VQubits {a // a ∈ S}) :
    step σ (.Z i s) S v z = (-1 : ℂ) ^ ((s.eval σ : ℕ) * (z ⟨i, hi⟩ : ℕ)) * v z := by
  simp only [step, hi, ↓reduceDIte]
  show vact (onSite (V := {a // a ∈ S}) ⟨i, hi⟩ (pauliZMat ^ (s.eval σ : ℕ))) v z = _
  rw [vact_apply, Finset.sum_eq_single z]
  · rw [onSite_apply, if_pos fun _ _ => rfl]
    generalize s.eval σ = k
    generalize z ⟨i, hi⟩ = b
    fin_cases k <;> fin_cases b <;> simp [pauliZMat]
  · intro y _ hy
    rw [onSite_apply]
    by_cases h : ∀ b, b ≠ (⟨i, hi⟩ : {a // a ∈ S}) → z b = y b
    · rw [if_pos h]
      have hzy : z ⟨i, hi⟩ ≠ y ⟨i, hi⟩ := fun he => hy (funext fun b => by
        by_cases hb : b = ⟨i, hi⟩
        · rw [hb, he]
        · exact (h b hb).symm)
      generalize s.eval σ = k at *
      generalize z ⟨i, hi⟩ = b at hzy
      generalize y ⟨i, hi⟩ = b' at hzy
      fin_cases k <;> fin_cases b <;> fin_cases b' <;> simp_all [pauliZMat]
    · rw [if_neg h, zero_mul]
  · simp

/-- In the `(X, Y)` plane the dependent angle is DKP07's `(-1)^s α + tπ` (item `PATTERN`'s
`depAngle`). -/
lemma planeAngle_XY (α : ℝ) (s t : Fin 2) : planeAngle .XY α s t = depAngle α s t := by
  fin_cases s <;> fin_cases t <;> simp [planeAngle, actX, actZ, depAngle]

end

end QCertBench.PATTERNSEM
