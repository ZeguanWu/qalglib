import QCertBench.CLIFFORDROUND.Lemma14
import QCertBench.PATCOMPOSE.Channel
import QCertBench.PATTERNSEM.Main

/-!
# CLIFFORDROUND: a Pauli frame through a run (DKP07 Theorem 4, the "if" direction)

DKP07's proof (pp. 25–26) pushes a Pauli correction `C_i` on an input through the standard pattern:
through the entanglements (the `EC` rules), through the measurements ("using equations (15), (16),
and the extended calculus to eliminate the remaining Z-actions", which gives "constant shifts"
of the outcomes), and through the corrections ("a further constant correction obtained by signal
shifting `C_𝒫` with `S`"). Here this is done on item PATTERNSEM's runs, in coordinates.

* `frame S x z` is the Pauli operator `X^x Z^z` on the register of the live set `S` (`x`, `z` are
  given on all qubits; only their values on `S` matter): `(X^x Z^z v)(y) = (-1)^{z·(y+x)} v(y + x)`.
* Each command moves the frame (`step_N_frame`, `step_E_frame`, `step_M_frame`, `step_X_frame`,
  `step_Z_frame`): `N_i` extends it by the identity, `E_ij` adds `Z_j` to `X_i` and `Z_i` to `X_j`
  (with a sign), an independent `M^x` or `M^y` measurement of `i` absorbs the frame on `i` into a
  constant flip of its outcome and a phase, and a correction commutes with the frame up to a sign
  and adds the constant difference of its signal to the frame.
* `frame_run`: along a run with independent `M^x`, `M^y` measurements, a frame before the run is a
  frame after the run, up to a phase, with the outcome map shifted by constants on the measured
  qubits. For a valid pattern this gives `A_𝐬 F = c_𝐬 F' A_{τ 𝐬}` for a bijection `τ` of the outcome
  strings (`branchMap_frame`), so `[[𝒫]](F ρ F†) = F' [[𝒫]](ρ) F'†` (`realize_frame`).
-/

namespace QCertBench.CLIFFORDROUND

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.PATTERN
  QCertBench.PATTERNSEM QCertBench.STANDARD QCertBench.SIGNALSHIFT QCertBench.OPENGRAPH
  QCertBench.CPTP QCertBench.PATCOMPOSE
open Fin.CommRing

noncomputable section

/-! ## Signs -/

/-- `(-1)^b`. -/
def sgn (b : Fin 2) : ℂ :=
  (-1) ^ (b : ℕ)

lemma sgn_add (a b : Fin 2) : sgn (a + b) = sgn a * sgn b := by
  fin_cases a <;> fin_cases b <;> simp [sgn]

lemma sgn_zero : sgn 0 = 1 := by
  simp [sgn]

lemma norm_sgn (b : Fin 2) : ‖sgn b‖ = 1 := by
  fin_cases b <;> simp [sgn]

lemma neg_one_pow_val_mul (a b : Fin 2) : (-1 : ℂ) ^ ((a : ℕ) * (b : ℕ)) = sgn (a * b) := by
  fin_cases a <;> fin_cases b <;> simp [sgn]

lemma cz_sign (a b : Fin 2) : (if a = 1 ∧ b = 1 then (-1 : ℂ) else 1) = sgn (a * b) := by
  fin_cases a <;> fin_cases b <;> simp [sgn]

lemma sgn_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

/-! ## The frame -/

variable {Q : Type*} [DecidableEq Q]

/-- A label of the register of `S` as a map on all qubits (`0` off `S`). -/
def glob {S : Finset Q} (y : VQubits {a // a ∈ S}) (b : Q) : Fin 2 :=
  if h : b ∈ S then y ⟨b, h⟩ else 0

lemma glob_mem {S : Finset Q} (y : VQubits {a // a ∈ S}) {b : Q} (h : b ∈ S) :
    glob y b = y ⟨b, h⟩ := by
  simp [glob, h]

/-- `y + x` on the qubits of `S`. -/
def shiftLab {S : Finset Q} (x : Q → Fin 2) (y : VQubits {a // a ∈ S}) : VQubits {a // a ∈ S} :=
  fun a => y a + x a.1

/-- `(-1)^{z · (y + x)}` over the qubits of `S`. -/
def frameSign (S : Finset Q) (x z : Q → Fin 2) (y : VQubits {a // a ∈ S}) : ℂ :=
  sgn (∑ b ∈ S, z b * (glob y b + x b))

/-- The matrix of `X^x Z^z` on the register of `S`: entry `(y, y + x)` is `(-1)^{z·(y+x)}`. -/
def frameMat (S : Finset Q) (x z : Q → Fin 2) : VOp {a // a ∈ S} :=
  Matrix.of fun y w => if w = shiftLab x y then frameSign S x z y else 0

/-- **The Pauli frame** `X^x Z^z` on the register of the live set `S`. -/
def frame (S : Finset Q) (x z : Q → Fin 2) : Reg S →ₗ[ℂ] Reg S :=
  (vact (frameMat S x z)).toLinearMap

lemma frame_apply (S : Finset Q) (x z : Q → Fin 2) (v : Reg S) (y : VQubits {a // a ∈ S}) :
    frame S x z v y = frameSign S x z y * v (shiftLab x y) := by
  show vact (frameMat S x z) v y = _
  rw [vact_apply, Finset.sum_eq_single (shiftLab x y)]
  · simp [frameMat]
  · intro w _ hw
    simp [frameMat, hw]
  · simp

/-- Adding a constant at one qubit of `S` to a sum over `S`. -/
lemma sum_add_single {S : Finset Q} {j : Q} (hj : j ∈ S) (f : Q → Fin 2) (u : Fin 2) :
    ∑ b ∈ S, (f b + if b = j then u else 0) = ∑ b ∈ S, f b + u := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S j (fun _ => u)]
  simp [hj]

/-! ## Commands move the frame -/

lemma step_N_frame (σ : Q → Fin 2) (i : Q) (S : Finset Q) (x z : Q → Fin 2) :
    step σ (.N i) S ∘ₗ frame S x z =
      frame (insert i S) (Function.update x i 0) (Function.update z i 0) ∘ₗ step σ (.N i) S := by
  by_cases hi : i ∈ S
  · have h0 : step σ (.N i) S = 0 := by
      simp only [step, hi, not_true_eq_false, ↓reduceDIte]
    rw [h0, LinearMap.zero_comp, LinearMap.comp_zero]
  · ext v y
    simp only [LinearMap.comp_apply]
    rw [step_N_apply σ hi, frame_apply, frame_apply, step_N_apply σ hi]
    have hlab : shiftLab x (fun a : {a // a ∈ S} => y ⟨a.1, Finset.mem_insert_of_mem a.2⟩) =
        fun a => shiftLab (Function.update x i 0) y ⟨a.1, Finset.mem_insert_of_mem a.2⟩ := by
      funext a
      have hai : a.1 ≠ i := fun h => hi (h ▸ a.2)
      simp [shiftLab, Function.update_of_ne hai]
    have hsign : frameSign S x z (fun a : {a // a ∈ S} => y ⟨a.1, Finset.mem_insert_of_mem a.2⟩) =
        frameSign (insert i S) (Function.update x i 0) (Function.update z i 0) y := by
      unfold frameSign
      rw [Finset.sum_insert hi, Function.update_self, zero_mul, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbi : b ≠ i := fun h => hi (h ▸ hb)
      rw [Function.update_of_ne hbi, Function.update_of_ne hbi, glob_mem _ hb,
        glob_mem _ (Finset.mem_insert_of_mem hb)]
    rw [hlab, hsign, mul_assoc]

/-- The frame after `E_ij`: `X_i` picks up `Z_j` and `X_j` picks up `Z_i`. -/
def eZ (i j : Q) (x z : Q → Fin 2) : Q → Fin 2 :=
  fun a => z a + (if a = i then x j else 0) + (if a = j then x i else 0)

lemma step_E_frame (σ : Q → Fin 2) (i j : Q) (h : i ≠ j) (S : Finset Q) (x z : Q → Fin 2) :
    step σ (.E i j h) S ∘ₗ frame S x z =
      sgn (x i * x j) • (frame S x (eZ i j x z) ∘ₗ step σ (.E i j h) S) := by
  by_cases hij : i ∈ S ∧ j ∈ S
  · ext v y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [step_E_apply σ h hij.1 hij.2, frame_apply, frame_apply, step_E_apply σ h hij.1 hij.2,
      cz_sign, cz_sign]
    have hsum : ∑ b ∈ S, eZ i j x z b * (glob y b + x b) = ∑ b ∈ S, z b * (glob y b + x b) +
        x j * (y ⟨i, hij.1⟩ + x i) + x i * (y ⟨j, hij.2⟩ + x j) := by
      have e1 : ∀ b ∈ S, eZ i j x z b * (glob y b + x b) =
          (z b * (glob y b + x b) + if b = i then x j * (y ⟨i, hij.1⟩ + x i) else 0) +
            if b = j then x i * (y ⟨j, hij.2⟩ + x j) else 0 := by
        intro b hb
        rw [glob_mem _ hb]
        unfold eZ
        by_cases hbi : b = i <;> by_cases hbj : b = j
        · exact absurd (hbi.symm.trans hbj) h
        · subst hbi
          simp only [hbj, ↓reduceIte, add_zero]
          ring
        · subst hbj
          simp only [hbi, ↓reduceIte, add_zero]
          ring
        · simp only [hbi, hbj, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl e1, sum_add_single hij.2, sum_add_single hij.1]
    have key : ∀ a b c d e : Fin 2,
        a * b + e = c * d + (e + d * (a + c) + c * (b + d)) + (a + c) * (b + d) := by
      decide
    unfold frameSign
    rw [hsum]
    simp only [shiftLab]
    calc sgn (y ⟨i, hij.1⟩ * y ⟨j, hij.2⟩) *
          (sgn (∑ b ∈ S, z b * (glob y b + x b)) * v (shiftLab x y))
        = sgn (y ⟨i, hij.1⟩ * y ⟨j, hij.2⟩ + ∑ b ∈ S, z b * (glob y b + x b)) *
            v (shiftLab x y) := by rw [sgn_add]; ring
      _ = sgn (x i * x j + (∑ b ∈ S, z b * (glob y b + x b) + x j * (y ⟨i, hij.1⟩ + x i) +
            x i * (y ⟨j, hij.2⟩ + x j)) + (y ⟨i, hij.1⟩ + x i) * (y ⟨j, hij.2⟩ + x j)) *
            v (shiftLab x y) := by rw [← key]
      _ = _ := by rw [sgn_add, sgn_add]; ring
  · have h0 : step σ (.E i j h) S = 0 := by
      simp only [step, hij, ↓reduceDIte]
    rw [h0, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]

/-- The outcome flip of an `M^y` measurement under `X`: `0` for `M^x`, `1` for `M^y`. -/
def fA (α : ℝ) : Fin 2 :=
  if α = 0 then 0 else 1

/-- The phase of an `M^x` or `M^y` measurement with outcome `b` under `X^{x_i}`. -/
def mPhase (α : ℝ) (b xi : Fin 2) : ℂ :=
  ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (-(α : ℂ) * Complex.I)) ^ (xi : ℕ)

lemma norm_mPhase (α : ℝ) (b xi : Fin 2) : ‖mPhase α b xi‖ = 1 := by
  have h : ‖Complex.exp (-(α : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [mPhase, norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, h, mul_one, one_pow]

/-- **An `M^x` or `M^y` measurement absorbs the frame on its qubit** (Eqs. (2)–(3) at the angles
`0`, `π/2`, and DKP07 Eq. (6)): `⟨b_α| X^{x_i} Z^{z_i} = c ⟨(b + z_i + f x_i)_α|`, `f = 0` for
`M^x` and `1` for `M^y`, on the coordinates of the measured qubit. -/
lemma meas_coeff {α : ℝ} (hα : α = 0 ∨ α = Real.pi / 2) (b xi zi : Fin 2) (V : Fin 2 → ℂ) :
    ∑ c : Fin 2, starRingEnd ℂ (ketPlane .XY α b ![c]) * (sgn (zi * (c + xi)) * V (c + xi)) =
      mPhase α b xi *
        ∑ c : Fin 2, starRingEnd ℂ (ketPlane .XY α (b + (zi + fA α * xi)) ![c]) * V c := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [star_ketPlane_XY, Fin.sum_univ_two, mPhase, fA, sgn]
  rcases hα with rfl | rfl
  · fin_cases b <;> fin_cases xi <;> fin_cases zi <;> simp <;> ring
  · have hE : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hE, ite_eq_right Real.pi_div_two_pos.ne']
    fin_cases b <;> fin_cases xi <;> fin_cases zi <;> simp <;> grind

lemma frameSign_split {S : Finset Q} {i : Q} (hi : i ∈ S) (x z : Q → Fin 2)
    (y : VQubits {a // a ∈ S.erase i}) (c : Fin 2) :
    frameSign S x z (fun a => if h : a.1 ∈ S.erase i then y ⟨a.1, h⟩ else c) =
      sgn (z i * (c + x i)) * frameSign (S.erase i) x z y := by
  unfold frameSign
  rw [← Finset.add_sum_erase S _ hi, sgn_add]
  congr 2
  · rw [glob_mem _ hi]
    simp
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [glob_mem _ (Finset.mem_of_mem_erase hb), glob_mem _ hb]
    simp [hb]

lemma shiftLab_split {S : Finset Q} {i : Q} (x : Q → Fin 2) (y : VQubits {a // a ∈ S.erase i})
    (c : Fin 2) :
    shiftLab x (fun a : {a // a ∈ S} => if h : a.1 ∈ S.erase i then y ⟨a.1, h⟩ else c) =
      fun a => if h : a.1 ∈ S.erase i then shiftLab x y ⟨a.1, h⟩ else c + x i := by
  funext a
  by_cases h : a.1 ∈ S.erase i
  · simp [shiftLab, h]
  · have hai : a.1 = i := by_contra fun hne => h (Finset.mem_erase.2 ⟨hne, a.2⟩)
    simp [shiftLab, hai]

lemma step_M_frame (σ : Q → Fin 2) (i : Q) {α : ℝ} (hα : α = 0 ∨ α = Real.pi / 2)
    (S : Finset Q) (x z : Q → Fin 2) :
    step σ (.M i .XY α Signal.zero Signal.zero) S ∘ₗ frame S x z =
      mPhase α (σ i) (x i) • (frame (S.erase i) x z ∘ₗ
        step (Function.update σ i (σ i + (z i + fA α * x i))) (.M i .XY α Signal.zero Signal.zero)
          S) := by
  by_cases hi : i ∈ S
  · ext v y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [step_M_apply σ .XY α _ _ hi, frame_apply, step_M_apply _ .XY α _ _ hi]
    simp only [Signal.eval_zero, planeAngle_zero_zero, Function.update_self, frame_apply,
      frameSign_split hi, shiftLab_split]
    set F := frameSign (S.erase i) x z y
    set V : Fin 2 → ℂ := fun c => v fun a => if h : a.1 ∈ S.erase i then shiftLab x y ⟨a.1, h⟩
      else c
    calc ∑ c : Fin 2, starRingEnd ℂ (ketPlane .XY α (σ i) ![c]) *
          (sgn (z i * (c + x i)) * F * V (c + x i))
        = F * ∑ c : Fin 2, starRingEnd ℂ (ketPlane .XY α (σ i) ![c]) *
            (sgn (z i * (c + x i)) * V (c + x i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by rw [meas_coeff hα]; ring
  · have h0 : ∀ σ' : Q → Fin 2, step σ' (.M i .XY α Signal.zero Signal.zero) S = 0 := fun σ' => by
      simp only [step, hi, ↓reduceDIte]
    rw [h0, h0, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]

lemma frameSign_update_x {S : Finset Q} {j : Q} (hj : j ∈ S) (x z : Q → Fin 2)
    (y : VQubits {a // a ∈ S}) (d : Fin 2) :
    frameSign S (Function.update x j (x j + d)) z y = sgn (z j * d) * frameSign S x z y := by
  unfold frameSign
  rw [← sgn_add, add_comm (z j * d), ← sum_add_single hj]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hbj : b = j
  · subst hbj
    rw [Function.update_self, ite_eq_left rfl]
    ring
  · rw [Function.update_of_ne hbj, ite_eq_right hbj, add_zero]

lemma frameSign_update_z {S : Finset Q} {j : Q} (hj : j ∈ S) (x z : Q → Fin 2)
    (y : VQubits {a // a ∈ S}) (d : Fin 2) :
    frameSign S x (Function.update z j (z j + d)) y =
      sgn (d * (y ⟨j, hj⟩ + x j)) * frameSign S x z y := by
  unfold frameSign
  rw [← sgn_add, add_comm (d * _), ← sum_add_single hj]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hbj : b = j
  · subst hbj
    rw [Function.update_self, ite_eq_left rfl, glob_mem _ hb]
    ring
  · rw [Function.update_of_ne hbj, ite_eq_right hbj, add_zero]

lemma frameSign_update_y {S : Finset Q} {j : Q} (hj : j ∈ S) (x z : Q → Fin 2)
    (y : VQubits {a // a ∈ S}) (e : Fin 2) :
    frameSign S x z (Function.update y ⟨j, hj⟩ (y ⟨j, hj⟩ + e)) =
      sgn (z j * e) * frameSign S x z y := by
  unfold frameSign
  rw [← sgn_add, add_comm (z j * e), ← sum_add_single hj]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [glob_mem _ hb, glob_mem _ hb]
  by_cases hbj : b = j
  · subst hbj
    rw [Function.update_self, ite_eq_left rfl]
    ring
  · have hne : (⟨b, hb⟩ : {a // a ∈ S}) ≠ ⟨j, hj⟩ := fun h => hbj (congrArg Subtype.val h)
    rw [Function.update_of_ne hne, ite_eq_right hbj, add_zero]

lemma step_X_frame (σ σ' : Q → Fin 2) (j : Q) (s : Signal Q) (S : Finset Q) (x z : Q → Fin 2) :
    step σ (.X j s) S ∘ₗ frame S x z =
      sgn (z j * s.eval σ') • (frame S (Function.update x j (x j + (s.eval σ + s.eval σ'))) z ∘ₗ
        step σ' (.X j s) S) := by
  by_cases hj : j ∈ S
  · ext v y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [step_X_apply σ s hj, frame_apply, frame_apply, step_X_apply σ' s hj]
    set e := s.eval σ
    set e' := s.eval σ'
    have hlab : shiftLab x (Function.update y ⟨j, hj⟩ (y ⟨j, hj⟩ + e)) =
        Function.update (shiftLab (Function.update x j (x j + (e + e'))) y) ⟨j, hj⟩
          (shiftLab (Function.update x j (x j + (e + e'))) y ⟨j, hj⟩ + e') := by
      funext a
      by_cases ha : a = ⟨j, hj⟩
      · subst ha
        have key : ∀ p q r t : Fin 2, p + q + r = p + (r + (q + t)) + t := by decide
        simp only [shiftLab, Function.update_self]
        exact key _ _ _ _
      · have hne : a.1 ≠ j := fun h => ha (Subtype.ext h)
        simp [shiftLab, Function.update_of_ne ha, Function.update_of_ne hne]
    rw [hlab, frameSign_update_y hj, frameSign_update_x hj]
    have key : ∀ p q r : Fin 2, p * q = p * r + p * (q + r) := by decide
    rw [key (z j) e e', sgn_add]
    ring
  · have h0 : ∀ σ'' : Q → Fin 2, step σ'' (.X j s) S = 0 := fun σ'' => by
      simp only [step, hj, ↓reduceDIte]
    rw [h0, h0, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]

lemma step_Z_frame (σ σ' : Q → Fin 2) (j : Q) (s : Signal Q) (S : Finset Q) (x z : Q → Fin 2) :
    step σ (.Z j s) S ∘ₗ frame S x z =
      sgn (s.eval σ * x j) • (frame S x (Function.update z j (z j + (s.eval σ + s.eval σ'))) ∘ₗ
        step σ' (.Z j s) S) := by
  by_cases hj : j ∈ S
  · ext v y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [step_Z_apply σ s hj, frame_apply, frame_apply, step_Z_apply σ' s hj,
      neg_one_pow_val_mul, neg_one_pow_val_mul]
    set e := s.eval σ
    set e' := s.eval σ'
    rw [frameSign_update_z hj]
    simp only [shiftLab]
    have key : ∀ p q r t : Fin 2, p * r = p * t + (p + q) * (r + t) + q * (r + t) := by decide
    rw [key e e' (y ⟨j, hj⟩) (x j), sgn_add, sgn_add]
    ring
  · have h0 : ∀ σ'' : Q → Fin 2, step σ'' (.Z j s) S = 0 := fun σ'' => by
      simp only [step, hj, ↓reduceDIte]
    rw [h0, h0, LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]

/-! ## Along a run -/

/-- Only independent `M^x` and `M^y` measurements, for a command list. -/
def IndepL (l : List (Cmd Q)) : Prop :=
  ∀ c ∈ l, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q), c = .M i p α s t →
    p = .XY ∧ (α = 0 ∨ α = Real.pi / 2) ∧ s = Signal.zero ∧ t = Signal.zero

omit [DecidableEq Q] in
/-- The sum of the values of a signal before and after a shift `δ` of the outcomes. -/
lemma eval_add_shift (s : Signal Q) (σ δ : Q → Fin 2) :
    s.eval σ + s.eval (σ + δ) = ∑ a ∈ s.dom, δ a := by
  simp only [Signal.eval, Pi.add_apply, Finset.sum_add_distrib]
  generalize s.const = c
  generalize ∑ a ∈ s.dom, σ a = A
  generalize ∑ a ∈ s.dom, δ a = B
  revert c A B
  decide

lemma comp_frame_aux {A B C : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B]
    [Module ℂ B] [AddCommMonoid C] [Module ℂ C] (R R' : B →ₗ[ℂ] C) (st st' : A →ₗ[ℂ] B)
    (F : A →ₗ[ℂ] A) (F' : B →ₗ[ℂ] B) (F'' : C →ₗ[ℂ] C) (k c : ℂ)
    (h1 : st ∘ₗ F = k • (F' ∘ₗ st')) (h2 : R ∘ₗ F' = c • (F'' ∘ₗ R')) :
    (R ∘ₗ st) ∘ₗ F = (k * c) • (F'' ∘ₗ (R' ∘ₗ st')) := by
  rw [LinearMap.comp_assoc, h1, LinearMap.comp_smul, ← LinearMap.comp_assoc, h2,
    LinearMap.smul_comp, smul_smul, LinearMap.comp_assoc]

/-- **A frame through a run**: along a list with independent `M^x`, `M^y` measurements whose
commands read only earlier outcomes and measure each qubit once, a frame before the run is a frame
after the run, up to a phase, with the outcomes shifted by constants `δ'` on the measured qubits
(`δ` is the shift already made on qubits measured before the list). -/
theorem frame_run : ∀ (l : List (Cmd Q)) (S : Finset Q) (x z δ : Q → Fin 2),
    IndepL l → Causal l → (l.filterMap Cmd.measOf).Nodup → (∀ a ∈ measuredIn l, δ a = 0) →
    ∃ x' z' δ' : Q → Fin 2, (∀ a, a ∉ measuredIn l → δ' a = δ a) ∧
      ∀ σ : Q → Fin 2, ∃ c : ℂ, ‖c‖ = 1 ∧
        run σ l S ∘ₗ frame S x z = c • (frame (liveAfter l S) x' z' ∘ₗ run (σ + δ') l S)
  | [], S, x, z, δ, _, _, _, _ =>
    ⟨x, z, δ, fun _ _ => rfl, fun σ => ⟨1, norm_one, by
      show LinearMap.id ∘ₗ frame S x z = (1 : ℂ) • (frame S x z ∘ₗ LinearMap.id)
      rw [LinearMap.id_comp, LinearMap.comp_id, one_smul]⟩⟩
  | c :: l, S, x, z, δ, hI, hC, hN, hδ => by
    have hI' : IndepL l := fun d hd => hI d (List.mem_cons_of_mem _ hd)
    have hC' : Causal l := hC.2
    have hN' : (l.filterMap Cmd.measOf).Nodup := nodup_tail hN
    have hsub : ∀ a ∈ measuredIn l, a ∈ measuredIn (c :: l) := fun a ha =>
      measuredIn_cons_subset c l ha
    cases c with
    | N i =>
      have hm : measuredIn (Cmd.N i :: l) = measuredIn l := measuredIn_cons_of_none l rfl
      obtain ⟨x', z', δ', hδ', hrun⟩ := frame_run l (insert i S) (Function.update x i 0)
        (Function.update z i 0) δ hI' hC' hN' (fun a ha => hδ a (hsub a ha))
      refine ⟨x', z', δ', fun a ha => hδ' a (by rwa [hm] at ha), fun σ => ?_⟩
      obtain ⟨c, hc, h2⟩ := hrun σ
      have h1 : step σ (.N i) S ∘ₗ frame S x z = (1 : ℂ) • (frame (insert i S)
          (Function.update x i 0) (Function.update z i 0) ∘ₗ step (σ + δ') (.N i) S) := by
        rw [one_smul]
        exact step_N_frame σ i S x z
      exact ⟨1 * c, by rw [one_mul, hc], comp_frame_aux _ _ _ _ _ _ _ _ _ h1 h2⟩
    | E i j hij =>
      have hm : measuredIn (Cmd.E i j hij :: l) = measuredIn l := measuredIn_cons_of_none l rfl
      obtain ⟨x', z', δ', hδ', hrun⟩ := frame_run l S x (eZ i j x z) δ hI' hC' hN'
        (fun a ha => hδ a (hsub a ha))
      refine ⟨x', z', δ', fun a ha => hδ' a (by rwa [hm] at ha), fun σ => ?_⟩
      obtain ⟨c, hc, h2⟩ := hrun σ
      have h1 : step σ (.E i j hij) S ∘ₗ frame S x z = sgn (x i * x j) • (frame S x (eZ i j x z)
          ∘ₗ step (σ + δ') (.E i j hij) S) :=
        step_E_frame σ i j hij S x z
      exact ⟨_, by rw [norm_mul, norm_sgn, hc, one_mul], comp_frame_aux _ _ _ _ _ _ _ _ _ h1 h2⟩
    | M i p α s t =>
      obtain ⟨rfl, hα, rfl, rfl⟩ := hI _ List.mem_cons_self i p α s t rfl
      have hil : i ∉ measuredIn l := not_mem_measuredIn_of_nodup hN rfl
      have hm : measuredIn (Cmd.M i .XY α Signal.zero Signal.zero :: l) =
          insert i (measuredIn l) := measuredIn_cons_M i _ _ _ _ l
      set d := z i + fA α * x i
      obtain ⟨x', z', δ', hδ', hrun⟩ := frame_run l (S.erase i) x z (Function.update δ i d) hI' hC'
        hN' (fun a ha => by
          rw [Function.update_of_ne (by rintro rfl; exact hil ha)]
          exact hδ a (hsub a ha))
      refine ⟨x', z', δ', fun a ha => ?_, fun σ => ?_⟩
      · rw [hm, Finset.mem_insert, not_or] at ha
        rw [hδ' a ha.2, Function.update_of_ne ha.1]
      · obtain ⟨c, hc, h2⟩ := hrun σ
        have hδi : δ' i = d := by rw [hδ' i hil, Function.update_self]
        have hst : step (Function.update σ i (σ i + d)) (.M i .XY α Signal.zero Signal.zero) S =
            step (σ + δ') (.M i .XY α Signal.zero Signal.zero) S := by
          refine step_congr _ _ (fun a ha => ?_) (fun j hj => ?_)
          · simp [Cmd.dom, Signal.zero] at ha
          · cases hj
            rw [Function.update_self, Pi.add_apply, hδi]
        have h1 := step_M_frame σ i hα S x z
        rw [hst] at h1
        exact ⟨_, by rw [norm_mul, norm_mPhase, hc, one_mul],
          comp_frame_aux _ _ _ _ _ _ _ _ _ h1 h2⟩
    | X j s =>
      have hm : measuredIn (Cmd.X j s :: l) = measuredIn l := measuredIn_cons_of_none l rfl
      obtain ⟨x', z', δ', hδ', hrun⟩ := frame_run l S
        (Function.update x j (x j + ∑ a ∈ s.dom, δ a)) z δ hI' hC' hN'
        (fun a ha => hδ a (hsub a ha))
      refine ⟨x', z', δ', fun a ha => hδ' a (by rwa [hm] at ha), fun σ => ?_⟩
      obtain ⟨c, hc, h2⟩ := hrun σ
      have hdd : ∀ a ∈ s.dom, (σ + δ) a = (σ + δ') a := fun a ha => by
        have hal : a ∉ measuredIn l := fun h' =>
          Finset.disjoint_left.1 hC.1 ha (by rw [hm]; exact h')
        rw [Pi.add_apply, Pi.add_apply, hδ' a hal]
      have hst : step (σ + δ) (.X j s) S = step (σ + δ') (.X j s) S :=
        step_congr _ _ hdd (fun _ h => by cases h)
      have h1 := step_X_frame σ (σ + δ) j s S x z
      rw [eval_add_shift, hst] at h1
      exact ⟨_, by rw [norm_mul, norm_sgn, hc, one_mul], comp_frame_aux _ _ _ _ _ _ _ _ _ h1 h2⟩
    | Z j s =>
      have hm : measuredIn (Cmd.Z j s :: l) = measuredIn l := measuredIn_cons_of_none l rfl
      obtain ⟨x', z', δ', hδ', hrun⟩ := frame_run l S x
        (Function.update z j (z j + ∑ a ∈ s.dom, δ a)) δ hI' hC' hN'
        (fun a ha => hδ a (hsub a ha))
      refine ⟨x', z', δ', fun a ha => hδ' a (by rwa [hm] at ha), fun σ => ?_⟩
      obtain ⟨c, hc, h2⟩ := hrun σ
      have hdd : ∀ a ∈ s.dom, (σ + δ) a = (σ + δ') a := fun a ha => by
        have hal : a ∉ measuredIn l := fun h' =>
          Finset.disjoint_left.1 hC.1 ha (by rw [hm]; exact h')
        rw [Pi.add_apply, Pi.add_apply, hδ' a hal]
      have hst : step (σ + δ) (.Z j s) S = step (σ + δ') (.Z j s) S :=
        step_congr _ _ hdd (fun _ h => by cases h)
      have h1 := step_Z_frame σ (σ + δ) j s S x z
      rw [eval_add_shift, hst] at h1
      exact ⟨_, by rw [norm_mul, norm_sgn, hc, one_mul], comp_frame_aux _ _ _ _ _ _ _ _ _ h1 h2⟩

/-! ## Branch maps and the realized map -/

lemma indepL_runCmds (P : Pattern Q) (h : IndepL P.cmds) : IndepL (runCmds P) := by
  intro c hc i p α s t he
  rcases List.mem_append.1 hc with h' | h'
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h'
    cases he
  · exact h c h' i p α s t he

lemma castReg_frame (T O : Finset Q) (h : T = O) (x z : Q → Fin 2) :
    castReg T O ∘ₗ frame T x z = frame O x z ∘ₗ castReg T O := by
  subst h
  ext v y
  simp only [LinearMap.comp_apply]
  rw [castReg_apply rfl, frame_apply, frame_apply, castReg_apply rfl]

/-- **The branch maps move the frame**: `A_𝐬 F = c_𝐬 F' A_{τ 𝐬}`. -/
theorem branchMap_frame (P : Pattern Q) (hP : P.Valid) (hI : IndepL P.cmds) (x z : Q → Fin 2) :
    ∃ (x' z' : Q → Fin 2) (τ : Outcomes P ≃ Outcomes P), ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧
      branchMap P s ∘ₗ frame P.I x z = c • (frame P.O x' z' ∘ₗ branchMap P (τ s)) := by
  obtain ⟨-, hlive, hmeas, hnd, hcaus⟩ := runCmds_facts P hP
  obtain ⟨x', z', δ', hδ', hrun⟩ := frame_run (runCmds P) P.I x z 0 (indepL_runCmds P hI) hcaus
    hnd (fun _ _ => rfl)
  have hδ0 : ∀ a, a ∉ P.V \ P.O → δ' a = 0 := fun a ha => hδ' a (by rw [hmeas]; exact ha)
  let τf : Outcomes P → Outcomes P := fun s a => s a + δ' a.1
  have hinv : Function.Involutive τf := fun s => funext fun a => by
    simp only [τf, add_assoc, Signal.fin2_add_self, add_zero]
  refine ⟨x', z', Function.Involutive.toPerm τf hinv, fun s => ?_⟩
  obtain ⟨c, hc, h⟩ := hrun (outcomeMap P s)
  have hom : outcomeMap P s + δ' = outcomeMap P (τf s) := by
    funext a
    by_cases ha : a ∈ P.V \ P.O
    · simp [outcomeMap, ha, τf]
    · simp [outcomeMap, ha, hδ0 a ha]
  refine ⟨c, hc, ?_⟩
  show (castReg (liveAfter (runCmds P) P.I) P.O ∘ₗ run (outcomeMap P s) (runCmds P) P.I) ∘ₗ
      frame P.I x z = c • (frame P.O x' z' ∘ₗ (castReg (liveAfter (runCmds P) P.I) P.O ∘ₗ
        run (outcomeMap P (τf s)) (runCmds P) P.I))
  rw [LinearMap.comp_assoc, h, LinearMap.comp_smul, ← LinearMap.comp_assoc,
    castReg_frame _ _ hlive, LinearMap.comp_assoc, hom]

lemma realize_eq_sum (P : Pattern Q) (M : Matrix (VQubits {a // a ∈ P.I}) (VQubits {a // a ∈ P.I}) ℂ) :
    realize P M = ∑ s, branchMat P s * M * (branchMat P s)ᴴ :=
  rfl

lemma branchMat_mul_linMat (P : Pattern Q) (F : Reg P.I →ₗ[ℂ] Reg P.I) (F' : Reg P.O →ₗ[ℂ] Reg P.O)
    (τ : Outcomes P ≃ Outcomes P) (c : Outcomes P → ℂ)
    (hb : ∀ s, branchMap P s ∘ₗ F = c s • (F' ∘ₗ branchMap P (τ s))) (s : Outcomes P) :
    branchMat P s * linMat F = c s • (linMat F' * branchMat P (τ s)) := by
  rw [branchMat, ← linMat_comp, hb s, linMat_smul, linMat_comp]
  rfl

/-- A Kraus map whose operators move `F` to `F'` up to phases and a bijection of the indices. -/
lemma kraus_conj {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] (B : S → Matrix Y X ℂ)
    (F : Matrix X X ℂ) (F' : Matrix Y Y ℂ) (τ : S ≃ S) (c : S → ℂ) (hc : ∀ s, ‖c s‖ = 1)
    (hm : ∀ s, B s * F = c s • (F' * B (τ s))) (ρ : Matrix X X ℂ) :
    ∑ s, B s * (F * ρ * Fᴴ) * (B s)ᴴ = F' * (∑ s, B s * ρ * (B s)ᴴ) * F'ᴴ := by
  have hterm : ∀ s, B s * (F * ρ * Fᴴ) * (B s)ᴴ = F' * (B (τ s) * ρ * (B (τ s))ᴴ) * F'ᴴ := by
    intro s
    have hcs : star (c s) * c s = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc s]
      norm_num
    have e1 : B s * (F * ρ * Fᴴ) * (B s)ᴴ = (B s * F) * ρ * (B s * F)ᴴ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, hm s]
    simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc, hcs, one_smul]
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.sum_mul, ← Finset.mul_sum,
    Equiv.sum_comp τ (fun s => B s * ρ * (B s)ᴴ)]

/-- **The realized map moves the frame**: `[[𝒫]](F ρ F†) = F' [[𝒫]](ρ) F'†`. -/
theorem realize_frame (P : Pattern Q) (hP : P.Valid) (hI : IndepL P.cmds) (x z : Q → Fin 2) :
    ∃ x' z' : Q → Fin 2, ∀ ρ, realize P (linMat (frame P.I x z) * ρ * (linMat (frame P.I x z))ᴴ) =
      linMat (frame P.O x' z') * realize P ρ * (linMat (frame P.O x' z'))ᴴ := by
  obtain ⟨x', z', τ, h⟩ := branchMap_frame P hP hI x z
  choose c hc hb using h
  refine ⟨x', z', fun ρ => ?_⟩
  rw [realize_eq_sum, realize_eq_sum]
  exact kraus_conj (branchMat P) _ _ τ c hc (branchMat_mul_linMat P _ _ τ c hb) ρ

end

end QCertBench.CLIFFORDROUND
