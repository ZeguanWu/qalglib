import QCertBench.EXACTUNIV.TwoLevel
import QCertBench.CIRCUIT.Basic
import QCertBench.CIRCUIT.Circuits
import QCertBench.CIRCUIT.Gates

/-!
# EXACTUNIV: operators that act on one wire, conditioned on the others (proof)

The calculus behind NC §4.3's circuit identities. On an `N`-wire register, `fib t F` acts on wire
`t` by the `2 × 2` matrix `F y`, which may depend on the other wires of the input `y`:
`⟨x|fib t F|y⟩ = F(y)_{x_t, y_t}` when `x` and `y` agree off `t`, and `0` otherwise (`F` is read at
`y` with wire `t` set to `0`).

* A one-qubit gate on `t` is `fib t (const A)`; a controlled gate with control `c` and target `t`
  is `fib t (y ↦ A if y_c = 1, else I)` (`embed_w1`, `embed_w2_controlled`).
* `fib t F · fib t G = fib t (F G)` pointwise (`fib_mul`).
* A basis permutation `σ` that does not touch wire `t` conjugates `fib t F` into `fib t (F ∘ σ)`
  (`perm_fib_perm`); a diagonal operator that does not depend on wire `t` multiplies pointwise
  (`diagonal_mul_fib`).
* A `fib` with values `I` and `X` is a basis permutation (`fib_X_eq_perm`).
-/

namespace QCertBench.EXACTUNIV

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {N : ℕ}

/-! ## Wires -/

/-- The single wire `t`. -/
def w1 (t : Fin N) : Fin 1 ↪ Fin N := ⟨fun _ => t, fun i j _ => Subsingleton.elim i j⟩

/-- The two wires `c, t` (`c` first). -/
def w2 (c t : Fin N) (h : c ≠ t) : Fin 2 ↪ Fin N :=
  ⟨![c, t], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

@[simp] lemma w2_zero (c t : Fin N) (h : c ≠ t) : w2 c t h 0 = c := rfl
@[simp] lemma w2_one (c t : Fin N) (h : c ≠ t) : w2 c t h 1 = t := rfl

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-! ## The operators `fib t F` -/

/-- `y` and `x` agree off the wire `t`. -/
def AgreeOff (t : Fin N) (x y : Qubits N) : Prop := ∀ j, j ≠ t → x j = y j

instance (t : Fin N) (x y : Qubits N) : Decidable (AgreeOff t x y) := by
  unfold AgreeOff; infer_instance

/-- **`fib t F`**: the matrix `F y` on wire `t`, conditioned on the other wires. -/
def fib (t : Fin N) (F : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) : Op N :=
  Matrix.of fun x y => if AgreeOff t x y then F (Function.update y t 0) (x t) (y t) else 0

lemma fib_apply (t : Fin N) (F : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) (x y : Qubits N) :
    fib t F x y = if AgreeOff t x y then F (Function.update y t 0) (x t) (y t) else 0 := rfl

lemma eq_update_of_agree {t : Fin N} {x y : Qubits N} (h : AgreeOff t x y) :
    x = Function.update y t (x t) := by
  funext j
  by_cases hj : j = t
  · subst hj
    simp
  · rw [Function.update_of_ne hj]
    exact h j hj

lemma agreeOff_update (t : Fin N) (y : Qubits N) (b : Fin 2) :
    AgreeOff t (Function.update y t b) y := fun _ hj => Function.update_of_ne hj _ _

lemma agreeOff_trans {t : Fin N} {x y z : Qubits N} (h1 : AgreeOff t x y) (h2 : AgreeOff t y z) :
    AgreeOff t x z := fun j hj => (h1 j hj).trans (h2 j hj)

lemma agreeOff_symm {t : Fin N} {x y : Qubits N} (h : AgreeOff t x y) : AgreeOff t y x :=
  fun j hj => (h j hj).symm

lemma update_update_zero (t : Fin N) (y : Qubits N) (b : Fin 2) :
    Function.update (Function.update y t b) t 0 = Function.update y t 0 := by
  rw [Function.update_idem]

/-- **`fib t F · fib t G = fib t (F G)`.** -/
lemma fib_mul (t : Fin N) (F G : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) :
    fib t F * fib t G = fib t (fun y => F y * G y) := by
  ext x y
  rw [mul_apply]
  have hne : Function.update y t 0 ≠ Function.update y t 1 := by
    intro h
    have := congrFun h t
    simp at this
  have hz : ∀ z, z ≠ Function.update y t 0 ∧ z ≠ Function.update y t 1 →
      fib t F x z * fib t G z y = 0 := by
    intro z hz
    by_cases hzy : AgreeOff t z y
    · exfalso
      have hz' := eq_update_of_agree hzy
      rcases fin2_cases (z t) with h | h
      · exact hz.1 (by rw [hz', h])
      · exact hz.2 (by rw [hz', h])
    · rw [fib_apply t G z y, ite_eq_right hzy, mul_zero]
  rw [Fintype.sum_eq_add _ _ hne hz]
  by_cases hxy : AgreeOff t x y
  · have h0 : AgreeOff t x (Function.update y t 0) :=
      agreeOff_trans hxy (agreeOff_symm (agreeOff_update t y 0))
    have h1 : AgreeOff t x (Function.update y t 1) :=
      agreeOff_trans hxy (agreeOff_symm (agreeOff_update t y 1))
    simp only [fib_apply, ite_eq_left h0, ite_eq_left h1, ite_eq_left hxy, ite_eq_left (agreeOff_update t y 0),
      ite_eq_left (agreeOff_update t y 1), update_update_zero, Function.update_self, mul2]
  · have hnot : ∀ b : Fin 2, ¬ AgreeOff t x (Function.update y t b) := fun b h =>
      hxy (agreeOff_trans h (agreeOff_update t y b))
    simp only [fib_apply, ite_eq_right (hnot 0), ite_eq_right (hnot 1), ite_eq_right hxy, zero_mul, add_zero]

/-- `fib` only reads `F` where wire `t` is `0`. -/
lemma fib_congr (t : Fin N) {F G : Qubits N → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ y, y t = 0 → F y = G y) : fib t F = fib t G := by
  ext x y
  rw [fib_apply, fib_apply, h _ (Function.update_self _ _ _)]

lemma fib_one (t : Fin N) : fib t (fun _ => 1) = 1 := by
  ext x y
  rw [fib_apply, one_apply, one_apply]
  by_cases hxy : AgreeOff t x y
  · by_cases h : x = y
    · subst h
      simp [AgreeOff]
    · have hxt : x t ≠ y t := fun he => h (by rw [eq_update_of_agree hxy, he]; simp)
      rw [ite_eq_left hxy, ite_eq_right h, ite_eq_right hxt]
  · have h : x ≠ y := by rintro rfl; exact hxy fun _ _ => rfl
    rw [ite_eq_right hxy, ite_eq_right h]

/-! ## Gates as `fib`s -/

/-- **A one-qubit gate on wire `t`.** -/
lemma embed_w1 (t : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embed (w1 t) (op1 A) = fib t (fun _ => A) := by
  ext x y
  rw [embed_apply, fib_apply]
  have hag : Agree (w1 t) x y ↔ AgreeOff t x y := by
    constructor
    · intro h j hj
      exact h j fun i => fun e => hj e.symm
    · intro h j hj
      exact h j fun e => hj 0 e.symm
  by_cases h : AgreeOff t x y
  · rw [ite_eq_left (hag.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (hag.1 h')), ite_eq_right h]

/-- The entries of `controlled (op1 A)` on two qubits. -/
lemma controlled_op1_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : Qubits 2) :
    controlled (op1 A) u v = if u 0 = v 0 then
      (if v 0 = 1 then A (u 1) (v 1) else if u 1 = v 1 then 1 else 0) else 0 := by
  rw [controlled_eq, reindex_apply, submatrix_apply]
  simp only [Matrix.add_apply, kroneckerMap_apply, Fin.appendEquiv, Equiv.coe_fn_symm_mk, proj,
    Matrix.single_apply, op1, of_apply, one_apply]
  rcases fin2_cases (u 0) with hu | hu <;> rcases fin2_cases (v 0) with hv | hv <;>
    simp [hu, hv, Fin.castAdd, Fin.natAdd, funext_iff, Fin.forall_fin_one]

/-- **A controlled one-qubit gate** with control `c` and target `t`. -/
lemma embed_w2_controlled {c t : Fin N} (h : c ≠ t) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embed (w2 c t h) (controlled (op1 A)) = fib t (fun y => if y c = 1 then A else 1) := by
  ext x y
  rw [embed_apply, fib_apply, controlled_op1_apply, Function.update_of_ne h]
  simp only [Function.comp_apply, w2_zero, w2_one]
  have hag : (Agree (w2 c t h) x y ∧ x c = y c) ↔ AgreeOff t x y := by
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjc : j = c
      · subst hjc
        exact h2
      · refine h1 j fun i => ?_
        fin_cases i
        · exact fun e => hjc e.symm
        · exact fun e => hj e.symm
    · intro h1
      refine ⟨fun j hj => h1 j fun e => hj 1 e.symm, h1 c h⟩
  by_cases hxy : AgreeOff t x y
  · obtain ⟨h1, h2⟩ := hag.2 hxy
    simp only [h1, h2, hxy, ite_true]
    by_cases hyc : y c = 1
    · simp [hyc]
    · simp only [hyc, ite_false, one_apply]
      split_ifs with hh <;> simp [hh]
  · by_cases h1 : Agree (w2 c t h) x y
    · have h2 : x c ≠ y c := fun h2 => hxy (hag.1 ⟨h1, h2⟩)
      simp [h1, h2, hxy]
    · simp [h1, hxy]

/-! ## Basis permutations -/

/-- The basis permutation `|y⟩ ↦ |σ y⟩`. -/
def perm (σ : Qubits N → Qubits N) : Op N :=
  Matrix.of fun x y => if x = σ y then 1 else 0

/-- `σ` does not touch wire `t`. -/
def Fixes (t : Fin N) (σ : Qubits N → Qubits N) : Prop :=
  ∀ y b, σ (Function.update y t b) = Function.update (σ y) t b

lemma perm_mul_perm_apply {σ : Qubits N → Qubits N} (hσ : ∀ y, σ (σ y) = y) (M : Op N)
    (x y : Qubits N) : (perm σ * M * perm σ) x y = M (σ x) (σ y) := by
  have h1 : ∀ z, (perm σ * M) x z = M (σ x) z := by
    intro z
    rw [mul_apply, Finset.sum_eq_single (σ x)]
    · simp [perm, hσ]
    · intro w _ hw
      simp only [perm, of_apply]
      split_ifs with he
      · exact absurd (by rw [he, hσ]) hw
      · simp
    · simp
  rw [mul_apply, Finset.sum_eq_single (σ y)]
  · rw [h1]
    simp [perm]
  · intro w _ hw
    simp only [perm, of_apply]
    split_ifs with he
    · exact absurd he hw
    · simp
  · simp

/-- **Conjugating by a permutation that does not touch wire `t`.** -/
lemma perm_fib_perm {t : Fin N} {σ : Qubits N → Qubits N} (hσ : ∀ y, σ (σ y) = y)
    (hfix : Fixes t σ) (F : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) :
    perm σ * fib t F * perm σ = fib t (fun y => F (σ y)) := by
  ext x y
  rw [perm_mul_perm_apply hσ, fib_apply, fib_apply]
  have hσt : ∀ z : Qubits N, σ z t = z t := fun z => by
    have := congrFun (hfix z (z t)) t
    rw [Function.update_eq_self] at this
    rw [this, Function.update_self]
  have hag : AgreeOff t (σ x) (σ y) ↔ AgreeOff t x y := by
    constructor
    · intro h
      have h' : σ x = Function.update (σ y) t (σ x t) := eq_update_of_agree h
      have h'' : x = Function.update y t (x t) := by
        have := congrArg σ h'
        rw [hσ, ← hfix, hσ, hσt] at this
        exact this
      rw [h'']
      exact agreeOff_update t y (x t)
    · intro h
      rw [eq_update_of_agree h, hfix]
      exact agreeOff_update t (σ y) (x t)
  by_cases hxy : AgreeOff t x y
  · rw [ite_eq_left (hag.2 hxy), ite_eq_left hxy, hσt, hσt, ← hfix]
  · rw [ite_eq_right (fun h => hxy (hag.1 h)), ite_eq_right hxy]

/-- A `fib` with values `I` and `X` (`P` not reading wire `t`) is the basis permutation that flips
wire `t` where `P` holds. -/
lemma pauliX_apply (a b : Fin 2) : pauliXMat a b = if a = b + 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

lemma fib_X_eq_perm (t : Fin N) (P : Qubits N → Prop) [DecidablePred P]
    (hP : ∀ y b, P (Function.update y t b) ↔ P y) :
    fib t (fun y => if P y then pauliXMat else 1) =
      perm (fun y => if P y then Function.update y t (y t + 1) else y) := by
  ext x y
  rw [fib_apply]
  simp only [perm, of_apply, hP]
  by_cases hxy : AgreeOff t x y
  · rw [ite_eq_left hxy]
    have hx := eq_update_of_agree hxy
    by_cases hp : P y
    · simp only [hp, ite_true]
      have key : x = Function.update y t (y t + 1) ↔ x t = y t + 1 :=
        ⟨fun h => by rw [h, Function.update_self], fun h => by rw [hx, h]⟩
      rw [pauliX_apply]
      by_cases hk : x t = y t + 1
      · rw [ite_eq_left hk, ite_eq_left (key.2 hk)]
      · rw [ite_eq_right hk, ite_eq_right (fun h => hk (key.1 h))]
    · simp only [hp, ite_false]
      have key : x = y ↔ x t = y t :=
        ⟨fun h => by rw [h], fun h => by rw [hx, h, Function.update_eq_self]⟩
      rw [one_apply]
      by_cases hk : x t = y t
      · rw [ite_eq_left hk, ite_eq_left (key.2 hk)]
      · rw [ite_eq_right hk, ite_eq_right (fun h => hk (key.1 h))]
  · rw [ite_eq_right hxy]
    by_cases hp : P y
    · simp only [hp, ite_true]
      rw [ite_eq_right]
      rintro rfl
      exact hxy (agreeOff_update t y _)
    · simp only [hp, ite_false]
      rw [ite_eq_right]
      rintro rfl
      exact hxy fun _ _ => rfl

/-! ## Diagonal operators -/

/-- A diagonal operator that does not read wire `t` multiplies `fib t G` pointwise. -/
lemma diagonal_mul_fib (t : Fin N) (d : Qubits N → ℂ) (hd : ∀ y b, d (Function.update y t b) = d y)
    (G : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) :
    diagonal d * fib t G = fib t (fun y => d y • G y) := by
  ext x y
  rw [diagonal_mul, fib_apply, fib_apply]
  by_cases hxy : AgreeOff t x y
  · rw [ite_eq_left hxy, ite_eq_left hxy, Matrix.smul_apply, smul_eq_mul, hd,
      eq_update_of_agree hxy, hd]
  · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero]

/-- The phase gate on wire `c` is diagonal. -/
lemma embed_w1_phase (c : Fin N) (α : ℝ) :
    embed (w1 c) (op1 (phaseMat α)) = diagonal fun y => if y c = 1 then ph α else 1 := by
  rw [embed_w1]
  ext x y
  rw [fib_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [show AgreeOff c x x from fun _ _ => rfl, ite_true]
    rcases fin2_cases (x c) with h | h <;> simp [h, phaseMat_eq_ph]
  · rw [ite_eq_right hxy]
    by_cases hag : AgreeOff c x y
    · have hxc : x c ≠ y c := fun he => hxy (by rw [eq_update_of_agree hag, he]; simp)
      rw [ite_eq_left hag]
      rcases fin2_cases (x c) with h1 | h1 <;> rcases fin2_cases (y c) with h2 | h2 <;>
        simp_all [phaseMat_eq_ph]
    · rw [ite_eq_right hag]

end

end QCertBench.EXACTUNIV
