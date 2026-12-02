import QCertBench.QSPREAL.Statement
import QCertBench.QSPREAL.Even

/-!
# QSPREAL: from `W(x)` to `R(x)`, and Corollary 8

GSLW (arXiv:1806.01838v1) p. 13.

* `w_eq`: (16), with its right-hand exponent corrected (issue QSPR-1). It holds at every real `x`.
* `phase_mul_wp`: the display after (16), as a calculation on lists of phases.
* `conversion`: the step from (15) to (14), with the source's `Φ`.
* `corollary8_of_condP`: Corollary 8 under `CondP`, so with `deg P ≤ d`. Odd `d` uses `QSPCHAR`'s
  `theorem4BwdOddP`, and even `d` the local `theorem4BwdEvenP`.
* `rp_sign`, `reflProd_zero`: the "Moreover".
-/

namespace QCertBench.QSPREAL

open Polynomial Complex Set
open QCertBench.QSPCHAR

/-- `e^{iaσ_z}e^{ibσ_z} = e^{i(a+b)σ_z}`. -/
theorem phase_mul_phase (a b : ℝ) : phase a * phase b = phase (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add, add_mul]; ring_nf

theorem phase_mul_apply (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (phase a * M) 0 j = exp ((a : ℂ) * I) * M 0 j := by
  simp [phase, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_phase_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (b : ℝ) (i : Fin 2) :
    (M * phase b) i 0 = M i 0 * exp ((b : ℂ) * I) := by
  simp [phase, Matrix.mul_apply, Fin.sum_univ_two]

theorem exp_half_pi : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- GSLW (16), corrected: `W(x) = i e^{−iπ/4 σ_z} R(x) e^{−iπ/4 σ_z}`. -/
theorem w_eq (x : ℝ) :
    W x = I • (phase (-(Real.pi / 4)) * R x * phase (-(Real.pi / 4))) := by
  set a : ℂ := exp (((-(Real.pi / 4) : ℝ) : ℂ) * I) with ha
  set b : ℂ := exp (-(((-(Real.pi / 4) : ℝ) : ℂ) * I)) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hbb : b * b = I := by
    rw [hb, ← Complex.exp_add,
      show -(((-(Real.pi / 4) : ℝ) : ℂ) * I) + -(((-(Real.pi / 4) : ℝ) : ℂ) * I) =
        ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      exp_half_pi]
  have haa : a * a = -I := by
    have h : a * b * (a * b) = 1 := by rw [hab, one_mul]
    have h2 : a * a * (b * b) = 1 := by linear_combination h
    rw [hbb] at h2
    linear_combination (-I) * h2 + (a * a) * Complex.I_sq
  have hI : I * I = -1 := Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [W, R, phase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, ← ha, ← hb,
      zero_mul, mul_zero, add_zero, zero_add]
  · linear_combination (-(I * x)) * haa + (x : ℂ) * hI
  · linear_combination (-(I * ((√(1 - x ^ 2) : ℝ) : ℂ))) * hab
  · linear_combination (-(I * ((√(1 - x ^ 2) : ℝ) : ℂ))) * hab
  · linear_combination (I * x) * hbb + (x : ℂ) * hI

/-! ### The display after (16), on lists -/

/-- `∏ (e^{iφσ_z}R(x))` over a list of phases. -/
noncomputable def rp (L : List ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (L.map fun φ => phase φ * R x).prod

/-- `∏ (W(x)e^{iφσ_z})` over a list of phases. -/
noncomputable def wp (L : List ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (L.map fun φ => W x * phase φ).prod

/-- The phases of (14) that the display after (16) produces from `c` and `L`. -/
noncomputable def shift : ℝ → List ℝ → List ℝ
  | _, [] => []
  | c, φ :: L => (c - Real.pi / 4) :: shift (φ - Real.pi / 4) L

/-- The phase left on the right by the display after (16). -/
noncomputable def lastPh : ℝ → List ℝ → ℝ
  | c, [] => c
  | _, φ :: L => lastPh (φ - Real.pi / 4) L

theorem phase_mul_wp (L : List ℝ) (x c : ℝ) :
    phase c * wp L x = (I ^ L.length) • (rp (shift c L) x * phase (lastPh c L)) := by
  induction L generalizing c with
  | nil => simp [wp, rp, shift, lastPh]
  | cons φ L ih =>
    have hw : phase c * wp (φ :: L) x =
        I • (phase (c - Real.pi / 4) * R x * (phase (φ - Real.pi / 4) * wp L x)) := by
      have h1 : wp (φ :: L) x = W x * phase φ * wp L x := by simp [wp]
      rw [h1, w_eq x, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, sub_eq_add_neg c,
        sub_eq_add_neg φ, add_comm φ, ← phase_mul_phase, ← phase_mul_phase]
      simp only [Matrix.mul_assoc]
    rw [hw, ih, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ']
    simp only [shift, lastPh, rp, List.map_cons, List.prod_cons, Matrix.mul_assoc]

theorem shift_append (L : List ℝ) (ψ c : ℝ) :
    shift c (L ++ [ψ]) = (c - Real.pi / 4) :: L.map (· - Real.pi / 2) := by
  induction L generalizing c with
  | nil => simp [shift]
  | cons φ L ih =>
    have e : φ - Real.pi / 4 - Real.pi / 4 = φ - Real.pi / 2 := by ring
    simp only [List.cons_append, shift, ih, List.map_cons, e]

theorem lastPh_append (L : List ℝ) (ψ c : ℝ) :
    lastPh c (L ++ [ψ]) = ψ - Real.pi / 4 := by
  induction L generalizing c with
  | nil => simp [lastPh]
  | cons φ L ih => simp only [List.cons_append, lastPh, ih]

theorem reflProd_eq_rp {d : ℕ} (Φ : Fin d → ℝ) (x : ℝ) : reflProd Φ x = rp (List.ofFn Φ) x := by
  rw [reflProd, rp, List.map_ofFn]
  rfl

theorem qspProd_eq_wp {k : ℕ} (Φ : Fin (k + 1) → ℝ) (x : ℝ) :
    qspProd Φ x = phase (Φ 0) * wp (List.ofFn fun j : Fin k => Φ j.succ) x := by
  rw [qspProd, wp, List.map_ofFn]
  rfl

theorem exp_mul_I_pow (m : ℕ) : exp ((((m : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I) = I ^ m := by
  rw [show (((m : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I = (m : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * I) by
    push_cast; ring, Complex.exp_nat_mul, exp_half_pi]

/-- The step from (15) to (14), at every real `x`. -/
theorem conversion_all (d : ℕ) (hd : 1 ≤ d) (Φ' : Fin (d + 1) → ℝ) (x : ℝ) :
    qspProd Φ' x 0 0 = reflProd (convPhases Φ') x 0 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  set c := Φ' 0
  set ψ := Φ' (Fin.last (m + 1))
  set L₀ : List ℝ := List.ofFn fun j : Fin m => Φ' j.castSucc.succ with hL₀
  have hL : (List.ofFn fun j : Fin (m + 1) => Φ' j.succ) = L₀ ++ [ψ] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [hL₀, ψ, Fin.succ_last]
  have hconv : List.ofFn (convPhases Φ') =
      (c + ψ + (m : ℝ) * (Real.pi / 2)) :: L₀.map (· - Real.pi / 2) := by
    have h0 : convPhases Φ' 0 = c + ψ + (m : ℝ) * (Real.pi / 2) := by
      simp [convPhases, c, ψ]
    have hs : (fun j : Fin m => convPhases Φ' j.succ) =
        (· - Real.pi / 2) ∘ fun j : Fin m => Φ' j.castSucc.succ := by
      funext j
      simp [convPhases]
    rw [List.ofFn_succ, h0, hs, hL₀, List.map_ofFn]
  rw [qspProd_eq_wp, hL, phase_mul_wp, reflProd_eq_rp, hconv, shift_append, lastPh_append]
  simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Matrix.smul_apply,
    smul_eq_mul, mul_phase_apply]
  set M := R x * rp (L₀.map (· - Real.pi / 2)) x with hM
  have h1 : rp ((c - Real.pi / 4) :: L₀.map (· - Real.pi / 2)) x = phase (c - Real.pi / 4) * M := by
    simp [rp, hM, Matrix.mul_assoc]
  have h2 : rp ((c + ψ + (m : ℝ) * (Real.pi / 2)) :: L₀.map (· - Real.pi / 2)) x =
      phase (c + ψ + (m : ℝ) * (Real.pi / 2)) * M := by
    simp [rp, hM, Matrix.mul_assoc]
  rw [h1, h2, phase_mul_apply, phase_mul_apply]
  have hlen : (L₀.length + 1) = m + 1 := by simp [hL₀]
  rw [hlen]
  have hexp : exp (((c + ψ + (m : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I) =
      I ^ (m + 1) * exp (((c - Real.pi / 4 : ℝ) : ℂ) * I) * exp (((ψ - Real.pi / 4 : ℝ) : ℂ) * I) := by
    have e : ((c + ψ + (m : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I =
        (((m : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I + ((Real.pi / 2 : ℝ) : ℂ) * I +
          ((c - Real.pi / 4 : ℝ) : ℂ) * I + ((ψ - Real.pi / 4 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_add, exp_mul_I_pow, exp_half_pi, pow_succ]
  rw [hexp]
  ring

theorem relation16 : Relation16 := fun x _ => w_eq x

theorem conversion : Conversion := fun d hd Φ' x _ => conversion_all d hd Φ' x

/-- Corollary 8 under `CondP`, so with `deg P ≤ d`: this is what the printed proof uses. -/
theorem corollary8_of_condP (d : ℕ) (hd : 1 ≤ d) (P : ℂ[X]) (h : CondP d P) :
    ∃ Φ : Fin d → ℝ, Achieves Φ P := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Props d P Q := by
    rcases Nat.even_or_odd d with he | ho
    · exact theorem4BwdEvenP d he P h
    · exact theorem4BwdOddP d ho P h
  obtain ⟨Φ', hΦ'⟩ := (theorem3 d P Q).mpr hQ
  refine ⟨convPhases Φ', fun x hx => ?_⟩
  rw [← conversion_all d hd Φ' x, hΦ' x hx]
  simp [qspMat]

theorem corollary8 : Corollary8 := fun d hd P h => corollary8_of_condP d hd P h.2

/-! ### The "Moreover" of Corollary 8 -/

/-- At `x = ±1` every matrix in (14) is diagonal. -/
theorem rp_sign {x : ℝ} (hx : x = -1 ∨ x = 1) (L : List ℝ) :
    rp L x 0 0 = (x : ℂ) ^ L.length * (L.map fun φ : ℝ => exp ((φ : ℂ) * I)).prod := by
  have hs : ((√(1 - x ^ 2) : ℝ) : ℂ) = 0 := by
    rcases hx with rfl | rfl <;> norm_num
  have hR : R x = !![(x : ℂ), 0; 0, -(x : ℂ)] := by
    rw [R, hs]
  induction L with
  | nil => simp [rp]
  | cons φ L ih =>
    have h1 : rp (φ :: L) x = phase φ * (R x * rp L x) := by
      simp [rp, Matrix.mul_assoc]
    rw [h1, phase_mul_apply, hR]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
    rw [show rp L x 0 0 = _ from ih]
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    ring

/-- `e^{iφ₁σ_z}R(0)e^{iφ₂σ_z}R(0) = e^{i(φ₁−φ₂)σ_z}`, the source's observation. -/
theorem phase_R0_phase_R0 (a b : ℝ) :
    phase a * R 0 * (phase b * R 0) = phase (a - b) := by
  have hR : R 0 = !![0, 1; 1, 0] := by
    simp [R]
  rw [hR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add, sub_eq_add_neg, add_mul,
      add_comm]

/-- For `d` even, the product (14) at `x = 0` is `e^{i(∑_j (−1)^j Φ_j)σ_z}`, with Lean's `j`. -/
theorem reflProd_zero : ∀ (n : ℕ) (Φ : Fin n → ℝ), Even n →
    reflProd Φ 0 = phase (∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * Φ j)
  | 0, Φ, _ => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reflProd, phase]
  | 1, _, h => absurd h (by decide)
  | n + 2, Φ, h => by
    have hn : Even n := by
      rcases h with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have ih := reflProd_zero n (fun j => Φ j.succ.succ) hn
    have h1 : reflProd Φ 0 =
        phase (Φ 0) * R 0 * (phase (Φ (Fin.succ 0)) * R 0) *
          reflProd (fun j : Fin n => Φ j.succ.succ) 0 := by
      simp only [reflProd, List.ofFn_succ, List.prod_cons, Matrix.mul_assoc]
    rw [h1, ih, phase_R0_phase_R0, phase_mul_phase]
    congr 1
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one, neg_mul]
    have hsum : ∑ x : Fin n, (-1 : ℝ) ^ ((x : ℕ) + 1 + 1) * Φ x.succ.succ =
        ∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * Φ j.succ.succ :=
      Finset.sum_congr rfl fun j _ => by rw [pow_succ, pow_succ]; ring
    rw [hsum]
    ring

theorem corollary8Values : Corollary8Values := by
  intro d Φ P hA
  constructor
  · intro x hx
    have hxI : x ∈ Icc (-1 : ℝ) 1 := by
      rcases hx with rfl | rfl <;> norm_num
    rw [← hA x hxI, reflProd_eq_rp, rp_sign hx, List.length_ofFn, List.map_ofFn, List.prod_ofFn]
    rfl
  · intro he
    have h0 := hA 0 (by norm_num)
    rw [Complex.ofReal_zero] at h0
    rw [← h0, reflProd_zero d Φ he]
    simp only [phase, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    congr 1
    have hsum : ∑ j : Fin d, (-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j =
        -∑ j : Fin d, (-1 : ℝ) ^ (j : ℕ) * Φ j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hsum]
    push_cast
    ring

end QCertBench.QSPREAL
