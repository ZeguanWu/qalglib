import QCertBench.QSP.Statement
import QCertBench.QSPCHAR.Main
import QCertBench.KICKBACK.Claims

/-!
# QSP: the achievable pairs, from Gilyén et al.'s form (issue QSP-1)

Low–Chuang's Theorem 1 is quoted from Low–Yoder–Chuang without proof; rule 4 asks for what the proof
of Theorem 2 uses. This file proves it from `QSPCHAR` through `x = cos(θ/2)` (`ITEM.md`, D1):

* `rot_eq`: `R̂_φ(θ) = e^{-iφσ_z/2} R̂_0(θ) e^{iφσ_z/2}`;
* `tele`: the phases of Gilyén et al.'s (3) telescope into conjugated rotations, and a last factor
  `e^{iS_Nσ_z}` where `S_N` is the sum of the phases. It is `1` exactly under Theorem 1's (2);
* `exists_phases`: `(i)`–`(iii)` with `P(1) = 1` give `φ ∈ ℝ^N` with
  `V̂(θ) = [[P(c), -iQ(c)s], [-iQ*(c)s, P*(c)]]`, `c = cos(θ/2)`, `s = sin(θ/2)`;
* `achievable_poly`: real `P̃, Q̃` with Theorem 5's (i), (ii), (vi) and `P̃(1) = 1` are achieved, with
  `⟨+|V̂(θ)|+⟩ = P̃(c) - i s Q̃(c)`.
-/

namespace QCertBench.QSP

open Matrix QCertBench.CIRCUIT QCertBench.QSPCHAR
open scoped InnerProductSpace

noncomputable section

/-! ## The phases -/

lemma phase_mul (a b : ℝ) : phase a * phase b = phase (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · ring_nf
  · ring_nf

lemma phase_zero' : phase 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase]

/-- `R̂_0(θ) = e^{-iθσ_x/2}`. -/
def r0 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -Complex.I * (Real.sin (θ / 2) : ℂ);
    -Complex.I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- `R̂_φ(θ) = e^{iaσ_z} R̂_0(θ) e^{-iaσ_z}` with `a = -φ/2`. -/
lemma rot_eq (φ θ : ℝ) : rot φ θ = phase (-(φ / 2)) * r0 θ * phase (φ / 2) := by
  have e1 : Complex.exp (-((φ : ℂ) * Complex.I)) =
      Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (-(((φ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (-(((-(φ / 2) : ℝ) : ℂ) * Complex.I)) * Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e3 : Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have e4 : Complex.exp (-(((-(φ / 2) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(((φ / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot, r0, phase, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.mk_zero, Fin.mk_one, zero_mul,
      add_zero, mul_zero, zero_add]
  · linear_combination (-(Real.cos (θ / 2) : ℂ)) * e3
  · rw [e1]; ring
  · rw [e2]; ring
  · linear_combination (-(Real.cos (θ / 2) : ℂ)) * e4

/-- **The telescoping.** For a sequence `f` of psum sums,
`e^{if₀σ_z} ∏_j (G e^{i(f_{j+1} - f_j)σ_z}) = (∏_j e^{if_jσ_z} G e^{-if_jσ_z}) e^{if_Nσ_z}`. -/
lemma tele (G : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) (f : ℕ → ℝ) :
    phase (f 0) * (List.ofFn fun j : Fin N => G * phase (f (j + 1) - f j)).prod =
      (List.ofFn fun j : Fin N => phase (f j) * G * phase (-f j)).prod * phase (f N) := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    have h := ih fun n => f (n + 1)
    simp only [List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ, zero_add]
    calc phase (f 0) * (G * phase (f 1 - f 0) *
          (List.ofFn fun j : Fin N => G * phase (f (j + 1 + 1) - f (j + 1))).prod)
        = phase (f 0) * G * phase (-f 0) * (phase (f 1) *
          (List.ofFn fun j : Fin N => G * phase (f (j + 1 + 1) - f (j + 1))).prod) := by
          have : phase (f 1 - f 0) = phase (-f 0) * phase (f 1) := by
            rw [phase_mul]; congr 1; ring
          rw [this]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [show (f 1) = (fun n => f (n + 1)) 0 by simp, h]
          simp only [Matrix.mul_assoc]

/-! ## Gilyén et al.'s product for any middle factor -/

/-- `e^{iΦ₀σ_z} ∏_{j=1}^N (G e^{iΦ_jσ_z})`: GSLW's (3) with `G` for `W(x)`. -/
def qspG {k : ℕ} (Φ : Fin (k + 1) → ℝ) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  phase (Φ 0) * (List.ofFn fun j : Fin k => G * phase (Φ j.succ)).prod

/-- The psum sums `S_n = Φ_0 + ⋯ + Φ_n`, with `Φ` extended by zero. -/
def psum {k : ℕ} (Φ : Fin (k + 1) → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), if h : i < k + 1 then Φ ⟨i, h⟩ else 0

lemma psum_zero {k : ℕ} (Φ : Fin (k + 1) → ℝ) : psum Φ 0 = Φ 0 := by
  simp [psum]

lemma psum_succ_sub {k : ℕ} (Φ : Fin (k + 1) → ℝ) (j : Fin k) :
    psum Φ ((j : ℕ) + 1) - psum Φ j = Φ j.succ := by
  have hj : (j : ℕ) + 1 < k + 1 := by omega
  simp only [psum, Finset.sum_range_succ _ ((j : ℕ) + 1), add_sub_cancel_left, dite_eq_left hj]
  rfl

/-- The telescoping for `qspG`. -/
lemma qspG_eq {k : ℕ} (Φ : Fin (k + 1) → ℝ) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    qspG Φ G = (List.ofFn fun j : Fin k =>
      phase (psum Φ j) * G * phase (-psum Φ j)).prod * phase (psum Φ k) := by
  have h := tele G k (psum Φ)
  rw [psum_zero] at h
  rw [qspG, ← h]
  congr 3
  funext j
  rw [psum_succ_sub]

/-- `σ_z`. -/
def Zm : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

lemma Zm_mul_self : Zm * Zm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Zm, Matrix.mul_apply, Fin.sum_univ_two]

lemma Zm_comm_phase (a : ℝ) : Zm * phase a = phase a * Zm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Zm, phase, Matrix.mul_apply, Fin.sum_univ_two]

lemma prod_ofFn_conj {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    (List.ofFn fun j => Zm * g j * Zm).prod = Zm * (List.ofFn g).prod * Zm := by
  induction k with
  | zero => simp [Zm_mul_self]
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih]
    calc Zm * g 0 * Zm * (Zm * (List.ofFn fun j : Fin k => g j.succ).prod * Zm)
        = Zm * g 0 * (Zm * Zm) * (List.ofFn fun j : Fin k => g j.succ).prod * Zm := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Zm_mul_self]; simp only [Matrix.mul_assoc, Matrix.mul_one]

/-- Conjugating the middle factor by `σ_z` conjugates the whole product. -/
lemma qspG_conj {k : ℕ} (Φ : Fin (k + 1) → ℝ) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    qspG Φ (Zm * G * Zm) = Zm * qspG Φ G * Zm := by
  have h1 : ∀ j : Fin k, Zm * G * Zm * phase (Φ j.succ) = Zm * (G * phase (Φ j.succ)) * Zm := by
    intro j
    rw [Matrix.mul_assoc (Zm * G) Zm, Zm_comm_phase]
    simp only [Matrix.mul_assoc]
  simp only [qspG, h1]
  rw [prod_ofFn_conj]
  simp only [← Matrix.mul_assoc]
  rw [Zm_comm_phase]

/-! ## `V̂(θ)` as `qspG` -/

/-- `V̂(θ)` for the phases `φ_{N-j} = -2 S_j`. -/
lemma qspSeq_eq {k : ℕ} (Φ : Fin (k + 1) → ℝ) (θ : ℝ) :
    qspSeq (fun i : Fin k => -2 * psum Φ (Fin.rev i : ℕ)) θ =
      (List.ofFn fun j : Fin k => phase (psum Φ j) * r0 θ * phase (-psum Φ j)).prod := by
  rw [qspSeq]
  congr 2
  funext j
  rw [Fin.rev_rev, rot_eq]
  congr 2 <;> congr 1 <;> ring

lemma r0_of_nonpos {θ : ℝ} (hs : Real.sin (θ / 2) ≤ 0) : r0 θ = W (Real.cos (θ / 2)) := by
  have h : √(1 - Real.cos (θ / 2) ^ 2) = -Real.sin (θ / 2) := by
    rw [← Real.sin_sq, Real.sqrt_sq_eq_abs, abs_of_nonpos hs]
  simp only [r0, W, h]
  push_cast
  ring_nf

lemma r0_of_nonneg {θ : ℝ} (hs : 0 ≤ Real.sin (θ / 2)) :
    r0 θ = Zm * W (Real.cos (θ / 2)) * Zm := by
  have h : √(1 - Real.cos (θ / 2) ^ 2) = Real.sin (θ / 2) := by
    rw [← Real.sin_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r0, W, Zm, h, Matrix.mul_apply, Fin.sum_univ_two]

lemma cos_half_mem (θ : ℝ) : Real.cos (θ / 2) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- `W(1) = 1`. -/
lemma W_one : W 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W]

/-- **Matching with Gilyén et al.** Properties (i)–(iii) with `P(1) = 1` give phases `φ ∈ ℝ^N` with
`V̂(θ) = [[P(c), -iQ(c)s], [-iQ*(c)s, P*(c)]]` for all `θ`. The value `P(1) = e^{iS_N}` is where
Low–Chuang's condition (2) enters. -/
theorem exists_phases {N : ℕ} {P Q : Polynomial ℂ} (h : Props N P Q) (h1 : P.eval 1 = 1) :
    ∃ φ : Fin N → ℝ, ∀ θ : ℝ, qspSeq φ θ =
      !![P.eval ((Real.cos (θ / 2) : ℝ) : ℂ),
          -Complex.I * Q.eval ((Real.cos (θ / 2) : ℝ) : ℂ) * (Real.sin (θ / 2) : ℂ);
        -Complex.I * (conjPoly Q).eval ((Real.cos (θ / 2) : ℝ) : ℂ) * (Real.sin (θ / 2) : ℂ),
          (conjPoly P).eval ((Real.cos (θ / 2) : ℝ) : ℂ)] := by
  obtain ⟨Φ, hΦ⟩ := (theorem3 N P Q).mpr h
  -- the sum of the phases
  have hsum : phase (psum Φ N) = 1 := by
    have hx : qspProd Φ 1 = qspMat P Q 1 := hΦ 1 (by norm_num)
    have hq : qspProd Φ 1 = phase (psum Φ N) := by
      have e : qspProd Φ 1 = qspG Φ (W 1) := rfl
      rw [e, qspG_eq, W_one]
      have : (List.ofFn fun j : Fin N =>
          phase (psum Φ j) * (1 : Matrix (Fin 2) (Fin 2) ℂ) * phase (-psum Φ j)).prod = 1 := by
        apply List.prod_eq_one
        intro M hM
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hM
        simp [phase_mul, phase_zero']
      rw [this, Matrix.one_mul]
    have h00 := congrFun (congrFun hx 0) 0
    rw [hq] at h00
    simp only [phase, qspMat, of_apply, cons_val', cons_val_zero, cons_val_fin_one] at h00
    have he : Complex.exp ((psum Φ N : ℂ) * Complex.I) = 1 := by
      rw [h00]; simpa using h1
    have he' : Complex.exp (-((psum Φ N : ℂ) * Complex.I)) = 1 := by
      rw [Complex.exp_neg, he, inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phase, he, he']
  refine ⟨fun i => -2 * psum Φ (Fin.rev i : ℕ), fun θ => ?_⟩
  have hG : qspSeq (fun i : Fin N => -2 * psum Φ (Fin.rev i : ℕ)) θ = qspG Φ (r0 θ) := by
    rw [qspSeq_eq, qspG_eq, hsum, Matrix.mul_one]
  rw [hG]
  rcases le_total (Real.sin (θ / 2)) 0 with hs | hs
  · rw [r0_of_nonpos hs]
    have e : qspG Φ (W (Real.cos (θ / 2))) = qspProd Φ (Real.cos (θ / 2)) := rfl
    rw [e, hΦ _ (cos_half_mem θ)]
    have h' : √(1 - Real.cos (θ / 2) ^ 2) = -Real.sin (θ / 2) := by
      rw [← Real.sin_sq, Real.sqrt_sq_eq_abs, abs_of_nonpos hs]
    simp only [qspMat, h']
    push_cast
    ring_nf
  · rw [r0_of_nonneg hs, qspG_conj]
    have e : qspG Φ (W (Real.cos (θ / 2))) = qspProd Φ (Real.cos (θ / 2)) := rfl
    rw [e, hΦ _ (cos_half_mem θ)]
    have h' : √(1 - Real.cos (θ / 2) ^ 2) = Real.sin (θ / 2) := by
      rw [← Real.sin_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qspMat, Zm, h', Matrix.mul_apply, Fin.sum_univ_two]

/-! ## `⟨+|M|+⟩` -/

lemma ketPlus_eq :
    QUBITIZATION.ketPlus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1]) := by
  rw [QUBITIZATION.ketPlus, KICKBACK.act_H_ket0]

lemma inner_ket_ket (a b : Fin 2) :
    ⟪(ket ![a] : State 1), (ket ![b] : State 1)⟫_ℂ = if a = b then 1 else 0 := by
  rw [ket, EuclideanSpace.inner_single_left, ket_apply]
  by_cases h : a = b
  · simp [h]
  · have : (![a] : Qubits 1) ≠ ![b] := fun e => h ((vec1_inj a b).1 e)
    simp [h, this]

/-- `⟨+|M|+⟩ = (M₀₀ + M₀₁ + M₁₀ + M₁₁)/2`. -/
lemma plusEntry_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    plusEntry M = (M 0 0 + M 0 1 + M 1 0 + M 1 1) / 2 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := inv_sqrt_two_mul_self
  have hc : (starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp
  rw [plusEntry, ketPlus_eq, map_smul, map_add, act_op1_ket, act_op1_ket]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_ket_ket, hc]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, add_zero, zero_add]
  linear_combination (M 0 0 + M 0 1 + M 1 0 + M 1 1) * hs

/-- `⟨+|·|+⟩` of the matrix in `exists_phases`. -/
lemma plusEntry_mat (p q p' q' s : ℂ) :
    plusEntry !![p, -Complex.I * q * s; -Complex.I * q' * s, p'] =
      (p + p') / 2 - Complex.I * s * ((q + q') / 2) := by
  rw [plusEntry_eq]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue]
  ring

/-- **Real parts**: `P̃, Q̃` with Gilyén et al.'s (i), (ii), (vi) and `P̃(1) = 1` are achieved by
some `φ ∈ ℝ^N`, with `⟨+|V̂(θ)|+⟩ = P̃(c) - i s Q̃(c)`. By Gilyén et al.'s Theorems 5 and 3. -/
theorem achievable_poly {N : ℕ} {Pt Qt : Polynomial ℝ} (hP : Sh (N : ℤ) Pt)
    (hQ : Sh ((N : ℤ) - 1) Qt)
    (hvi : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Pt.eval x ^ 2 + (1 - x ^ 2) * Qt.eval x ^ 2 ≤ 1)
    (h1 : Pt.eval 1 = 1) :
    ∃ φ : Fin N → ℝ, ∀ θ : ℝ, plusEntry (qspSeq φ θ) =
      ((Pt.eval (Real.cos (θ / 2)) : ℝ) : ℂ) -
        Complex.I * (Real.sin (θ / 2) : ℂ) * ((Qt.eval (Real.cos (θ / 2)) : ℝ) : ℂ) := by
  obtain ⟨h1P, h2P⟩ := (sh_iff Pt N).mp hP
  obtain ⟨h1Q, h2Q⟩ := (sh_sub_one_iff Qt N).mp hQ
  obtain ⟨P, Q, hPQ, hre, hreQ⟩ := (theorem5 N Pt Qt).mpr ⟨⟨⟨h1P, h1Q⟩, ⟨h2P, h2Q⟩⟩, hvi⟩
  have hP1 : P.eval 1 = 1 := by
    have hu := hPQ.2.2 1 (by norm_num)
    have hr : (P.eval ((1 : ℝ) : ℂ)).re = 1 := by rw [← isRePart_eval hre, h1]
    rw [Complex.ofReal_one] at hu hr
    have hu' : ‖P.eval 1‖ ^ 2 = 1 := by
      linarith [show (1 - (1 : ℝ) ^ 2) * ‖Q.eval 1‖ ^ 2 = 0 by norm_num]
    have hnorm : ‖P.eval 1‖ ^ 2 = (P.eval 1).re ^ 2 + (P.eval 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him : (P.eval 1).im = 0 := by
      rw [hu', hr] at hnorm
      nlinarith
    exact Complex.ext hr (by simpa using him)
  obtain ⟨φ, hφ⟩ := exists_phases hPQ hP1
  refine ⟨φ, fun θ => ?_⟩
  rw [hφ θ, plusEntry_mat]
  set x := Real.cos (θ / 2)
  have e1 : (P.eval (x : ℂ) + (conjPoly P).eval (x : ℂ)) / 2 = ((Pt.eval x : ℝ) : ℂ) := by
    rw [eval_conjPoly_ofReal, isRePart_eval hre, Complex.add_conj]
    push_cast
    ring
  have e2 : (Q.eval (x : ℂ) + (conjPoly Q).eval (x : ℂ)) / 2 = ((Qt.eval x : ℝ) : ℂ) := by
    rw [eval_conjPoly_ofReal, isRePart_eval hreQ, Complex.add_conj]
    push_cast
    ring
  rw [e1, e2]

end

end QCertBench.QSP
