import QCertBench.QSPCHAR.Statement

/-!
# QSPCHAR: basic tools for the proof

* `Sh d P`: degree at most `d` and parity `d` together, the bookkeeping of GSLW's (i)–(ii).
  `sh_iff` turns it into the statement's `degree` and `HasParity`.
* `conjPoly` is a ring map, and `P*(z) = conj (P(conj z))`.
* Polynomials with real coefficients, even polynomials as polynomials in `x²`, and nonnegativity
  carried to a limit point.
-/

namespace QCertBench.QSPCHAR

open Polynomial Complex Set

/-! ### `Sh d P`: degree `≤ d` and parity `d` -/

/-- Every nonzero coefficient of `P` sits at an index `n ≤ d` with `n ≡ d (mod 2)`. -/
def Sh {R : Type*} [Semiring R] (d : ℤ) (P : R[X]) : Prop :=
  ∀ n : ℕ, P.coeff n ≠ 0 → (n : ℤ) ≤ d ∧ Even ((n : ℤ) + d)

section Sh

variable {R : Type*} [Semiring R]

theorem hasParity_iff (P : R[X]) (z : ℤ) :
    HasParity P z ↔ ∀ n : ℕ, P.coeff n ≠ 0 → Even ((n : ℤ) + z) := by
  rcases Int.even_or_odd z with hz | hz
  · have hnz : ¬ Odd z := Int.not_odd_iff_even.mpr hz
    simp only [HasParity, hz, hnz, true_and, false_and, or_false, IsEvenPoly]
    constructor
    · intro h n hn
      have hn' : Even n := by
        by_contra hodd; exact hn (h n (Nat.not_even_iff_odd.mp hodd))
      exact Int.even_add.mpr ⟨fun _ => hz, fun _ => (Int.even_coe_nat n).mpr hn'⟩
    · intro h n hn
      by_contra hc
      have := Int.even_add.mp (h n hc)
      exact (Nat.not_even_iff_odd.mpr hn) ((Int.even_coe_nat n).mp (this.mpr hz))
  · have hnz : ¬ Even z := Int.not_even_iff_odd.mpr hz
    simp only [HasParity, hz, hnz, true_and, false_and, false_or, IsOddPoly]
    constructor
    · intro h n hn
      have hn' : Odd n := by
        by_contra hev; exact hn (h n (Nat.not_odd_iff_even.mp hev))
      have : Odd (n : ℤ) := by exact_mod_cast hn'.natCast
      exact this.add_odd hz
    · intro h n hn
      by_contra hc
      have h1 := h n hc
      have : Even (n : ℤ) := by exact_mod_cast hn.natCast
      exact (Int.not_even_iff_odd.mpr (this.add_odd hz)) h1

theorem sh_iff (P : R[X]) (k : ℕ) : Sh k P ↔ P.degree ≤ k ∧ HasParity P k := by
  rw [hasParity_iff, degree_le_iff_coeff_zero]
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun n hn => (h n hn).2⟩
    by_contra hc
    have := (h m hc).1
    have : (k : WithBot ℕ) < m := hm
    have : k < m := by exact_mod_cast this
    omega
  · intro ⟨h1, h2⟩ n hn
    refine ⟨?_, h2 n hn⟩
    by_contra hc
    exact hn (h1 n (by exact_mod_cast (by omega : k < n)))

theorem sh_sub_one_iff (Q : R[X]) (k : ℕ) :
    Sh ((k : ℤ) - 1) Q ↔ Q.degree < k ∧ HasParity Q ((k : ℤ) - 1) := by
  rw [hasParity_iff, degree_lt_iff_coeff_zero]
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun n hn => (h n hn).2⟩
    by_contra hc
    have := (h m hc).1
    omega
  · intro ⟨h1, h2⟩ n hn
    refine ⟨?_, h2 n hn⟩
    by_contra hc
    exact hn (h1 n (by omega))

theorem Sh.congr {d e : ℤ} {P : R[X]} (h : Sh d P) (he : d = e) : Sh e P := he ▸ h

theorem Sh.zero (d : ℤ) : Sh d (0 : R[X]) := fun n hn => absurd (coeff_zero n) hn

theorem Sh.add {d : ℤ} {P Q : R[X]} (hP : Sh d P) (hQ : Sh d Q) : Sh d (P + Q) := by
  intro n hn
  rw [coeff_add] at hn
  by_cases h : P.coeff n = 0
  · rw [h, zero_add] at hn; exact hQ n hn
  · exact hP n h

theorem Sh.C_mul {d : ℤ} {P : R[X]} (hP : Sh d P) (c : R) : Sh d (C c * P) := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact hP n (fun h => hn (by rw [h, mul_zero]))

theorem Sh.mul {d e : ℤ} {P Q : R[X]} (hP : Sh d P) (hQ : Sh e Q) : Sh (d + e) (P * Q) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  have hi : P.coeff i ≠ 0 := fun h => hne (by simp [h])
  have hj : Q.coeff j ≠ 0 := fun h => hne (by simp [h])
  obtain ⟨hi1, hi2⟩ := hP i hi
  obtain ⟨hj1, hj2⟩ := hQ j hj
  refine ⟨by omega, ?_⟩
  have : ((n : ℕ) : ℤ) + (d + e) = ((i : ℤ) + d) + ((j : ℤ) + e) := by rw [← hij]; push_cast; ring
  rw [this]
  exact hi2.add hj2

theorem Sh.add_two {d : ℤ} {P : R[X]} (h : Sh d P) : Sh (d + 2) P := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  refine ⟨by omega, ?_⟩
  rw [← add_assoc]
  exact h2.add even_two

theorem Sh.mono {d e : ℤ} {P : R[X]} (h : Sh d P) (hle : d ≤ e) (hpar : Even (d + e)) :
    Sh e P := by
  intro n hn
  obtain ⟨h1, ⟨r, hr⟩⟩ := h n hn
  obtain ⟨s, hs⟩ := hpar
  exact ⟨by omega, ⟨r + s - d, by omega⟩⟩

/-- Dropping the top index: if `Sh n P` and the coefficient at `n` is `0`, then `Sh (n − 2) P`. -/
theorem Sh.drop {n : ℕ} {P : R[X]} (h : Sh (n : ℤ) P) (hc : P.coeff n = 0) :
    Sh ((n : ℤ) - 2) P := by
  intro m hm
  obtain ⟨h1, h2⟩ := h m hm
  have hne : m ≠ n := fun e => hm (e ▸ hc)
  obtain ⟨r, hr⟩ := h2
  refine ⟨by omega, ⟨r - 1, by omega⟩⟩

theorem Sh.eq_zero {d : ℤ} {P : R[X]} (h : Sh d P) (hd : d < 0) : P = 0 := by
  ext n
  by_contra hn
  have := (h n hn).1
  omega

theorem Sh.natDegree_le {n : ℕ} {P : R[X]} (h : Sh (n : ℤ) P) : P.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  by_contra hc
  have := (h N hc).1
  omega

theorem Sh.map {S : Type*} [Semiring S] {d : ℤ} {P : R[X]} (h : Sh d P) (f : R →+* S) :
    Sh d (P.map f) := by
  intro n hn
  rw [coeff_map] at hn
  exact h n (fun h0 => hn (by rw [h0, map_zero]))

theorem sh_C (c : R) : Sh 0 (C c) := by
  intro n hn
  rw [coeff_C] at hn
  split_ifs at hn with h
  · subst h; simp
  · exact absurd rfl hn

theorem sh_one : Sh 0 (1 : R[X]) := by
  rw [← C_1]; exact sh_C 1

theorem sh_X : Sh 1 (X : R[X]) := by
  intro n hn
  rw [coeff_X] at hn
  split_ifs at hn with h
  · subst h; simp
  · exact absurd rfl hn

theorem sh_X_pow (m : ℕ) : Sh m (X ^ m : R[X]) := by
  intro n hn
  rw [coeff_X_pow] at hn
  split_ifs at hn with h
  · subst h; exact ⟨le_rfl, ⟨n, rfl⟩⟩
  · exact absurd rfl hn

theorem Sh.X_mul {d : ℤ} {P : R[X]} (h : Sh d P) : Sh (d + 1) (X * P) :=
  (sh_X.mul h).congr (by ring)

end Sh

section ShRing

variable {R : Type*} [Ring R]

theorem Sh.neg {d : ℤ} {P : R[X]} (h : Sh d P) : Sh d (-P) := by
  intro n hn
  rw [coeff_neg] at hn
  exact h n (fun h0 => hn (by rw [h0, neg_zero]))

theorem Sh.sub {d : ℤ} {P Q : R[X]} (hP : Sh d P) (hQ : Sh d Q) : Sh d (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

theorem sh_one_sub_X_sq : Sh 2 (1 - X ^ 2 : R[X]) :=
  (sh_one.add_two.congr (by norm_num)).sub (sh_X_pow 2)

theorem sh_X_sq_sub_one : Sh 2 (X ^ 2 - 1 : R[X]) :=
  (sh_X_pow 2).sub (sh_one.add_two.congr (by norm_num))

/-- Even and odd evaluation. -/
theorem Sh.eval_neg {d : ℤ} {P : R[X]} (h : Sh d P) (z : R) :
    P.eval (-z) = (if Even d then 1 else -1) * P.eval z := by
  rw [eval_eq_sum, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h2 := (h n (mem_support_iff.mp hn)).2
  split_ifs with hd
  · have : Even n := by
      have := (Int.even_add.mp h2).mpr hd
      exact (Int.even_coe_nat n).mp this
    rw [this.neg_pow, one_mul]
  · have : Odd n := by
      have hd' : ¬ Even ((n : ℤ)) := fun hn' => hd ((Int.even_add.mp h2).mp hn')
      exact Nat.not_even_iff_odd.mp (fun hn' => hd' ((Int.even_coe_nat n).mpr hn'))
    rw [this.neg_pow, neg_one_mul, mul_neg]

end ShRing

/-! ### `conjPoly` -/

@[simp] theorem conjPoly_add (P Q : ℂ[X]) : conjPoly (P + Q) = conjPoly P + conjPoly Q :=
  Polynomial.map_add _
@[simp] theorem conjPoly_sub (P Q : ℂ[X]) : conjPoly (P - Q) = conjPoly P - conjPoly Q :=
  Polynomial.map_sub _
@[simp] theorem conjPoly_mul (P Q : ℂ[X]) : conjPoly (P * Q) = conjPoly P * conjPoly Q :=
  Polynomial.map_mul _
@[simp] theorem conjPoly_neg (P : ℂ[X]) : conjPoly (-P) = -conjPoly P :=
  Polynomial.map_neg _
@[simp] theorem conjPoly_pow (P : ℂ[X]) (n : ℕ) : conjPoly (P ^ n) = conjPoly P ^ n :=
  Polynomial.map_pow _ _
@[simp] theorem conjPoly_C (c : ℂ) : conjPoly (C c) = C ((starRingEnd ℂ) c) :=
  Polynomial.map_C _
@[simp] theorem conjPoly_X : conjPoly X = X := Polynomial.map_X _
@[simp] theorem conjPoly_one : conjPoly 1 = 1 := Polynomial.map_one _
@[simp] theorem conjPoly_zero : conjPoly 0 = 0 := Polynomial.map_zero _
@[simp] theorem conjPoly_conjPoly (P : ℂ[X]) : conjPoly (conjPoly P) = P := by
  simp [conjPoly, Polynomial.map_map]

theorem conjPoly_map_ofReal (p : ℝ[X]) : conjPoly (p.map ofRealHom) = p.map ofRealHom := by
  rw [conjPoly, Polynomial.map_map]
  congr 1
  ext x
  simp

theorem conjPoly_expand (P : ℂ[X]) (n : ℕ) :
    conjPoly (expand ℂ n P) = expand ℂ n (conjPoly P) :=
  Polynomial.map_expand

theorem eval_conjPoly (P : ℂ[X]) (z : ℂ) :
    (conjPoly P).eval z = (starRingEnd ℂ) (P.eval ((starRingEnd ℂ) z)) := by
  rw [conjPoly, eval_map, ← Polynomial.eval₂_hom, Complex.conj_conj]

theorem eval_conjPoly_ofReal (P : ℂ[X]) (x : ℝ) :
    (conjPoly P).eval (x : ℂ) = (starRingEnd ℂ) (P.eval (x : ℂ)) := by
  rw [eval_conjPoly, Complex.conj_ofReal]

theorem Sh.conjPoly {d : ℤ} {P : ℂ[X]} (h : Sh d P) : Sh d (conjPoly P) := h.map _

theorem eval_map_ofReal (p : ℝ[X]) (y : ℝ) :
    (p.map ofRealHom).eval (y : ℂ) = ((p.eval y : ℝ) : ℂ) := by
  rw [eval_map]
  exact Polynomial.eval₂_hom ofRealHom y

/-- `P(z)P*(z) = |P(z)|²` at a real point. -/
theorem mul_conjPoly_eval_ofReal (P : ℂ[X]) (x : ℝ) :
    P.eval (x : ℂ) * (conjPoly P).eval (x : ℂ) = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [eval_conjPoly_ofReal, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem isRePart_eval {Pt : ℝ[X]} {P : ℂ[X]} (h : IsRePart Pt P) (x : ℝ) :
    Pt.eval x = (P.eval (x : ℂ)).re := by
  set n := max Pt.natDegree P.natDegree + 1
  rw [eval_eq_sum_range' (n := n) (by omega), eval_eq_sum_range' (n := n) (by omega),
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-! ### Real coefficients and even polynomials -/

/-- A complex polynomial equal to its conjugate has real coefficients. -/
theorem exists_real_of_conjPoly_eq {A : ℂ[X]} (h : conjPoly A = A) :
    ∃ a : ℝ[X], a.map ofRealHom = A := by
  have hl : A ∈ lifts ofRealHom := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨(A.coeff n).re, ?_⟩
    have hc : (starRingEnd ℂ) (A.coeff n) = A.coeff n := by
      have := congrArg (fun p => p.coeff n) h
      simpa [conjPoly, coeff_map] using this
    have him : (A.coeff n).im = 0 := by
      have := congrArg Complex.im hc
      simp at this
      linarith
    apply Complex.ext <;> simp [him]
  exact (mem_lifts A).mp hl

theorem expand_contract_of_even {R : Type*} [CommSemiring R] {a : R[X]} (h : IsEvenPoly a) :
    expand R 2 (contract 2 a) = a := by
  ext n
  rw [coeff_expand (by norm_num)]
  split_ifs with hn
  · rw [coeff_contract (by norm_num), Nat.div_mul_cancel hn]
  · exact (h n (Nat.odd_iff.mpr (by omega))).symm

theorem isEvenPoly_of_sh {R : Type*} [Semiring R] {d : ℤ} (hd : Even d) {P : R[X]} (h : Sh d P) :
    IsEvenPoly P := by
  intro n hn
  by_contra hc
  have := (Int.even_add.mp (h n hc).2).mpr hd
  exact (Nat.not_even_iff_odd.mpr hn) ((Int.even_coe_nat n).mp this)

theorem sh_expand {R : Type*} [CommSemiring R] (w : R[X]) :
    Sh (2 * w.natDegree : ℕ) (expand R 2 w) := by
  intro n hn
  rw [coeff_expand (by norm_num)] at hn
  split_ifs at hn with h2
  · obtain ⟨m, rfl⟩ := h2
    have : m ≤ w.natDegree := le_natDegree_of_ne_zero (by simpa using hn)
    refine ⟨by push_cast; omega, ⟨m + w.natDegree, by push_cast; ring⟩⟩
  · exact absurd rfl hn

/-! ### Nonnegativity at a limit point -/

theorem nonneg_of_mem_closure (g : ℝ[X]) {T : Set ℝ} (h : ∀ y ∈ T, 0 ≤ g.eval y) {y₀ : ℝ}
    (hy : y₀ ∈ closure T) : 0 ≤ g.eval y₀ := by
  have hc : IsClosed {y : ℝ | 0 ≤ g.eval y} := isClosed_le continuous_const g.continuous
  exact closure_minimal h hc hy

end QCertBench.QSPCHAR
