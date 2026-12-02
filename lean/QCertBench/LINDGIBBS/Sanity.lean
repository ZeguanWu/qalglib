import QCertBench.LINDGIBBS.Statement
import QCertBench.DFT.Basic

/-!
# LINDGIBBS: sanity checks

* The grid: `sgn` takes the values `S^{⌈N⌋} = {−⌈(N−1)/2⌉, …, ⌊(N−1)/2⌋}` without repetition
  (`sgn_bounds`, `sgn_injective`), `ω₀t₀ = 2π/N` (`omega0_mul`), and `N / 2 = ⌈(N−1)/2⌉`
  (`half_eq_ceil`), the form of `Counts`.
* The hypotheses hold together for every grid, every normalized `f`, every `0 ≤ γ ≤ 1`, every
  Hermitian `H` and every family of `m ≥ 1` unitary jumps scaled by `1/√m`:
  - every normalized `f` has a `Prep_f` (`exists_prep`, an orthonormal basis through `|f⟩`);
  - (3.8)'s `V_jump = (∑_a |a⟩⟨a| ⊗ √m A^a)(F_m ⊗ I)` with `b = 0` satisfies (3.7)
    (`vjump38_isJumpEncoding`);
  - together: `setting_exists`.
* Theorem I.3's setting is an instance: the normalized discrete Gaussian `f(t̄) ∝ e^{−t̄²/4σ_t²}` and
  the Metropolis weight `γ(ω̄) = min(1, e^{−βω̄})` (`gaussian_metropolis_setting`).
* **LINDGIBBS-1.** With (1.16)'s `Â^a(ω̄) = ∑_{t̄} e^{−iω̄t̄} f(t̄) A^a(t̄)` (no `1/√N`), (1.17) has no
  unitary solution: for `N = 2`, `H = 0`, one jump `A = I` on one level, the uniform `f` and any `γ`
  with `γ(0) = 1` (the Metropolis weight), the `ω̄ = 0` operator is `√2 · I`, but a unitary has
  entries of modulus at most `1` (`printed_1_17_false`).
-/

namespace QCertBench.LINDGIBBS

open Matrix

noncomputable section

/-! ## The grid -/

theorem sgn_bounds (N : ℕ) (k : Fin N) :
    -((N / 2 : ℕ) : ℤ) ≤ sgn N k ∧ sgn N k ≤ ((N - 1) / 2 : ℕ) := by
  have hk := k.isLt
  unfold sgn
  split_ifs with h <;> constructor <;> omega

theorem sgn_injective (N : ℕ) : Function.Injective (sgn N) := by
  intro k k' h
  have hk := k.isLt
  have hk' := k'.isLt
  unfold sgn at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem omega0_mul (N : ℕ) (hN : N ≠ 0) (t₀ : ℝ) (ht : t₀ ≠ 0) :
    omega0 N t₀ * t₀ = 2 * Real.pi / N := by
  unfold omega0
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp

theorem half_eq_ceil (N : ℕ) (hN : 1 ≤ N) : N / 2 = ⌈((N : ℝ) - 1) / 2⌉₊ := by
  rcases Nat.even_or_odd N with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr1 : 1 ≤ r := by omega
    have hr : (r + r) / 2 = r := by omega
    rw [hr, eq_comm, Nat.ceil_eq_iff (by omega)]
    push_cast [Nat.cast_sub hr1]
    constructor <;> linarith
  · have hr : (2 * r + 1) / 2 = r := by omega
    rw [hr]
    have : ((((2 * r + 1 : ℕ) : ℝ) - 1) / 2) = r := by push_cast; ring
    rw [this, Nat.ceil_natCast]

/-! ## Unitaries have entries of modulus at most one -/

theorem norm_entry_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (r c : ι) : ‖U r c‖ ≤ 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hU) c) c
  rw [mul_apply, one_apply_eq] at h
  have hsum : ∑ s, ‖U s c‖ ^ 2 = 1 := by
    have : ∑ s, ((‖U s c‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_apply, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact_mod_cast this
  have hle : ‖U r c‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun s => ‖U s c‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ r)
  nlinarith [norm_nonneg (U r c)]

/-! ## Every normalized `f` has a `Prep_f` -/

theorem exists_prep {N : ℕ} [NeZero N] (f : Fin N → ℂ) (hf : ∑ t, ‖f t‖ ^ 2 = 1) :
    ∃ P, IsPrep f P := by
  let v : Fin N → EuclideanSpace ℂ (Fin N) := fun _ => WithLp.toLp 2 f
  have hnorm : ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Fin N))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [hf]
  have hv : Orthonormal ℂ (Set.domRestrict ({0} : Set (Fin N)) v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    change inner ℂ (v 0) (v 0) = _
    rw [inner_self_eq_norm_sq_to_K]
    simp [v, hnorm]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (Fin N) ℂ).toBasis.toMatrix b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, fun k => ?_⟩
  rw [Module.Basis.toMatrix_apply]
  simp [hb 0 rfl, v]

/-! ## (3.8): `V_jump` for unitary jumps -/

section Jump

variable {X : Type} [Fintype X] [DecidableEq X]

/-- (3.8) with `b = 0`: `V_jump = (∑_a |a⟩⟨a| ⊗ U_a)(F_m ⊗ I)`, `F_m|0⟩ = ∑_a |a⟩/√m` (item DFT's
`F_m`), for unitaries `U_a = √m A^a`. -/
def vjump38 (m : ℕ) (U : Fin m → Matrix X X ℂ) :
    Matrix ((Fin 1 × Fin m) × X) ((Fin 1 × Fin m) × X) ℂ :=
  Matrix.of fun r c => if r.1.1 = c.1.1 then DFT.dft m r.1.2 c.1.2 * U r.1.2 r.2 c.2 else 0

theorem vjump38_isJumpEncoding (m : ℕ) [NeZero m] (U : Fin m → Matrix X X ℂ)
    (hU : ∀ a, U a ∈ unitaryGroup X ℂ) :
    IsJumpEncoding (B := Fin 1) (fun a => ((Real.sqrt m : ℝ) : ℂ)⁻¹ • U a) (vjump38 m U) := by
  refine ⟨?_, fun j x y => ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext ⟨⟨b, a⟩, x⟩ ⟨⟨b', a'⟩, y⟩
    obtain rfl : b = 0 := Subsingleton.elim _ _
    obtain rfl : b' = 0 := Subsingleton.elim _ _
    have hF := congrFun (congrFun (mem_unitaryGroup_iff'.1 (DFT.dft_mem_unitaryGroup m)) a) a'
    simp only [mul_apply, star_apply, one_apply] at hF
    calc (star (vjump38 m U) * vjump38 m U) ((0, a), x) ((0, a'), y)
        = ∑ a'' : Fin m, ∑ z : X,
          star (DFT.dft m a'' a * U a'' z x) * (DFT.dft m a'' a' * U a'' z y) := by
          simp [mul_apply, Fintype.sum_prod_type, vjump38]
      _ = ∑ a'' : Fin m, star (DFT.dft m a'' a) * DFT.dft m a'' a' *
            ∑ z : X, star (U a'' z x) * U a'' z y := by
          refine Finset.sum_congr rfl fun a'' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [star_mul']; ring
      _ = ∑ a'' : Fin m, star (DFT.dft m a'' a) * DFT.dft m a'' a' * (if x = y then 1 else 0) := by
          refine Finset.sum_congr rfl fun a'' _ => ?_
          have := congrFun (congrFun (mem_unitaryGroup_iff'.1 (hU a'')) x) y
          simp only [mul_apply, star_apply, one_apply] at this
          rw [this]
      _ = (1 : Matrix ((Fin 1 × Fin m) × X) ((Fin 1 × Fin m) × X) ℂ) ((0, a), x) ((0, a'), y) := by
          rw [← Finset.sum_mul, hF, one_apply]
          by_cases h1 : a = a' <;> by_cases h2 : x = y <;> simp [h1, h2]
  · simp only [vjump38, of_apply, ite_true, Matrix.smul_apply, smul_eq_mul, DFT.dft, Fin.val_zero,
      mul_zero, pow_zero, mul_one]

end Jump

/-! ## The hypotheses hold together -/

theorem setting_exists {N : ℕ} [NeZero N] {X : Type} [Fintype X] [DecidableEq X] (t₀ : ℝ)
    (ht : 0 < t₀) (f : Fin N → ℂ) (hf : ∑ t, ‖f t‖ ^ 2 = 1) (γ : Fin N → ℝ)
    (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) (H : Matrix X X ℂ) (hH : H.IsHermitian) (m : ℕ) [NeZero m]
    (U : Fin m → Matrix X X ℂ) (hU : ∀ a, U a ∈ unitaryGroup X ℂ) :
    ∃ P V, InSetting (B := Fin 1) t₀ f γ H (fun a => ((Real.sqrt m : ℝ) : ℂ)⁻¹ • U a) P V := by
  obtain ⟨P, hP⟩ := exists_prep f hf
  exact ⟨P, vjump38 m U, ht, hf, hγ, hH, hP, vjump38_isJumpEncoding m U hU⟩

/-- The discrete Gaussian `f(t̄) = e^{−t̄²/4σ²}/Z`, `Z² = ∑_{t̄} e^{−t̄²/2σ²}` (p. 12's weight). -/
def gaussian (N : ℕ) (t₀ σ : ℝ) (k : Fin N) : ℂ :=
  ((Real.exp (-(tbar N t₀ k) ^ 2 / (4 * σ ^ 2)) /
    Real.sqrt (∑ t : Fin N, Real.exp (-(tbar N t₀ t) ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ)

theorem gaussian_normalized (N : ℕ) [NeZero N] (t₀ σ : ℝ) :
    ∑ t, ‖gaussian N t₀ σ t‖ ^ 2 = 1 := by
  have hpos : 0 < ∑ t : Fin N, Real.exp (-(tbar N t₀ t) ^ 2 / (2 * σ ^ 2)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hsq := Real.sq_sqrt hpos.le
  simp only [gaussian, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
  rw [← Finset.sum_div, hsq]
  rw [div_eq_one_iff_eq hpos.ne']
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  by_cases hσ : σ = 0
  · simp [hσ]
  · field_simp
    ring

/-- The Metropolis weight `γ(ω̄) = min(1, e^{−βω̄})` (p. 25). -/
def metropolis (N : ℕ) (t₀ β : ℝ) (k : Fin N) : ℝ :=
  min 1 (Real.exp (-β * wbar N t₀ k))

theorem metropolis_mem (N : ℕ) (t₀ β : ℝ) (k : Fin N) :
    0 ≤ metropolis N t₀ β k ∧ metropolis N t₀ β k ≤ 1 :=
  ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩

/-- **Theorem I.3's setting is an instance**: the discrete Gaussian `f`, the Metropolis `γ`, any
Hermitian `H` and `m ≥ 1` unitary jumps scaled by `1/√m`. -/
theorem gaussian_metropolis_setting {N : ℕ} [NeZero N] {X : Type} [Fintype X] [DecidableEq X]
    (t₀ σ β : ℝ) (ht : 0 < t₀) (H : Matrix X X ℂ) (hH : H.IsHermitian) (m : ℕ) [NeZero m]
    (U : Fin m → Matrix X X ℂ) (hU : ∀ a, U a ∈ unitaryGroup X ℂ) :
    ∃ P V, InSetting (B := Fin 1) t₀ (gaussian N t₀ σ) (metropolis N t₀ β) H
      (fun a => ((Real.sqrt m : ℝ) : ℂ)⁻¹ • U a) P V :=
  setting_exists t₀ ht _ (gaussian_normalized N t₀ σ) _ (metropolis_mem N t₀ β) H hH m U hU

/-- The register dimension for qubit registers with `b = 0`: `1 + m + c + n` qubits. -/
example (m c n : ℕ) :
    Fintype.card (Reg (2 ^ m) (Fin 1) (CIRCUIT.Qubits c) (CIRCUIT.Qubits n)) =
      2 ^ (1 + m + c + n) := by
  simp [Fintype.card_prod, CIRCUIT.Qubits, pow_add]
  ring

/-! ## LINDGIBBS-1: (1.16) as printed makes (1.17) impossible -/

/-- (1.16) as printed: `Â^a(ω̄) = ∑_{t̄} e^{−iω̄t̄} f(t̄) A^a(t̄)`, without (A1)'s `1/√N`. -/
def oftPrinted {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (t₀ : ℝ) (H : Matrix X X ℂ)
    (f : Fin N → ℂ) (A : Matrix X X ℂ) (k : Fin N) : Matrix X X ℂ :=
  ∑ t : Fin N, (Complex.exp (-(Complex.I * ((wbar N t₀ k * tbar N t₀ t : ℝ) : ℂ))) * f t) •
    heis H A (tbar N t₀ t)

theorem printed_1_17_false (γ : Fin 2 → ℝ) (hγ : γ 0 = 1) :
    ¬ ∃ U ∈ unitaryGroup (Reg 2 (Fin 1) (Fin 1) (Fin 1)) ℂ,
      IsLindEncoding U (fun l : Fin 2 × Fin 1 => ((Real.sqrt (γ l.1) : ℝ) : ℂ) •
        oftPrinted 2 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => ((Real.sqrt 2 : ℝ) : ℂ) / 2) 1
          l.1) := by
  rintro ⟨U, hU, hL⟩
  have he := hL (0, 0) 0 0
  have hev : ∀ r : ℝ, evolve (0 : Matrix (Fin 1) (Fin 1) ℂ) r = 1 := by
    intro r; simp [evolve]
  have hw : wbar 2 1 0 = 0 := by simp [wbar, sgn]
  have hval : oftPrinted 2 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => ((Real.sqrt 2 : ℝ) : ℂ) / 2)
      1 0 0 0 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [oftPrinted, heis, hev, hw, zero_mul, Complex.ofReal_zero, mul_zero, neg_zero,
      Complex.exp_zero, one_mul, mul_one, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, one_apply_eq]
    ring
  have hle : ‖U ((0, (0, 0)), 0) ((0, 0), 0)‖ ≤ 1 := norm_entry_le_one hU _ _
  rw [he] at hle
  simp only [Matrix.smul_apply, smul_eq_mul, hval, hγ, Real.sqrt_one, Complex.ofReal_one, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at hle
  rw [abs_of_pos (Real.sqrt_pos.2 (by norm_num))] at hle
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end

end QCertBench.LINDGIBBS
