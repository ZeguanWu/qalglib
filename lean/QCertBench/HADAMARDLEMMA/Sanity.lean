import QCertBench.HADAMARDLEMMA.Main

/-!
# HADAMARDLEMMA: sanity checks

The definitions say what the sources say, and the hypotheses can hold together
(AGENTS.md §3 step 2.3).
* `ad_apply`, `ad_eq_lieAlgebra_ad`: `ad A B = AB − BA = ⁅A, B⁆`, and `ad A` is Mathlib's
  `LieAlgebra.ad ℝ 𝔸 A` as a linear map; `bracketN_two`: `[A, B]_2 = [A, [A, B]]`.
* `remainder_one_one`, `remainder_two_one`: (47) for `s = 1, p = 1` and `s = 2, p = 1`, computed
  from the definition, are the integrals the printed formula gives.
* `eq46_p_zero_false`: for `p = 0`, (46) is false (reading choice R9 in `ITEM.md`).
* `antiHermitian_hyps`: the hypothesis of (49) holds for nonzero, non-commuting layers.

Consequences of the proved `statement`, as the brief asks:
* `commuting`: for commuting `A, B`, `ad_A^n(B) = 0` for `n ≥ 1` and `e^ABe^{−A} = B`;
* `nilpotent`: if `ad_A^N(B) = 0`, the series (89) is the finite sum `∑_{n<N} ad_A^n(B)/n!`;
  `nilpotent_example`: `A = E₁₂`, `B = E₂₁` (`ad_A^3(B) = 0`), `e^ABe^{−A} = B + [A, B] − A`;
* `theorem10_one_one`: `p = 1`, `s = 1` of Theorem 10 is
  `e^{τA}Be^{−τA} = B + ∫₀^τ e^{τ₂A}[A, B]e^{−τ₂A} dτ₂` (so `C₀ = B`).
-/

namespace QCertBench.HADAMARDLEMMA.Sanity

open Matrix
open scoped Matrix.Norms.L2Operator Nat

section Banach

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem ad_apply (A B : 𝔸) : ad A B = A * B - B * A ∧ ad A B = ⁅A, B⁆ := by
  refine ⟨by simp [ad], ?_⟩
  rw [Ring.lie_def]; simp [ad]

attribute [local instance] LieRing.ofAssociativeRing in
/-- `ad A` is Mathlib's `LieAlgebra.ad ℝ 𝔸 A` for the commutator Lie ring of `𝔸`. -/
theorem ad_eq_lieAlgebra_ad (A : 𝔸) : (ad A : 𝔸 →ₗ[ℝ] 𝔸) = LieAlgebra.ad ℝ 𝔸 A := by
  ext B; simp [ad, Ring.lie_def]

omit [NormedAlgebra ℝ 𝔸] in
theorem bracketN_two (A B : 𝔸) : bracketN A B 2 = ⁅A, ⁅A, B⁆⁆ := rfl

end Banach

/-- (47) for `s = 1`, `p = 1`: `𝒞(τ) = ∫₀^τ dτ₂ e^{τ₂A₁} ad_{A₁}(B) e^{−τ₂A₁}`. -/
theorem remainder_one_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A₁ B : Matrix ι ι ℂ) (τ : ℝ) :
    remainder ![A₁] B 1 τ =
      ∫ τ₂ in (0 : ℝ)..τ, NormedSpace.exp (τ₂ • A₁) * (A₁ * B - B * A₁) *
        NormedSpace.exp (-(τ₂ • A₁)) := by
  simp [remainder, Finset.Nat.antidiagonalTuple_one, Finset.filter_singleton, nestedAd, ad,
    List.ofFn_succ]

/-- (47) for `s = 2`, `p = 1`: `𝒞(τ) = e^{τA₂} (∫₀^τ dτ₂ e^{τ₂A₁} ad_{A₁}(B) e^{−τ₂A₁}) e^{−τA₂}
+ ∫₀^τ dτ₂ e^{τ₂A₂} ad_{A₂}(B) e^{−τ₂A₂}` (the terms `k = 1, q₁ = 1` and
`k = 2, (q₁, q₂) = (0, 1)`). -/
theorem remainder_two_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A₁ A₂ B : Matrix ι ι ℂ)
    (τ : ℝ) :
    remainder ![A₁, A₂] B 1 τ =
      NormedSpace.exp (τ • A₂) *
          (∫ τ₂ in (0 : ℝ)..τ, NormedSpace.exp (τ₂ • A₁) * (A₁ * B - B * A₁) *
            NormedSpace.exp (-(τ₂ • A₁))) *
          NormedSpace.exp (-(τ • A₂)) +
        ∫ τ₂ in (0 : ℝ)..τ, NormedSpace.exp (τ₂ • A₂) * (A₂ * B - B * A₂) *
          NormedSpace.exp (-(τ₂ • A₂)) := by
  simp only [remainder, Fin.sum_univ_two]
  simp [Finset.sum_filter, Finset.Nat.antidiagonalTuple_one, Finset.Nat.antidiagonalTuple_two,
    Finset.filter_singleton, Finset.Nat.sum_antidiagonal_succ, nestedAd, ad,
    List.ofFn_succ, Fin.castLE]

/-- For `p = 0`, (46) is false: with no layers (`s = 0`) and `B = 1` on `ℂ¹`, the conjugation is
`1`, while `𝒞 = 0` and the polynomial part is empty. -/
theorem eq46_p_zero_false :
    ¬ ∃ C : Fin 0 → Matrix (Fin 1) (Fin 1) ℂ, ∀ τ : ℝ,
      conj (s := 0) ![] 1 τ = ∑ j : Fin 0, (τ ^ (j : ℕ)) • C j + remainder ![] 1 0 τ := by
  rintro ⟨C, hC⟩
  have h := congrFun (congrFun (hC 0) 0) 0
  simp [conj, remainder] at h

/-- The hypothesis of (49): `iσ_x` and `iσ_z` are anti-Hermitian, nonzero and do not commute. -/
theorem antiHermitian_hyps :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Complex.I • !![0, 1; 1, 0], Complex.I • !![1, 0; 0, -1]]
    (∀ k, (A k)ᴴ = -A k) ∧ A 0 * A 1 ≠ A 1 * A 0 := by
  intro A
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [A]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01

section Consequences

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Commuting `A, B`: the expansion (89) is just `B`. -/
theorem commuting (A B : 𝔸) (h : Commute A B) :
    (∀ n, 1 ≤ n → (ad A ^ n) B = 0) ∧ NormedSpace.exp A * B * NormedSpace.exp (-A) = B := by
  have h1 : ad A B = 0 := by rw [ad_apply', h.eq, sub_self]
  have hn : ∀ n, 1 ≤ n → (ad A ^ n) B = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ, clm_mul_apply, h1, map_zero]
  refine ⟨hn, ?_⟩
  have hs := (statement.1.1 𝔸 A B).2
  have hs' : HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) • (ad A ^ n) B) B := by
    convert hasSum_single (f := fun n : ℕ => ((n ! : ℝ)⁻¹) • (ad A ^ n) B) 0
      (fun n hn0 => by rw [hn n (Nat.one_le_iff_ne_zero.2 hn0), smul_zero]) using 1
    simp
  exact hs.unique hs'

/-- Nilpotent `ad_A`: if `ad_A^N(B) = 0`, then `e^ABe^{−A} = ∑_{n<N} ad_A^n(B)/n!`. -/
theorem nilpotent (A B : 𝔸) (N : ℕ) (hN : (ad A ^ N) B = 0) :
    NormedSpace.exp A * B * NormedSpace.exp (-A) =
      ∑ n ∈ Finset.range N, ((n ! : ℝ)⁻¹) • (ad A ^ n) B := by
  have hs := (statement.1.1 𝔸 A B).2
  have hz : ∀ n, N ≤ n → (ad A ^ n) B = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, clm_mul_apply, hN, map_zero]
  exact hs.unique (hasSum_sum_of_ne_finset_zero fun n hn => by
    rw [hz n (by simpa using hn), smul_zero])

end Consequences

/-- `E₁₂`. -/
def E12 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- `E₂₁`. -/
def E21 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- `A = E₁₂`, `B = E₂₁`: `[A, B] = diag(1, −1)`, `[A, [A, B]] = −2A`, `ad_A^3(B) = 0`, and
`e^ABe^{−A} = B + [A, B] + (1/2!)[A, [A, B]] = B + [A, B] − A = !![1, −1; 1, −1]`. -/
theorem nilpotent_example :
    NormedSpace.exp E12 * E21 * NormedSpace.exp (-E12) = !![1, -1; 1, -1] := by
  have h1 : ad E12 E21 = !![1, 0; 0, -1] := by
    rw [ad_apply']
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12, E21]
  have h2 : ad E12 (!![1, 0; 0, -1]) = !![0, -2; 0, 0] := by
    rw [ad_apply']
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12]
    norm_num
  have h3 : ad E12 (!![0, -2; 0, 0]) = 0 := by
    rw [ad_apply']
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12]
  have hpow : ∀ n : ℕ, (ad E12 ^ (n + 1)) E21 = ad E12 ((ad E12 ^ n) E21) := fun n => by
    rw [pow_succ', clm_mul_apply]
  have hp0 : (ad E12 ^ 0) E21 = E21 := rfl
  have hp1 : (ad E12 ^ 1) E21 = !![1, 0; 0, -1] := by rw [hpow, hp0, h1]
  have hp2 : (ad E12 ^ 2) E21 = !![0, -2; 0, 0] := by rw [hpow, hp1, h2]
  have hN : (ad E12 ^ 3) E21 = 0 := by rw [hpow, hp2, h3]
  rw [nilpotent E12 E21 3 hN, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hp0, hp1, hp2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [E21]

/-- `p = 1`, `s = 1` of Theorem 10: `e^{τA}Be^{−τA} = B + ∫₀^τ e^{τ₂A}[A, B]e^{−τ₂A} dτ₂`. -/
theorem theorem10_one_one {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (τ : ℝ) :
    NormedSpace.exp (τ • A) * B * NormedSpace.exp (-(τ • A)) =
      B + ∫ τ₂ in (0 : ℝ)..τ, NormedSpace.exp (τ₂ • A) * (A * B - B * A) *
        NormedSpace.exp (-(τ₂ • A)) := by
  obtain ⟨C, hC⟩ := (statement.2.2 ι 1 ![A] B 1).1 le_rfl
  have hconj : ∀ t : ℝ, conj ![A] B t =
      NormedSpace.exp (t • A) * B * NormedSpace.exp (-(t • A)) := by
    intro t; simp [conj, List.ofFn_succ]
  have h0 := hC 0
  have hτ := hC τ
  rw [remainder_one_one, hconj] at h0 hτ
  simp at h0
  rw [hτ, Fin.sum_univ_one, ← h0]
  simp

end QCertBench.HADAMARDLEMMA.Sanity
