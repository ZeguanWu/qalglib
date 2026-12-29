import QAlgLib.CTADAPTIVE.Channel
import QAlgLib.FVDG.Main
import QAlgLib.TRACEDIST.Pure

/-!
# CTADAPTIVE: one good branch (the first half of the proof of Claim 4.5)

For a circuit `ℬ`, a pure input `χ` and a target `ψ` with
`½ ‖ℬ(|χ⟩⟨χ|) − |ψ⟩⟨ψ| ⊗ |0^a⟩⟨0^a|‖₁ ≤ ε`, GKW24 pp. 23–24:
* (61)–(62): the branches are pure, `ℬ(|χ⟩⟨χ|) = ∑_r |v_r⟩⟨v_r|` with `v_r = K_r(χ ⊗ |0^a⟩)` and
  `p_r = ‖v_r‖²`. The source's `|π_r⟩` is `v_r` normalized.
* (63): `F = ⟨0^a|⟨ψ| ℬ(|χ⟩⟨χ|) |ψ⟩|0^a⟩ ≥ (1 − ε)² ≥ 1 − 2ε`, from the Fuchs–van de Graaf
  inequality (item `FVDG`; the source cites [Wil11, Theorem 9.3.1]).
* (64): so `∑_r p_r F_r ≥ 1 − 2ε` with `F_r = |⟨ψ|⟨0^a|π_r⟩|²`.
* Markov's inequality, twice: `F_r ≥ 1 − 6ε` with probability at least `2/3`, and
  `𝒯_r ≤ 2 ∑_r p_r 𝒯_r` with probability at least `1/2`. So some branch has both (`exists_good`).

Claim 4.5 uses `χ = |0^n⟩`, Claim 4.11 uses `χ = |ι⟩` and the circuit `I ⊗ 𝒜`.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.FIDELITY
open scoped ENNReal ComplexOrder InnerProductSpace

noncomputable section

variable {n a N : ℕ}

/-! ### Markov's inequality -/

/-- **Markov's inequality** for the masses `P`: if `∑ P X ≤ x < ∞`, the mass of `{X > c x}` is at
most `1/c`. -/
lemma markov {ι : Type*} {P X : ι → ℝ≥0∞} {x c : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : ∑' r, P r * X r ≤ x) : ∑' r, {r | c * x < X r}.indicator P r ≤ c⁻¹ := by
  by_cases h0 : x = 0
  · have hz : ∀ r, {r | c * x < X r}.indicator P r = 0 := fun r => by
      refine Set.indicator_apply_eq_zero.2 fun hr => ?_
      have h1 := ENNReal.tsum_eq_zero.1 (le_antisymm (h.trans h0.le) (zero_le)) r
      exact (mul_eq_zero.1 h1).resolve_right (ne_of_gt (lt_of_le_of_lt (zero_le) hr))
    simp only [hz, tsum_zero, zero_le]
  · have h1 : (∑' r, {r | c * x < X r}.indicator P r) * (c * x) ≤ x := by
      rw [← ENNReal.tsum_mul_right]
      refine (ENNReal.tsum_le_tsum fun r => ?_).trans h
      by_cases hr : c * x < X r
      · rw [Set.indicator_of_mem (by exact hr)]
        gcongr
      · rw [Set.indicator_of_notMem (by exact hr), zero_mul]
        exact zero_le
    have h2 : (∑' r, {r | c * x < X r}.indicator P r) * c * x ≤ 1 * x := by
      rwa [one_mul, mul_assoc]
    exact ENNReal.le_inv_iff_mul_le.2 ((ENNReal.mul_le_mul_iff_left h0 hx).1 h2)

/-- Two averages at once: for a distribution `P`, some `r` with `P r ≠ 0` has `X r` at most `3` times
its average and `Y r` at most twice its average, since `2/3 + 1/2 > 1`. -/
lemma exists_le_average {ι : Type*} {P X Y : ι → ℝ≥0∞} {x y : ℝ≥0∞} (hP : ∑' r, P r = 1)
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hX : ∑' r, P r * X r ≤ x) (hY : ∑' r, P r * Y r ≤ y) :
    ∃ r, P r ≠ 0 ∧ X r ≤ 3 * x ∧ Y r ≤ 2 * y := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ r, P r ≤ {r | 3 * x < X r}.indicator P r + {r | 2 * y < Y r}.indicator P r := by
    intro r
    by_cases h0 : P r = 0
    · rw [h0]
      exact zero_le
    by_cases h3 : 3 * x < X r
    · rw [Set.indicator_of_mem (by exact h3)]
      exact le_self_add
    · rw [Set.indicator_of_mem (s := {r | 2 * y < Y r}) (by exact hcon r h0 (not_lt.1 h3))]
      exact le_add_self
  have h2 : (1 : ℝ≥0∞) ≤ 3⁻¹ + 2⁻¹ := by
    calc (1 : ℝ≥0∞) = ∑' r, P r := hP.symm
      _ ≤ ∑' r, ({r | 3 * x < X r}.indicator P r + {r | 2 * y < Y r}.indicator P r) :=
          ENNReal.tsum_le_tsum h1
      _ = ∑' r, {r | 3 * x < X r}.indicator P r + ∑' r, {r | 2 * y < Y r}.indicator P r :=
          ENNReal.tsum_add
      _ ≤ 3⁻¹ + 2⁻¹ := add_le_add (markov hx hX) (markov hy hY)
  have h3 : (3⁻¹ + 2⁻¹ : ℝ≥0∞) < 1 := by
    have e : (3⁻¹ + 2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (5 / 6) := by
      rw [show (5 / 6 : ℝ) = 3⁻¹ + 2⁻¹ by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [e, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
  exact absurd h2 (not_le.2 h3)

/-! ### The branches on a pure input -/

namespace AdaptiveCircuit

/-- `v_r = K_r(χ ⊗ |0^a⟩)`, the unnormalized state of the branch `r` (GKW24 (62)). -/
def out (ℬ : AdaptiveCircuit N a) (χ : State N) (r : List (Fin 2)) : State (N + a) :=
  act (ℬ.kraus r) (tensor χ (ket 0))

variable {ℬ : AdaptiveCircuit N a} {χ ψ : State N} {ε : ℝ}

/-- **(61)–(62)**: on a pure input the output is the mixture of the pure states `v_r`. -/
lemma hasSum_out (h : ℬ.Halts) : HasSum (fun r => ketbra (ℬ.out χ r)) (ℬ.map (ketbra χ)) := by
  have h1 := hasSum_map h (ketbra χ)
  simp only [conj_ketbra_zero] at h1
  exact h1

/-- `⟨w| ℬ(|χ⟩⟨χ|) |w⟩ = ∑_r |⟨v_r|w⟩|²`. -/
lemma hasSum_overlap (h : ℬ.Halts) (w : State (N + a)) :
    HasSum (fun r => ‖⟪ℬ.out χ r, w⟫_ℂ‖ ^ 2) (trace (ℬ.map (ketbra χ) * ketbra w)).re := by
  have h1 : HasSum (fun r => trace (ketbra (ℬ.out χ r) * ketbra w))
      (trace (ℬ.map (ketbra χ) * ketbra w)) :=
    (hasSum_out h).map ((traceAddMonoidHom (Qubits (N + a)) ℂ).comp
      (AddMonoidHom.mulRight (ketbra w))) (continuous_id.matrix_mul continuous_const).matrix_trace
  have h2 := Complex.hasSum_re h1
  simpa only [trace_ketbra_mul_ketbra, Complex.ofReal_re] using h2

/-- **(63)**: `F = ⟨0^a|⟨ψ| ℬ(|χ⟩⟨χ|) |ψ⟩|0^a⟩ ≥ (1 − ε)² ≥ 1 − 2ε`. -/
lemma overlap_ge (h : ℬ.Halts) (hχ : ‖χ‖ = 1) (hψ : ‖ψ‖ = 1) (hε : ε < 1)
    (hd : traceDist (ℬ.map (ketbra χ)) (kron (ketbra ψ) (proj 0)) ≤ ε) :
    1 - 2 * ε ≤ (trace (ℬ.map (ketbra χ) * ketbra (tensor ψ (ket 0)))).re := by
  have hρ := isDensity_map h (isDensity_ketbra hχ)
  have hw : ‖tensor ψ (ket (0 : Qubits a))‖ = 1 := by rw [norm_tensor, hψ, norm_ket, one_mul]
  rw [kron_ketbra_zero] at hd
  have h1 := (FVDG.block_claim _ _ _ hρ (isDensity_ketbra hw)).1.trans hd
  rw [fidelity_ketbra hρ.1, dotProduct_mulVec_eq_trace] at h1
  have h2 := (Real.le_sqrt' (x := 1 - ε) (by linarith)).1 (by linarith)
  nlinarith [sq_nonneg ε]

/-- The error is nonnegative. -/
lemma error_nonneg (hd : traceDist (ℬ.map (ketbra χ)) (kron (ketbra ψ) (proj 0)) ≤ ε) : 0 ≤ ε :=
  (div_nonneg (HELSTROM.traceNorm_nonneg _) zero_le_two).trans hd

/-- **The good branch** (GKW24 p. 24): a branch `r` that occurs, with
`F_r = |⟨v_r|ψ, 0^a⟩|²/‖v_r‖² ≥ 1 − 6ε` and at most twice the expected number of T gates. -/
theorem exists_good (h : ℬ.Halts) (hχ : ‖χ‖ = 1) (hψ : ‖ψ‖ = 1) (hε : ε < 1)
    (hd : traceDist (ℬ.map (ketbra χ)) (kron (ketbra ψ) (proj 0)) ≤ ε) {y : ℝ≥0∞} (hy : y ≠ ⊤)
    (hT : ℬ.expT (ketbra χ) ≤ y) :
    ∃ r, ℬ.out χ r ≠ 0 ∧ (ℬ.branchT r : ℝ≥0∞) ≤ 2 * y ∧
      (1 - 6 * ε) * ‖ℬ.out χ r‖ ^ 2 ≤ ‖⟪ℬ.out χ r, tensor ψ (ket 0)⟫_ℂ‖ ^ 2 := by
  have hε0 := error_nonneg hd
  set w := tensor ψ (ket (0 : Qubits a)) with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_tensor, hψ, norm_ket, one_mul]
  have hp : ∀ r, ℬ.prob r (ketbra χ) = ‖ℬ.out χ r‖ ^ 2 := fun r => ℬ.prob_ketbra r χ
  have hsum : HasSum (fun r => ‖ℬ.out χ r‖ ^ 2) 1 := by
    simpa only [hp] using h _ (isDensity_ketbra hχ)
  -- `g r = p_r (1 − F_r)`
  set g : List (Fin 2) → ℝ := fun r => ‖ℬ.out χ r‖ ^ 2 - ‖⟪ℬ.out χ r, w⟫_ℂ‖ ^ 2 with hg
  have hg0 : ∀ r, 0 ≤ g r := fun r => by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (ℬ.out χ r) w
    rw [hw1, mul_one] at h1
    exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hgs := hsum.sub (hasSum_overlap (χ := χ) h w)
  have hgle : ∑' r, g r ≤ 2 * ε := by
    have h1 := overlap_ge h hχ hψ hε hd
    rw [hgs.tsum_eq]
    linarith
  obtain ⟨r, hr, hX, hY⟩ := exists_le_average
    (P := fun r => ENNReal.ofReal (‖ℬ.out χ r‖ ^ 2))
    (X := fun r => ENNReal.ofReal (g r / ‖ℬ.out χ r‖ ^ 2)) (Y := fun r => (ℬ.branchT r : ℝ≥0∞))
    (x := ENNReal.ofReal (2 * ε)) (y := y)
    (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => sq_nonneg _) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]) ENNReal.ofReal_ne_top hy
    (by
      have h1 : ∀ r, ENNReal.ofReal (‖ℬ.out χ r‖ ^ 2) * ENNReal.ofReal (g r / ‖ℬ.out χ r‖ ^ 2) =
          ENNReal.ofReal (g r) := fun r => by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        by_cases h0 : ‖ℬ.out χ r‖ ^ 2 = 0
        · have h2 : g r = 0 := le_antisymm (by
            rw [hg]
            simp only [h0, zero_sub]
            exact neg_nonpos.2 (sq_nonneg _)) (hg0 r)
          rw [h0, h2, zero_mul]
        · rw [mul_div_cancel₀ _ h0]
      simp only [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hgs.summable]
      exact ENNReal.ofReal_le_ofReal hgle)
    (by simpa only [expT, hp] using hT)
  have hpos : 0 < ‖ℬ.out χ r‖ ^ 2 := by
    by_contra h0
    exact hr (ENNReal.ofReal_eq_zero.2 (not_lt.1 h0))
  refine ⟨r, fun h0 => ?_, hY, ?_⟩
  · rw [h0, norm_zero] at hpos
    norm_num at hpos
  · have h1 : ENNReal.ofReal (g r / ‖ℬ.out χ r‖ ^ 2) ≤ ENNReal.ofReal (6 * ε) := by
      refine hX.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1
    rw [div_le_iff₀ hpos] at h2
    simp only [hg] at h2
    linarith

end AdaptiveCircuit

end

end QAlgLib.CTADAPTIVE
