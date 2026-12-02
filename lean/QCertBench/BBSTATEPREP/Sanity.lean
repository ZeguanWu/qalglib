import QCertBench.BBSTATEPREP.Statement
import QCertBench.AMPTRANS.Sanity
import QCertBench.AA.Sanity

/-!
# BBSTATEPREP: sanity checks of the statement

Written before the proof (AGENTS.md §3 step 2), from accepted items and local computations only.

* **The hypotheses can hold together** over the whole range the source covers:
  - for every `k`, `n` and `α` with `0 ≤ α_ℓ < 1` there are values and an oracle with Eq. (1)
    (`hyps`);
  - some value is nonzero as soon as some `α_ℓ ≥ 2^{−n}` (`nonzero_of_ge`);
  - then `0 < a < 1` (`a_pos`, `a_lt_one`), so an angle `θ` with `sin²θ = a`, `0 < θ ≤ π/2` exists
    (`angle_hyps`).
* **An `α` where the transduction is exact.** If every `α_ℓ` is a multiple of `2^{−n}`, then
  `α̃ = α`, so the state reached is exactly `|target⟩` (`exact_case`).
* **One label, `d = 1`.** For `k = 0`, any positive vector normalizes to `|0⟩`, so the state reached
  and the target agree (`one_label`).
* **The counts in a small instance** (`k = 1`, `n = 2`, one round):
  - `4` calls of `amp` and `6` Toffoli gates in all (`cost_example`);
  - `2n = 4` Toffoli gates per round, not the `n` printed on p. 3 (`per_round_toffoli`, issue
    AMP-3);
  - each round has two gates on at least `3` qubits that are neither Toffoli gates nor the oracle:
    the multi-controlled `Z` gates of `S_χ` and `S₀`, which the source's "only non-Clifford
    operations are `comp` and `amp`" omits (`reflections_example`, issue BBSP-1).
-/

namespace QCertBench.BBSTATEPREP.Sanity

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AMPTRANS

noncomputable section

/-! ## The hypotheses can hold together -/

/-- For every `k`, `n` and `α` in the source's range: values as in Eq. (1) and an oracle with the
action of Eq. (1) (AMPTRANS's `xorOp`). -/
theorem hyps (k n : ℕ) (α : Qubits k → ℝ) (hα : ∀ e, 0 ≤ α e ∧ α e < 1) :
    ∃ (val : Qubits k → Qubits n) (U : Op (k + n)), IsValue α val ∧ IsAmp val U := by
  obtain ⟨val, U, h1, h2⟩ := AMPTRANS.composite_hypotheses k n α hα
  exact ⟨val, U, ⟨hα, h1⟩, h2⟩

/-- Some value is nonzero as soon as some `α_ℓ ≥ 2^{−n}`. -/
theorem nonzero_of_ge {k n : ℕ} {α : Qubits k → ℝ} {val : Qubits k → Qubits n}
    (hv : IsValue α val) (e : Qubits k) (he : 1 / 2 ^ n ≤ α e) : ∃ e, val e ≠ 0 := by
  refine ⟨e, fun h0 => ?_⟩
  have h1 : 1 ≤ (2 : ℝ) ^ n * α e := by
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    calc (1 : ℝ) = 2 ^ n * (1 / 2 ^ n) := by field_simp
      _ ≤ 2 ^ n * α e := mul_le_mul_of_nonneg_left he h2.le
  have h3 : 1 ≤ ⌊(2 : ℝ) ^ n * α e⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  rw [← hv.2 e, h0, AMPTRANS.toNat_zero] at h3
  exact absurd h3 (by norm_num)

lemma tilde_nonneg {k n : ℕ} (val : Qubits k → Qubits n) (e : Qubits k) : 0 ≤ tilde val e := by
  unfold tilde
  positivity

lemma tilde_lt_one {k n : ℕ} (val : Qubits k → Qubits n) (e : Qubits k) : tilde val e < 1 := by
  unfold tilde
  have h := toNat_lt (val e)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_one h2]
  exact_mod_cast h

lemma norm2_sq {k : ℕ} (v : Qubits k → ℝ) : norm2 v ^ 2 = ∑ e, v e ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun e _ => sq_nonneg (v e))

/-- `a = ‖α̃‖₂²/d < 1`: each `α̃_ℓ < 1`. -/
theorem a_lt_one {k n : ℕ} (val : Qubits k → Qubits n) : norm2 (tilde val) ^ 2 / 2 ^ k < 1 := by
  rw [norm2_sq, div_lt_one (by positivity)]
  have h : ∑ e : Qubits k, tilde val e ^ 2 < ∑ _e : Qubits k, (1 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro e _
    have h0 := tilde_nonneg val e
    have h1 := tilde_lt_one val e
    nlinarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- `a > 0` when some value is nonzero. -/
theorem a_pos {k n : ℕ} (val : Qubits k → Qubits n) (h : ∃ e, val e ≠ 0) :
    0 < norm2 (tilde val) ^ 2 / 2 ^ k := by
  obtain ⟨e, he⟩ := h
  rw [norm2_sq]
  apply div_pos _ (by positivity)
  have hpos : 0 < tilde val e := by
    unfold tilde
    apply div_pos _ (by positivity)
    have : toNat (val e) ≠ 0 := fun h0 => he ((toNat_bijOn (n := n)).injOn (Set.mem_univ _)
      (Set.mem_univ _) (h0.trans (AMPTRANS.toNat_zero n).symm))
    exact_mod_cast Nat.pos_of_ne_zero this
  calc 0 < tilde val e ^ 2 := by positivity
    _ ≤ ∑ e, tilde val e ^ 2 :=
      Finset.single_le_sum (f := fun e => tilde val e ^ 2) (fun e _ => sq_nonneg _)
        (Finset.mem_univ e)

/-- The hypotheses of `Amplify` and `Success` hold together whenever some value is nonzero: an angle
`θ` with `sin²θ = a`, `0 < θ ≤ π/2`. -/
theorem angle_hyps {k n : ℕ} (val : Qubits k → Qubits n) (h : ∃ e, val e ≠ 0) :
    ∃ θ : ℝ, Real.sin θ ^ 2 = norm2 (tilde val) ^ 2 / 2 ^ k ∧ 0 < θ ∧ θ ≤ Real.pi / 2 := by
  have h0 := a_pos val h
  obtain ⟨θ, hθ, -, hθ2, hθ0⟩ := AA.Sanity.angle_exists _ h0.le (a_lt_one val).le
  exact ⟨θ, hθ, hθ0 h0, hθ2⟩

/-! ## The exact case and one label -/

/-- **The exact case.** If every `α_ℓ` is a multiple of `2^{−n}`, the oracle's values give `α̃ = α`:
the state reached, `α̃/‖α̃‖₂`, is exactly `|target⟩`. -/
theorem exact_case {k n : ℕ} {α : Qubits k → ℝ} {val : Qubits k → Qubits n} (hv : IsValue α val)
    (hmul : ∀ e, ∃ j : ℕ, α e = j / 2 ^ n) : tilde val = α ∧ normalized (tilde val) = normalized α := by
  have h : tilde val = α := by
    funext e
    obtain ⟨j, hj⟩ := hmul e
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hfl : ⌊(2 : ℝ) ^ n * α e⌋₊ = j := by
      rw [hj, mul_div_cancel₀ _ h2]
      exact Nat.floor_natCast j
    rw [tilde, hv.2 e, hfl, hj]
  exact ⟨h, by rw [h]⟩

/-- **One label, `d = 1`.** For `k = 0`, any vector with a positive entry normalizes to `|0⟩`. -/
theorem one_label (v : Qubits 0 → ℝ) (hv : 0 < v 0) : normalized v = ket 0 := by
  have hn : norm2 v = v 0 := by
    rw [norm2, Fintype.sum_subsingleton _ 0, Real.sqrt_sq hv.le]
  rw [normalized, Fintype.sum_subsingleton _ 0, hn, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hv.ne'), one_smul]

/-! ## The counts in a small instance -/

/-- `k = 1`, `n = 2`, one round, every outcome `0`: `4` calls of `amp`, `6` Toffoli gates. -/
theorem cost_example :
    Circuit.count isAmp (bbRun 1 2 1 fun _ _ => 0) = 4 ∧
      Circuit.count isToff (bbRun 1 2 1 fun _ _ => 0) = 6 := by
  refine ⟨by decide, by decide⟩

/-- `2n` Toffoli gates per round, not the `n` printed on p. 3 ("a total cost of `n` non-Clifford gates
per round"; issue AMP-3 of item AMPTRANS). -/
theorem per_round_toffoli :
    Circuit.count isToff (round 1 2 (fun _ => 0) (fun _ => 0)) = 4 := by
  decide

/-- Whether a symbol is a gate on at least `3` qubits other than a Toffoli gate. -/
def isBig {k n : ℕ} : (j : ℕ) → BSym k n j → Bool
  | j, BSym.run g => decide (3 ≤ j) && !isToffoli ⟨j, g⟩
  | _, BSym.box _ => false

/-- **The reflections** (issue BBSP-1). With `n = 2`, a round has two gates on at least `3` qubits
that are neither Toffoli gates nor the oracle: the multi-controlled `Z` gates of `S_χ` (on `ref` and
`flag`, `3` qubits) and of `S₀` (on all `8` wires). -/
theorem reflections_example :
    Circuit.count isBig (round 1 2 (fun _ => 0) (fun _ => 0)) = 2 := by
  decide

end

end QCertBench.BBSTATEPREP.Sanity
