import QCertBench.TAYLORGATES.Prep
import QCertBench.TAYLORSIM.Final

/-!
# TAYLORGATES: the hypotheses can hold together (sanity)

Witnesses that the hypotheses of every claim of `QCertBench.TAYLORGATES.Statement` can hold at once, so no
claim is vacuous: a circuit `B_t` with `1 + K + K d` two-qubit gates for `K = 1`; for `SegError`, a full
segment (`2^d α t_max = r ln 2`) with a Hermitian `H`, a `select(H)` box (TAYLORSIM's `OracleForm`), a
density operator and the tail bound.
-/

namespace QCertBench.TAYLORGATES

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.DENSITY QCertBench.TAYLORSIM

noncomputable section

/-- `Prep`'s hypotheses: `α = 1`, `x = ln 2`, `c = 1`. -/
theorem prep_hyps : (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ Real.log 2 ∧ |(1 : ℝ)| ≤ 1 :=
  ⟨one_pos, (Real.log_pos (by norm_num)).le, by norm_num⟩

/-- `Gates`' hypotheses, for `K = 1`, `d = 1` and `B_t = prepCirc (ln 2) 1 1 1`: three gates
(`1 + K + K d`), each of arity at most 2. -/
theorem gates_hyps :
    1 ≤ 1 ∧ Circuit.size (prepCirc (Real.log 2) 1 1 1) = anc 1 1 ∧
      MCGATE.TwoQubit (prepCirc (Real.log 2) 1 1 1) := by
  refine ⟨le_rfl, rfl, ?_⟩
  intro i hi
  simp only [prepCirc, unaryCirc, QPE.hadamards, Circuit.mapWires, List.ofFn_succ, List.ofFn_zero,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, List.finRange_succ, List.finRange_zero] at hi
  rcases hi with rfl | rfl | rfl <;> simp [unaryInstr, QFT.hInstr]

/-- The box `select(H)` for `H_ℓ = 1` on one label and no system qubit. -/
def hs0 : Fin (2 ^ 0) → Op 0 := fun _ => 1

lemma hs0_unitary : ∀ ℓ, hs0 ℓ ∈ unitaryGroup (Qubits 0) ℂ := fun _ => one_mem _

/-- `SegError`'s hypotheses with `d = n = 0`, `K = r = 1`, `α = 1`, `t_max = ln 2` (a full segment),
`δ = ∑_{k>1} (ln 2)^k/k!`, `H_ℓ = 1`, the box LCUEXACT's `select`, `t = t_max` and `σ = |0⟩⟨0|`. -/
theorem segError_hyps :
    1 ≤ (1 : ℕ) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ Real.log 2 ∧
      (2 : ℝ) ^ 0 * 1 * Real.log 2 ≤ ((1 : ℕ) : ℝ) * Real.log 2 ∧
      DYSONTRUNC.expTail (1 + 1) (Real.log 2) ≤ DYSONTRUNC.expTail (1 + 1) (Real.log 2) ∧
      (∀ ℓ, hs0 ℓ ∈ unitaryGroup (Qubits 0) ℂ) ∧ (ham (fun _ => (1 : ℝ)) hs0).IsHermitian ∧
      IsSelectH hs0 (LCUEXACT.select 0 hs0) ∧ Real.log 2 ∈ Set.Icc 0 (Real.log 2) ∧
      IsDensity (ketbra (ket (0 : Qubits 0))) := by
  have hl : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  refine ⟨le_rfl, one_pos, hl, by norm_num, le_rfl, hs0_unitary, ?_, ?_, ⟨hl, le_rfl⟩, ?_⟩
  · have h : ham (fun _ => (1 : ℝ)) hs0 = 1 := by
      simp [ham, hs0]
    rw [h]
    exact isHermitian_one
  · exact (oracleForm 0 0 (2 ^ 0) hs0 hs0_unitary le_rfl).1
  · exact isDensity_ketbra (by simp [ket])

/-- `Order`'s hypothesis: `ε = 1`. -/
theorem order_hyps : (0 : ℝ) < 1 := one_pos

/-! ## Every parameter value (added 2026-11-23, after the substitute review's note N3) -/

/-- `Gates`' hypotheses on `B_t` hold for every `x, c, K, d`. -/
theorem gates_hyps_all (x c : ℝ) (K d : ℕ) :
    Circuit.size (prepCirc x c K d) = anc K d ∧ MCGATE.TwoQubit (prepCirc x c K d) :=
  ⟨size_prepCirc x c K d, twoQubit_prepCirc x c K d⟩

/-- `H_ℓ = 1` for every label. -/
def hsOne (d n : ℕ) : Fin (2 ^ d) → Op n := fun _ => 1

/-- The longest time allowed, `t_max = r ln 2 / (2^d α)` (a full segment). -/
def tmaxFull (d r : ℕ) (α : ℝ) : ℝ := r * Real.log 2 / (2 ^ d * α)

/-- `SegError`'s hypotheses hold together for every `d, n, K`, every `r ≥ 1` and every `α > 0`: a full segment
(`2^d α t_max = r ln 2`), `δ = ∑_{k>K}(ln 2)^k/k!`, `H_ℓ = 1` (so `H = 2^d α·1` is Hermitian), the box
LCUEXACT's `select`, `t = t_max` and `σ = |0⟩⟨0|`. -/
theorem segError_hyps_all (d n K r : ℕ) (hr : 1 ≤ r) (α : ℝ) (hα : 0 < α) :
    1 ≤ r ∧ 0 < α ∧ 0 ≤ tmaxFull d r α ∧ 2 ^ d * α * tmaxFull d r α ≤ r * Real.log 2 ∧
      DYSONTRUNC.expTail (K + 1) (Real.log 2) ≤ DYSONTRUNC.expTail (K + 1) (Real.log 2) ∧
      (∀ ℓ, hsOne d n ℓ ∈ unitaryGroup (Qubits n) ℂ) ∧ (ham (fun _ => α) (hsOne d n)).IsHermitian ∧
      IsSelectH (hsOne d n) (LCUEXACT.select d (hsOne d n)) ∧
      tmaxFull d r α ∈ Set.Icc 0 (tmaxFull d r α) ∧ IsDensity (ketbra (ket (0 : Qubits n))) := by
  have hl : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have h2 : (0 : ℝ) < 2 ^ d * α := by positivity
  have ht : 0 ≤ tmaxFull d r α := div_nonneg (mul_nonneg (Nat.cast_nonneg r) hl) h2.le
  have hu : ∀ ℓ, hsOne d n ℓ ∈ unitaryGroup (Qubits n) ℂ := fun _ => one_mem _
  refine ⟨hr, hα, ht, le_of_eq ?_, le_rfl, hu, ?_, (oracleForm d n (2 ^ d) _ hu le_rfl).1,
    ⟨ht, le_rfl⟩, isDensity_ketbra (norm_ket 0)⟩
  · rw [tmaxFull]
    field_simp
  · show (ham (fun _ => α) (hsOne d n))ᴴ = _
    simp only [ham, hsOne, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]

end

end QCertBench.TAYLORGATES
