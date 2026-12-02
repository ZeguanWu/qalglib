import QCertBench.APPROXREFL.Statement
import QCertBench.SZEGEDYDETECT.Sanity
import QCertBench.SZEGEDYSPEC.Main

/-!
# APPROXREFL: sanity checks of the statement

Nothing here uses the main theorem. The checks:
* `chainHyps_jump`: for every state space with `n ≥ 2` states, the chain that jumps to a uniform
  state (item MARKOV's `family` at `δ = 1`) satisfies `ChainHyps` with the uniform distribution.
* `bits_jump`: its phase gap is at least `2` (item SZEGEDYSPEC's `Δ(P) ≥ 2√δ`, `δ = 1`), so every
  `s ≥ 2` satisfies `2^s Δ(P) ≥ 2π`.
* `exists_box`: for every chain and every encoding, a box that is `W(P)` on the encoded register
  exists.
* `hypotheses_hold`: all hypotheses of `Theorem6` hold together, for every `n ≥ 2`, every `k` and
  every `s ≥ 2`.
* `exists_orth`: property 3 is not vacuous: `A + B` has a non-zero vector orthogonal to `|π⟩`.
-/

namespace QCertBench.APPROXREFL.Sanity

open scoped InnerProductSpace
open Matrix QCertBench.CIRCUIT
open QCertBench.SZEGEDYSPEC (walkA walkB walkOp proj spanOf phaseGap)
open QCertBench.JORDANROT (refl)
open QCertBench.BACKTRACK (IsReflBox)

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The uniform distribution. -/
abbrev unif (X : Type) [Fintype X] : X → ℝ := fun _ => 1 / (Fintype.card X : ℝ)

/-- The chain that jumps to a uniform state: item MARKOV's `family` at `δ = 1`, every entry
`1/n`. -/
abbrev jump (X : Type) [Fintype X] [DecidableEq X] : Matrix X X ℝ :=
  MARKOV.Sanity.family (unif X) 1

lemma nonempty_of_two_le (h2 : 2 ≤ Fintype.card X) : Nonempty X :=
  Fintype.card_pos_iff.1 (by omega)

/-- **The hypotheses hold** for every state space with at least two states. -/
theorem chainHyps_jump (h2 : 2 ≤ Fintype.card X) : ChainHyps (jump X) (unif X) := by
  haveI := nonempty_of_two_le h2
  have h := SZEGEDYDETECT.Sanity.detectHyps_family (X := X) (δ := 1) (ε := 1) one_pos le_rfl
    one_pos le_rfl
  exact ⟨h.stochastic, h.ergodic,
    SZEGEDYDETECT.Sanity.uniform_stationary h.stochastic h.symmetric,
    SZEGEDYDETECT.Sanity.uniform_reversible h.symmetric, h2⟩

/-- Its phase gap is at least `2`: item SZEGEDYSPEC's `Δ(P) ≥ 2√δ` with eigenvalue gap `δ ≥ 1`. -/
theorem two_le_phaseGap_jump (h2 : 2 ≤ Fintype.card X) : 2 ≤ phaseGap (jump X) := by
  haveI := nonempty_of_two_le h2
  have hh := chainHyps_jump h2
  have hgap := (SZEGEDYSPEC.phaseGapBound X (jump X) (unif X) hh.stochastic hh.ergodic
    hh.stationary hh.reversible (by omega)).2
  have hδ := (SZEGEDYDETECT.Sanity.detectHyps_family (X := X) (δ := 1) (ε := 1) one_pos le_rfl
    one_pos le_rfl).δ_le
  have hs : Real.sqrt 1 ≤ Real.sqrt (MARKOV.eigGap (jump X)) := Real.sqrt_le_sqrt hδ
  rw [Real.sqrt_one] at hs
  linarith

/-- Every `s ≥ 2` satisfies `2^s Δ(P) ≥ 2π` for this chain. -/
theorem bits_jump (h2 : 2 ≤ Fintype.card X) {s : ℕ} (hs : 2 ≤ s) :
    2 * Real.pi ≤ 2 ^ s * phaseGap (jump X) := by
  have hΔ := two_le_phaseGap_jump h2
  have hpow : (4 : ℝ) ≤ 2 ^ s := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have := Real.pi_le_four
  nlinarith

/-- The walk `W(P)` of a Markov chain is an isometry. -/
theorem norm_mu {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (x : EuclideanSpace ℂ (X × X)) :
    ‖SZEGEDYDETECT.mu P x‖ = ‖x‖ := by
  change ‖refl (proj (walkB P)) (refl (proj (walkA P)) x)‖ = ‖x‖
  rw [SZEGEDYDETECT.Sanity.norm_refl_proj (SZEGEDYSPEC.orthonormal_walkB hP),
    SZEGEDYDETECT.Sanity.norm_refl_proj (SZEGEDYSPEC.orthonormal_walkA hP)]

/-- `W(P)` as a linear isometry. -/
def muL {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) :
    EuclideanSpace ℂ (X × X) →ₗᵢ[ℂ] EuclideanSpace ℂ (X × X) :=
  ⟨(SZEGEDYDETECT.mu P : EuclideanSpace ℂ (X × X) →ₗ[ℂ] EuclideanSpace ℂ (X × X)), norm_mu hP⟩

/-- **A box exists**: for every chain and every encoding, a unitary that is `W(P)` on the encoded
walk register (the identity on unused codes). -/
theorem exists_box {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) {q : ℕ}
    (enc : X × X ↪ Qubits q) : ∃ U, IsReflBox (SZEGEDYDETECT.mu P) enc U := by
  obtain ⟨U, hU, hE⟩ := BACKTRACK.Sanity.exists_box_of_isometry enc (muL hP)
  exact ⟨U, hU, fun v => hE v⟩

/-- **All hypotheses of `Theorem6` hold together**: for every state space with `n ≥ 2` states and
every `s ≥ 2` (and every `k`, on which nothing is assumed), there are a chain, its stationary
distribution, an encoding and a box satisfying them. -/
theorem hypotheses_hold (h2 : 2 ≤ Fintype.card X) {s : ℕ} (hs : 2 ≤ s) :
    ∃ (P : Matrix X X ℝ) (π : X → ℝ) (q : ℕ) (enc : X × X ↪ Qubits q) (U : Op q),
      ChainHyps P π ∧ 2 * Real.pi ≤ 2 ^ s * phaseGap P ∧ IsReflBox (SZEGEDYDETECT.mu P) enc U := by
  obtain ⟨q, ⟨enc⟩⟩ := BACKTRACK.Sanity.exists_enc (X × X)
  have hh := chainHyps_jump h2
  obtain ⟨U, hU⟩ := exists_box hh.stochastic enc
  exact ⟨jump X, unif X, q, enc, U, hh, bits_jump h2 hs, hU⟩

/-- `⟪|π⟩, |x⟩|p_x⟩⟫ = √π_x`. -/
lemma inner_statState_walkA {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) (π : X → ℝ) (x : X) :
    ⟪statState P π, walkA P x⟫_ℂ = ((Real.sqrt (π x) : ℝ) : ℂ) := by
  have ho := SZEGEDYSPEC.orthonormal_walkA hP
  rw [statState, sum_inner, Finset.sum_eq_single x]
  · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, ho.1 x, Complex.conj_ofReal]
    simp
  · intro y _ hyx
    rw [inner_smul_left, ho.2 hyx, mul_zero]
  · simp

/-- **Property 3 is not vacuous**: for the chain that jumps to a uniform state, `A + B` contains
the non-zero vector `|x₀⟩|p_{x₀}⟩ − |x₁⟩|p_{x₁}⟩`, orthogonal to `|π⟩`. -/
theorem exists_orth (h2 : 2 ≤ Fintype.card X) :
    ∃ v ∈ spanOf (walkA (jump X)) ⊔ spanOf (walkB (jump X)),
      ⟪statState (jump X) (unif X), v⟫_ℂ = 0 ∧ v ≠ 0 := by
  have hh := chainHyps_jump h2
  have ho := SZEGEDYSPEC.orthonormal_walkA hh.stochastic
  obtain ⟨x₀, x₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card X)
  refine ⟨walkA (jump X) x₀ - walkA (jump X) x₁, ?_, ?_, ?_⟩
  · refine Submodule.mem_sup_left (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.subset_span ⟨x₀, rfl⟩
    · exact Submodule.subset_span ⟨x₁, rfl⟩
  · rw [inner_sub_right, inner_statState_walkA hh.stochastic, inner_statState_walkA hh.stochastic,
      sub_self]
  · intro h
    have h' := congrArg (fun v => ⟪walkA (jump X) x₀, v⟫_ℂ) h
    simp only [inner_sub_right, inner_zero_right] at h'
    rw [ho.2 hne, sub_zero, inner_self_eq_norm_sq_to_K, ho.1 x₀] at h'
    norm_num at h'

end

end QCertBench.APPROXREFL.Sanity
