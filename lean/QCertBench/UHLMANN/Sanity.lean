import QCertBench.UHLMANN.Statement
import QCertBench.DENSITY.Sanity
import QCertBench.FIDELITY.Pure

/-!
# UHLMANN: sanity checks

Written before the statement was frozen; nothing here uses the main theorem. After Astra's review
(2026-11-09, note N2) the docstring of `rank_Q_needed` was corrected and `rank_Q_needed_fixed` was
added; it does not use the main theorem either.

1. **The hypotheses can hold together, in every parameter range.**
   * `Uhlmann` and `Purifications`: for all `m`, `n` and all positive semidefinite `P`, `Q` with
     `rank ≤ 2^n`, purifications `u` of `P` and `v` of `Q` exist (DENSITY's TQI Theorem 2.10), so
     neither the fixed `u` nor the range of the maximum is empty (`hyps_uhlmann`). Such `P`, `Q`
     exist for all `m`, `n`: pure states (rank 1), and the maximally mixed state when `m ≤ n`.
   * `CopyReference`: for all `m`, every two states have purifications on `m + m` qubits
     (`hyps_copy`, DENSITY's Corollary 2.11), and states exist for every `m`.
   * The rank condition on `P` follows from the purification `u` (`rank_P_of_purification`), so
     it restricts nothing. The one on `Q` cannot be dropped: `I` on one qubit has no purification
     on `0` extra qubits, so the maximum would run over an empty set (`rank_Q_needed`); with
     `P = |0⟩⟨0|` and its purification fixed, every other hypothesis holds (`rank_Q_needed_fixed`).
2. **The conclusions are not trivial and agree with known values.**
   * "Max" is the two conjuncts exactly: they say that `F(P, Q)` is the greatest element of
     `{|⟨u, v⟩| : Tr_Y(vv*) = Q}` (`isGreatest_iff`).
   * Two pure states (`pure_pair`): `|a⟩|r⟩` and `|b⟩|r⟩` purify `|a⟩⟨a|` and `|b⟩⟨b|` for a unit
     `r`, and their overlap is `|⟨a, b⟩| = F(|a⟩⟨a|, |b⟩⟨b|)` (FIDELITY's TQI (3.81)), the value
     the theorem says is the maximum.
   * The bound can be strict (`strict_pair`): `|0⟩|0⟩` and `|0⟩|1⟩` both purify `|0⟩⟨0|`, with
     overlap `0 < 1 = F`. So not every pair attains the maximum.
   * `ρ = σ` (`equal_states`): `F(ρ, ρ) = 1`, and a purification `ψ` of a state paired with itself
     gives `|⟨ψ, ψ⟩| = ‖ψ‖² = 1`.
-/

namespace QCertBench.UHLMANN

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.FIDELITY
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {m n : ℕ}

/-! ## 1. The hypotheses can hold together -/

/-- `Uhlmann`, `Purifications`: whenever `P`, `Q` are positive semidefinite with rank at most
`2^n`, both have purifications on `m + n` qubits. -/
theorem hyps_uhlmann {P Q : Op m} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPr : P.rank ≤ 2 ^ n) (hQr : Q.rank ≤ 2 ^ n) :
    (∃ u : State (m + n), IsPurification P u) ∧ (∃ v : State (m + n), IsPurification Q v) :=
  ⟨(exists_isPurification_iff hP).2 hPr, (exists_isPurification_iff hQ).2 hQr⟩

/-- Pure states satisfy the hypotheses of `Uhlmann` for every `m` and `n`. -/
theorem hyps_pure (m n : ℕ) (x : Qubits m) :
    (ketbra (ket x)).PosSemidef ∧ (ketbra (ket x)).rank ≤ 2 ^ n := by
  refine ⟨posSemidef_ketbra _, ?_⟩
  rw [rank_ketbra (norm_ket x)]
  exact Nat.one_le_two_pow

/-- The maximally mixed state satisfies the hypotheses of `Uhlmann` when `m ≤ n`. -/
theorem hyps_maxMixed {m n : ℕ} (hmn : m ≤ n) :
    (maxMixed m).PosSemidef ∧ (maxMixed m).rank ≤ 2 ^ n := by
  refine ⟨(isDensity_maxMixed m).1, ?_⟩
  refine (rank_le_card_width _).trans ?_
  rw [card_qubits]
  exact Nat.pow_le_pow_right (by norm_num) hmn

/-- `CopyReference`: every two states of `m` qubits have purifications on `m + m` qubits. -/
theorem hyps_copy {ρ σ : Op m} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    (∃ ψ : State (m + m), IsPurification ρ ψ) ∧ (∃ φ : State (m + m), IsPurification σ φ) :=
  ⟨exists_isPurification hρ.1 le_rfl, exists_isPurification hσ.1 le_rfl⟩

/-- States exist on every number of qubits. -/
theorem hyps_states (m : ℕ) : IsDensity (ketbra (ket (0 : Qubits m))) :=
  isDensity_ketbra (norm_ket _)

/-- The rank condition on `P` restricts nothing: it follows from the purification `u`. -/
theorem rank_P_of_purification {P : Op m} {u : State (m + n)} (hu : IsPurification P u) :
    P.rank ≤ 2 ^ n :=
  rank_le_of_isPurification hu

/-- The rank condition on `Q` cannot be dropped: `Q = I` on one qubit has rank `2 > 2^0` and no
purification on `0` extra qubits, so the maximum over its purifications runs over the empty set.
With `P = |0⟩⟨0|` and its purification fixed, the attainment part of `Uhlmann` fails for this `Q`
(`rank_Q_needed_fixed`). (Corrected 2026-11-09 after Astra's note N2: this text first said
"with `P = Q`", for which the fixed purification `u` does not exist either.) -/
theorem rank_Q_needed :
    (1 : Op 1).PosSemidef ∧ ¬ (1 : Op 1).rank ≤ 2 ^ 0 ∧
      ¬ ∃ v : State (1 + 0), IsPurification (1 : Op 1) v := by
  refine ⟨PosSemidef.one, ?_, not_exists_isPurification_one⟩
  rw [rank_one, card_qubits]
  norm_num

/-! ## 2. The conclusions -/

/-- "Max" in TQI's (3.145) is the two conjuncts of `Uhlmann`: `F(P, Q)` is the greatest element of
`{|⟨u, v⟩| : Tr_Y(vv*) = Q}`. -/
theorem isGreatest_iff (P Q : Op m) (u : State (m + n)) :
    IsGreatest {r : ℝ | ∃ v : State (m + n), IsPurification Q v ∧ r = ‖⟪u, v⟫_ℂ‖}
        (fidelity P Q) ↔
      (∀ v : State (m + n), IsPurification Q v → ‖⟪u, v⟫_ℂ‖ ≤ fidelity P Q) ∧
      (∃ v : State (m + n), IsPurification Q v ∧ ‖⟪u, v⟫_ℂ‖ = fidelity P Q) := by
  constructor
  · rintro ⟨⟨v, hv, h⟩, hub⟩
    exact ⟨fun w hw => hub ⟨w, hw, rfl⟩, v, hv, h.symm⟩
  · rintro ⟨hle, v, hv, h⟩
    exact ⟨⟨v, hv, h.symm⟩, by rintro r ⟨w, hw, rfl⟩; exact hle w hw⟩

/-- `⟨a ⊗ r, b ⊗ s⟩ = ⟨a, b⟩ ⟨r, s⟩`. -/
lemma inner_tensor (a b : State m) (r s : State n) :
    ⟪tensor a r, tensor b s⟫_ℂ = ⟪a, b⟫_ℂ * ⟪r, s⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tensor_apply]
  rw [sum_qubits_add, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.append_left, Fin.append_right, map_mul]
  ring

/-- `|a⟩|r⟩` purifies `|a⟩⟨a|` for a unit vector `r`. -/
lemma isPurification_tensor (a : State m) {r : State n} (hr : ‖r‖ = 1) :
    IsPurification (ketbra a) (tensor a r) := by
  rw [IsPurification, trB_ketbra_tensor, hr]
  simp

/-- **The fixed-`u` example for `rank_Q_needed`** (added 2026-11-09 after Astra's note N2). On one
qubit with `0` extra qubits, `P = |0⟩⟨0|` has rank `1 ≤ 2^0` and the purification `|0⟩|∅⟩`, so
every hypothesis of `Uhlmann` except `rank Q ≤ 2^n` holds for `Q = I`; and `Q = I` has no
purification, so no `v` attains the maximum. -/
theorem rank_Q_needed_fixed :
    IsPurification (ketbra (ket (0 : Qubits 1)))
        (tensor (ket (0 : Qubits 1)) (ket (0 : Qubits 0))) ∧
      (ketbra (ket (0 : Qubits 1))).rank ≤ 2 ^ 0 ∧
      ¬ ∃ v : State (1 + 0), IsPurification (1 : Op 1) v :=
  ⟨isPurification_tensor _ (norm_ket _), (hyps_pure 1 0 0).2, not_exists_isPurification_one⟩

/-- **Two pure states.** `|a⟩|r⟩` and `|b⟩|r⟩` purify `|a⟩⟨a|` and `|b⟩⟨b|`, and their overlap is
`F(|a⟩⟨a|, |b⟩⟨b|) = |⟨a, b⟩|` (TQI (3.81)): this pair attains the value `Uhlmann` claims as the
maximum. -/
theorem pure_pair (a b : State m) {r : State n} (hr : ‖r‖ = 1) :
    IsPurification (ketbra a) (tensor a r) ∧ IsPurification (ketbra b) (tensor b r) ∧
      ‖⟪tensor a r, tensor b r⟫_ℂ‖ = fidelity (ketbra a) (ketbra b) := by
  refine ⟨isPurification_tensor a hr, isPurification_tensor b hr, ?_⟩
  rw [inner_tensor, fidelity_ketbra_ketbra, inner_self_eq_norm_sq_to_K, hr]
  simp

/-- `⟨x|y⟩ = δ_{xy}` for basis states. -/
lemma inner_ket_ket (x y : Qubits n) : ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul, ket_apply]

/-- The two one-qubit basis labels differ. -/
lemma zero_ne_one_qubits : (0 : Qubits 1) ≠ (fun _ => 1) := by
  intro h
  have := congrFun h 0
  simp at this

/-- **The bound can be strict.** `|0⟩|0⟩` and `|0⟩|1⟩` both purify `|0⟩⟨0|`, with overlap
`0 < 1 = F(|0⟩⟨0|, |0⟩⟨0|)`. -/
theorem strict_pair :
    IsPurification (ketbra (ket (0 : Qubits 1))) (tensor (ket 0) (ket (0 : Qubits 1))) ∧
      IsPurification (ketbra (ket (0 : Qubits 1))) (tensor (ket 0) (ket (fun _ => 1 : Qubits 1))) ∧
      ‖⟪tensor (ket (0 : Qubits 1)) (ket (0 : Qubits 1)),
          tensor (ket 0) (ket (fun _ => 1 : Qubits 1))⟫_ℂ‖ = 0 ∧
      fidelity (ketbra (ket (0 : Qubits 1))) (ketbra (ket (0 : Qubits 1))) = 1 := by
  refine ⟨isPurification_tensor _ (norm_ket _), isPurification_tensor _ (norm_ket _), ?_, ?_⟩
  · rw [inner_tensor, inner_ket_ket, inner_ket_ket]
    simp [zero_ne_one_qubits]
  · rw [fidelity_ketbra_ketbra, inner_self_eq_norm_sq_to_K, norm_ket]
    simp

/-- **`ρ = σ`.** `F(ρ, ρ) = 1` for a state, and a purification `ψ` of `ρ` paired with itself has
`|⟨ψ, ψ⟩| = 1 = F(ρ, ρ)`. -/
theorem equal_states {ρ : Op m} (hρ : IsDensity ρ) {ψ : State (m + n)}
    (hψ : IsPurification ρ ψ) :
    fidelity ρ ρ = 1 ∧ ‖⟪ψ, ψ⟫_ℂ‖ = fidelity ρ ρ := by
  have h1 := norm_eq_one_of_isPurification hρ hψ
  have h2 : fidelity ρ ρ = 1 := (fidelity_eq_one_iff hρ hρ).2 rfl
  refine ⟨h2, ?_⟩
  rw [h2, inner_self_eq_norm_sq_to_K, h1]
  simp

end

end QCertBench.UHLMANN
