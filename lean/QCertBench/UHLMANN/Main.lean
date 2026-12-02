import QCertBench.UHLMANN.Basic

/-!
# UHLMANN: main theorem

`QCertBench.UHLMANN.statement : Statement`, Uhlmann's theorem (TQI Theorem 3.22, the block's form,
NC Theorem 9.4). The route is TQI's with one change (ITEM.md R10):
* **the bound** (`norm_inner_le_fidelity`): for purifications `u = vec(A)` of `P` and
  `v = vec(B)` of `Q`, `|⟨u, v⟩| = |Tr(A*B)| ≤ ‖A*B‖₁ = F(AA*, BB*) = F(P, Q)`, by
  `norm_trace_le_traceNorm` and Lemma 3.21 applied to `v` itself, where TQI goes through
  Theorem 2.12;
* **attainment** (`exists_inner_eq_fidelity`), as TQI's (3.146): take one purification
  `w = vec(B)` of `Q` (TQI Theorem 2.10, from the rank hypothesis) and the polar decomposition
  `A*B = S √((A*B)*(A*B))` (SVD's `exists_polar`, `S` unitary). Then `v = vec(BS*)` purifies `Q`,
  since `(BS*)(BS*)* = BB*`, and `⟨u, v⟩ = Tr(A*BS*) = Tr(S*A*B) = Tr √((A*B)*(A*B)) = ‖A*B‖₁`,
  the other side of TQI (1.182).
-/

namespace QCertBench.UHLMANN

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.FIDELITY QCertBench.TRACEDIST
  QCertBench.SVD QCertBench.HELSTROM
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {m n : ℕ}

/-- **The bound.** Every pair of purifications `u` of `P` and `v` of `Q` on the same registers has
`|⟨u, v⟩| ≤ F(P, Q)`. -/
theorem norm_inner_le_fidelity {P Q : Op m} {u v : State (m + n)} (hu : IsPurification P u)
    (hv : IsPurification Q v) : ‖⟪u, v⟫_ℂ‖ ≤ fidelity P Q := by
  have h := inner_vec (unvec u) (unvec v)
  rw [vec_unvec, vec_unvec] at h
  rw [h, ← unvec_mul_conjTranspose hu, ← unvec_mul_conjTranspose hv, fidelity_mul_conjTranspose]
  exact norm_trace_le_traceNorm _

/-- **Attainment** (TQI (3.146)). If `rank Q ≤ 2^n`, every purification `u` of `P` on `m + n`
qubits has a purification `v` of `Q` with `|⟨u, v⟩| = F(P, Q)`. -/
theorem exists_inner_eq_fidelity {P Q : Op m} (hQ : Q.PosSemidef) (hQr : Q.rank ≤ 2 ^ n)
    {u : State (m + n)} (hu : IsPurification P u) :
    ∃ v : State (m + n), IsPurification Q v ∧ ‖⟪u, v⟫_ℂ‖ = fidelity P Q := by
  obtain ⟨B, hB⟩ := exists_mul_conjTranspose_eq (n := n) hQ hQr
  set A := unvec u with hAdef
  have hA : A * Aᴴ = P := unvec_mul_conjTranspose hu
  obtain ⟨S, hS, hpolar⟩ := SVD.exists_polar (Aᴴ * B)
  refine ⟨DENSITY.vec (B * Sᴴ), ?_, ?_⟩
  · rw [IsPurification, trB_ketbra_vec, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, conjTranspose_mul_self_of_mem hS, Matrix.one_mul,
      hB]
  · have h := inner_vec A (B * Sᴴ)
    rw [hAdef, vec_unvec] at h
    rw [h, ← hA, ← hB, fidelity_mul_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm]
    nth_rw 1 [hpolar]
    rw [← Matrix.mul_assoc, conjTranspose_mul_self_of_mem hS, Matrix.one_mul,
      trace_sqrt_eq_traceNorm, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)]

/-- **The claim `Uhlmann`** (TQI Theorem 3.22). -/
theorem uhlmann_claim : Uhlmann := fun _ _ _ _ _ hQ _ hQr _ hu =>
  ⟨fun _ hv => norm_inner_le_fidelity hu hv, exists_inner_eq_fidelity hQ hQr hu⟩

/-- **The claim `Purifications`** (the block): the bound for every pair, and attainment from a
purification of `P` (TQI Theorem 2.10) and Theorem 3.22. -/
theorem purifications_claim : Purifications := fun _ _ _ _ hP hQ hPr hQr => by
  refine ⟨fun _ _ hu hv => norm_inner_le_fidelity hu hv, ?_⟩
  obtain ⟨u, hu⟩ := (exists_isPurification_iff hP).2 hPr
  obtain ⟨v, hv, h⟩ := exists_inner_eq_fidelity hQ hQr hu
  exact ⟨u, v, hu, hv, h⟩

/-- **The claim `CopyReference`** (NC Theorem 9.4): `Purifications` with `n = m`, where every
operator has rank at most `2^m` (TQI Corollary 2.11). -/
theorem copyReference_claim : CopyReference := fun m ρ σ hρ hσ => by
  have hr : ∀ τ : Op m, τ.rank ≤ 2 ^ m := fun τ =>
    (rank_le_card_width τ).trans (card_qubits m).le
  exact purifications_claim m m ρ σ hρ.1 hσ.1 (hr ρ) (hr σ)

/-- **TQI (3.210)**, the form TQI's proof of Theorem 3.33 (Fuchs–van de Graaf) uses: states `ρ`,
`σ` on `m` qubits have purifications `u`, `v` on `m + m` qubits that are unit vectors (DENSITY)
with `|⟨u, v⟩| = F(ρ, σ)`. -/
theorem exists_unit_purifications {ρ σ : Op m} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ∃ u v : State (m + m), IsPurification ρ u ∧ IsPurification σ v ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ‖⟪u, v⟫_ℂ‖ = fidelity ρ σ := by
  obtain ⟨u, v, hu, hv, h⟩ := (copyReference_claim m ρ σ hρ hσ).2
  exact ⟨u, v, hu, hv, norm_eq_one_of_isPurification hρ hu,
    norm_eq_one_of_isPurification hσ hv, h⟩

/-- **Item `UHLMANN`, the main theorem**: Uhlmann's theorem in TQI's, the block's and NC's forms. -/
theorem statement : Statement :=
  ⟨uhlmann_claim, purifications_claim, copyReference_claim⟩

end

end QCertBench.UHLMANN
