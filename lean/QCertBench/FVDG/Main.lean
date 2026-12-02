import QCertBench.FVDG.Basic
import QCertBench.FIDELITY.Main
import QCertBench.TRACEDIST.Main

/-!
# FVDG: main theorem

`QCertBench.FVDG.statement : Statement`, the Fuchs–van de Graaf inequalities (TQI Theorem 3.33,
the block, NC (9.110)). The route is TQI's (`ITEM.md`, R6):
* **the first inequality** (`two_sub_two_fidelity_le`), TQI's alternative proof (3.219):
  `‖ρ − σ‖₁ ≥ Tr(√ρ − √σ)² = 2 − 2 Re Tr(√ρ√σ) ≥ 2 − 2F(ρ, σ)`, by Lemma 3.34
  (`traceNorm_ge_trace_sq`) and `Re Tr(√ρ√σ) ≤ |Tr(√ρ√σ)| ≤ ‖√ρ√σ‖₁ = F(ρ, σ)`;
* **the second inequality on qubit registers** (`traceNorm_le_of_copyReference`), TQI's proof
  (3.210)–(3.212): Uhlmann's theorem in NC's form (UHLMANN's `CopyReference`) gives purifications
  `u`, `v` of `ρ`, `σ` on the system and a copy, unit vectors with `|⟨u, v⟩| = F(ρ, σ)`; then
  `‖ρ − σ‖₁ = ‖Tr_Y(uu* − vv*)‖₁ ≤ ‖uu* − vv*‖₁ = 2√(1 − |⟨u, v⟩|²)` by (1.183)
  (`traceNorm_trB_le`) and (1.186) (TRACEDIST);
* **any finite index** (`traceNorm_le`): a coordinate isometry `V` into a qubit register keeps
  `‖ρ − σ‖₁` and `F(ρ, σ)` (FIDELITY's isometric invariance);
* **the claims**: (3.205) is the two inequalities; (3.204) and the block's form are arithmetic on
  them, with `0 ≤ F ≤ 1` (FIDELITY); the pure-state equality is TRACEDIST's (1.186) form
  `D = √(1 − |⟨u, v⟩|²)` with FIDELITY's TQI (3.81) `F(uu*, vv*) = |⟨u, v⟩|`.
-/

namespace QCertBench.FVDG

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY
  QCertBench.UHLMANN
open scoped InnerProductSpace ComplexOrder

noncomputable section

section Lower

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

/-- **The first inequality of (3.205)**, TQI's alternative proof (3.219):
`2 − 2F(ρ, σ) ≤ ‖ρ − σ‖₁` for density operators. -/
theorem two_sub_two_fidelity_le (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    2 - 2 * fidelity ρ σ ≤ traceNorm (ρ - σ) := by
  have h := traceNorm_ge_trace_sq hρ.1 hσ.1
  have hexp : trace ((cfc Real.sqrt ρ - cfc Real.sqrt σ) * (cfc Real.sqrt ρ - cfc Real.sqrt σ)) =
      2 - 2 * trace (cfc Real.sqrt ρ * cfc Real.sqrt σ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, sqrt_mul_sqrt hρ.1, sqrt_mul_sqrt hσ.1,
      hρ.2, hσ.2]
    rw [trace_mul_comm (cfc Real.sqrt σ) (cfc Real.sqrt ρ)]
    ring
  have hre : (trace ((cfc Real.sqrt ρ - cfc Real.sqrt σ) *
      (cfc Real.sqrt ρ - cfc Real.sqrt σ))).re =
      2 - 2 * (trace (cfc Real.sqrt ρ * cfc Real.sqrt σ)).re := by
    rw [hexp]
    simp [Complex.sub_re, Complex.mul_re]
  have hF : (trace (cfc Real.sqrt ρ * cfc Real.sqrt σ)).re ≤ fidelity ρ σ :=
    (Complex.re_le_norm _).trans (norm_trace_le_traceNorm _)
  rw [hre] at h
  linarith

end Lower

section Upper

/-- **The second inequality of (3.205) on qubit registers**, TQI's proof (3.210)–(3.212), from
Uhlmann's theorem in NC's form (UHLMANN's `CopyReference`): `‖ρ − σ‖₁ ≤ 2√(1 − F(ρ, σ)²)` for
states on `m` qubits. -/
theorem traceNorm_le_of_copyReference (hU : CopyReference) {m : ℕ} {ρ σ : Op m}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    traceNorm (ρ - σ) ≤ 2 * √(1 - fidelity ρ σ ^ 2) := by
  obtain ⟨u, v, hu, hv, huv⟩ := (hU m ρ σ hρ hσ).2
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_isPurification hρ hu
  have hv1 : ‖v‖ = 1 := norm_eq_one_of_isPurification hσ hv
  have htr : trB (ketbra u - ketbra v) = ρ - σ := by rw [trB_sub, hu, hv]
  calc traceNorm (ρ - σ) = traceNorm (trB (ketbra u - ketbra v)) := by rw [htr]
    _ ≤ traceNorm (ketbra u - ketbra v) := traceNorm_trB_le _
    _ = 2 * √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := (TRACEDIST.pureStates_claim (Qubits (m + m)) u v hu1 hv1).2.1
    _ = 2 * √(1 - fidelity ρ σ ^ 2) := by rw [huv]

/-- **The second inequality of (3.205)** for density operators on `ℂ^ι`, any finite `ι`: through a
coordinate isometry `V` into a qubit register, where `‖VρV* − VσV*‖₁ = ‖ρ − σ‖₁` and
`F(VρV*, VσV*) = F(ρ, σ)`. -/
theorem traceNorm_le (hU : CopyReference) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    traceNorm (ρ - σ) ≤ 2 * √(1 - fidelity ρ σ ^ 2) := by
  obtain ⟨V, hV⟩ := exists_isometry_qubits ι
  have h := traceNorm_le_of_copyReference hU (isDensity_isometry_conj hρ hV)
    (isDensity_isometry_conj hσ hV)
  rwa [show V * ρ * Vᴴ - V * σ * Vᴴ = V * (ρ - σ) * Vᴴ by rw [Matrix.mul_sub, Matrix.sub_mul],
    traceNorm_isometry_conj hV, fidelity_isometry_conj hV hρ.1 hσ.1] at h

end Upper

/-- **The claim `TraceNormForm`** (TQI Theorem 3.33, (3.204) and (3.205)). The second inequality
uses UHLMANN's `CopyReference`, the third part of `QCertBench.UHLMANN.statement`. -/
theorem traceNormForm_claim : TraceNormForm := fun ι _ _ ρ σ hρ hσ => by
  have hlo := two_sub_two_fidelity_le hρ hσ
  have hup := traceNorm_le UHLMANN.statement.2.2 hρ hσ
  have hF0 := fidelity_nonneg ρ σ
  have hF1 := fidelity_le_one hρ hσ
  have ht0 := HELSTROM.traceNorm_nonneg (ρ - σ)
  refine ⟨⟨by linarith, ?_⟩, hlo, hup⟩
  have hs : 0 ≤ 1 - fidelity ρ σ ^ 2 := by nlinarith
  have hsq := Real.sq_sqrt hs
  have hs0 := Real.sqrt_nonneg (1 - fidelity ρ σ ^ 2)
  have hmul := mul_le_mul hup hup ht0 (by linarith)
  calc fidelity ρ σ = √(fidelity ρ σ ^ 2) := (Real.sqrt_sq hF0).symm
    _ ≤ √(1 - traceNorm (ρ - σ) ^ 2 / 4) := Real.sqrt_le_sqrt (by nlinarith)

/-- **The claim `Block`** (the block; NC (9.110)): (3.205) divided by `2`, with
`D(ρ, σ) = ½‖ρ − σ‖₁`. -/
theorem block_claim : Block := fun ι _ _ ρ σ hρ hσ => by
  have h := (traceNormForm_claim ι ρ σ hρ hσ).2
  rw [traceDist]
  constructor <;> linarith [h.1, h.2]

/-- **The claim `PureStates`** (the block; NC (9.97)–(9.99)): TRACEDIST's
`D(uu*, vv*) = √(1 − |⟨u, v⟩|²)` and FIDELITY's `F(uu*, vv*) = |⟨u, v⟩|` (TQI (3.81)). -/
theorem pureStates_claim : PureStates := fun ι _ _ u v hu hv => by
  rw [fidelity_ketbra_ketbra, (TRACEDIST.pureStates_claim ι u v hu hv).2.2]

/-- **Item `FVDG`, the main theorem**: the Fuchs–van de Graaf inequalities in TQI's printed form,
in the block's and NC's form, and the block's equality for pure states. -/
theorem statement : Statement :=
  ⟨traceNormForm_claim, block_claim, pureStates_claim⟩

end

end QCertBench.FVDG
