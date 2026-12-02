import QCertBench.SSOQLSP.Semantics
import QCertBench.RMWEAK.Main
import QCertBench.SSOPATH.Main
import QCertBench.SSOHAM.Main
import QCertBench.SSOTIME.Main

/-!
# SSOQLSP: the randomization method along the eigenpath, for any family with SSOHAM's spectral facts

Both algorithms of SSO19 are the randomization method on item `SSOHAM`'s grid, for a family `M(s)` and a vector `c`
whose Hamiltonians satisfy SSOHAM's `Spectral (M s) c Δ*(s)` and whose eigenpath satisfies SSOPATH's
`PathFacts κ M G c`. The general family (`M = A(s)`, `c = |b̄⟩`) and the `A > 0` family (`M = (1 − s)1 + sA`,
`c = |b⟩`) are the two instances (`Main.lean`). This file proves, for such a family (route of block `ssoqlsp`):
* the grid (`one_le_Lstar`, `q_delta_sq_le`, `delta_sq_le`, `delta_le`): `qδ² ≤ ε/4`, `δ² ≤ ε/(4q)`, `δ ≤ ε/4`, from
  `q = ⌈4(L*)²/ε⌉` and `δ ≤ L*/q` (item SSOHAM's `grid`; issue SSO-4);
* the angle per step (`sin_le_delta_of_path`, `sin_le_delta_1`, `sin_le_delta_2`): `sin α_j ≤ δ`, by item RMWEAK's angle
  bound on `[v^{j−1}, v^j]` and item SSOPATH's `integral_step_le` (for `|0⟩|x(s)⟩` through its conjuncts (11)–(12));
* Eq. (8) (`step_bound`);
* the error budget (`rm_error`): with `∑ sin² α_j ≤ ε/4`, coherence factor `1/π` and `sin α_j ≤ δ ≤ ε/4`, item RMWEAK's
  (i)–(iii) give a trace distance at most `ε/4 + ε/3 + ε/6 = 3ε/4` (issues SSO-2, SSO-4);
* algorithm 1 (`method1`): the populations are kept and the coherences contracted by item RANDDEPHASE's (b)–(c) with
  `Q = 1` and the gap `Δ*(s^j)` of `H(s^j)`, `ε' = 1/π` by its (d);
* algorithm 2 (`method2`): the same on `V = {|1⟩|c⟩}^⊥` with `Q = 1 − |1,c⟩⟨1,c|`, which commutes with `H′(s)` because
  `|1⟩|c⟩ ∈ ker H′(s)`, and the gap `√Δ*(s^j)` of `H′(s^j)` on `V` (SSOHAM's `ker H′ ∩ V = span{|0⟩x}`; issue SSO-3);
  the class `S` of RMWEAK is the density operators supported in `V`.
-/

namespace QCertBench.SSOQLSP

open Matrix Set QCertBench.CIRCUIT
open QCertBench.DENSITY (ketbra IsDensity isDensity_ketbra)
open QCertBench.TRACEDIST (traceDist)
open QCertBench.SCHROD (mv)
open QCertBench.SSOHAM (Ham Ham' Vsub Spectral gapStar sNat va vb vGrid sGrid qSteps delta Lstar)
open QCertBench.SSOPATH (PathFacts xvel rateV)
open QCertBench.QLSP (solState)
open QCertBench.ADIABATIC (realSpectrum)
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {N : ℕ}

/-! ## The grid (issue SSO-4) -/

section Grid

variable {κ ε : ℝ}

lemma one_le_Lstar (hκ : 1 ≤ κ) : 1 ≤ Lstar κ := by
  unfold Lstar
  have h1 := SSOTIME.one_le_log12 hκ
  have h2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  nlinarith

lemma Lstar_sq_le (hε : 0 < ε) : Lstar κ ^ 2 ≤ ε / 4 * (qSteps κ ε : ℝ) := by
  have h : 4 * Lstar κ ^ 2 / ε ≤ (qSteps κ ε : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hε] at h
  linarith

lemma delta_sq_le_Lstar (hκ : 1 ≤ κ) (hε : 0 < ε) :
    delta κ ε ^ 2 ≤ Lstar κ ^ 2 / (qSteps κ ε : ℝ) ^ 2 := by
  obtain ⟨-, hδ, hδL, -⟩ := SSOHAM.grid κ ε hκ hε
  rw [← div_pow]
  exact pow_le_pow_left₀ hδ.le hδL 2

lemma q_delta_sq_le (hκ : 1 ≤ κ) (hε : 0 < ε) : (qSteps κ ε : ℝ) * delta κ ε ^ 2 ≤ ε / 4 := by
  obtain ⟨hq, -⟩ := SSOHAM.grid κ ε hκ hε
  have hq0 : (0 : ℝ) < qSteps κ ε := by exact_mod_cast hq
  have h1 := delta_sq_le_Lstar hκ hε
  have h2 := Lstar_sq_le (κ := κ) hε
  calc (qSteps κ ε : ℝ) * delta κ ε ^ 2 ≤ (qSteps κ ε : ℝ) * (Lstar κ ^ 2 / (qSteps κ ε : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hq0.le
    _ = Lstar κ ^ 2 / (qSteps κ ε : ℝ) := by field_simp
    _ ≤ ε / 4 * (qSteps κ ε : ℝ) / (qSteps κ ε : ℝ) := div_le_div_of_nonneg_right h2 hq0.le
    _ = ε / 4 := by field_simp

lemma delta_sq_le (hκ : 1 ≤ κ) (hε : 0 < ε) : delta κ ε ^ 2 ≤ ε / (4 * (qSteps κ ε : ℝ)) := by
  obtain ⟨hq, -⟩ := SSOHAM.grid κ ε hκ hε
  have hq0 : (0 : ℝ) < qSteps κ ε := by exact_mod_cast hq
  have h := q_delta_sq_le hκ hε
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma delta_le (hκ : 1 ≤ κ) (hε : 0 < ε) : delta κ ε ≤ ε / 4 := by
  obtain ⟨hq, -, hδL, -⟩ := SSOHAM.grid κ ε hκ hε
  have hq0 : (0 : ℝ) < qSteps κ ε := by exact_mod_cast hq
  have hL := one_le_Lstar hκ
  have h2 := Lstar_sq_le (κ := κ) hε
  have h3 : Lstar κ ≤ ε / 4 * (qSteps κ ε : ℝ) := by nlinarith
  calc delta κ ε ≤ Lstar κ / (qSteps κ ε : ℝ) := hδL
    _ ≤ ε / 4 * (qSteps κ ε : ℝ) / (qSteps κ ε : ℝ) := div_le_div_of_nonneg_right h3 hq0.le
    _ = ε / 4 := by field_simp

lemma grid_step (hκ : 1 ≤ κ) (hε : 0 < ε) {j : ℕ} (hj : j < qSteps κ ε) :
    vGrid κ ε j ≤ vGrid κ ε (j + 1) ∧ Icc (vGrid κ ε j) (vGrid κ ε (j + 1)) ⊆ Icc (va κ) (vb κ) := by
  obtain ⟨-, -, -, h0, hq, -, -, hmono, -⟩ := SSOHAM.grid κ ε hκ hε
  have ha : va κ ≤ vGrid κ ε j := by rw [← h0]; exact hmono.monotone (Nat.zero_le j)
  have hb : vGrid κ ε (j + 1) ≤ vb κ := by rw [← hq]; exact hmono.monotone hj
  exact ⟨hmono.monotone (Nat.le_succ j), Icc_subset_Icc ha hb⟩

lemma sNat_mem (hκ : 1 ≤ κ) {v : ℝ} (hv : v ∈ Icc (va κ) (vb κ)) : sNat κ v ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, hmono, hva, hvb, -⟩ := SSOHAM.schedule κ hκ
  refine ⟨?_, ?_⟩
  · rw [← hva]; exact hmono.monotone hv.1
  · rw [← hvb]; exact hmono.monotone hv.2

end Grid

/-! ## Angles -/

/-- The angle `α_j = arccos |⟨ψ_{j−1}, ψ_j⟩|` of consecutive vectors (CXS14 §III A). -/
def angle {ι : Type} [Fintype ι] (ψ : ℕ → EuclideanSpace ℂ ι) (j : ℕ) : ℝ :=
  Real.arccos ‖⟪ψ (j - 1), ψ j⟫_ℂ‖

lemma angle_spec {ι : Type} [Fintype ι] {ψ : ℕ → EuclideanSpace ℂ ι} {j : ℕ} (h1 : ‖ψ (j - 1)‖ = 1)
    (h2 : ‖ψ j‖ = 1) :
    0 ≤ angle ψ j ∧ angle ψ j ≤ Real.pi / 2 ∧ Real.cos (angle ψ j) = ‖⟪ψ (j - 1), ψ j⟫_ℂ‖ := by
  have hle : ‖⟪ψ (j - 1), ψ j⟫_ℂ‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) (ψ (j - 1)) (ψ j)
    rw [h1, h2, one_mul] at this
    exact this
  have h0 := norm_nonneg (⟪ψ (j - 1), ψ j⟫_ℂ)
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 h0, Real.cos_arccos (by linarith) hle⟩

lemma sin_angle_nonneg {ι : Type} [Fintype ι] {ψ : ℕ → EuclideanSpace ℂ ι} (j : ℕ) :
    0 ≤ Real.sin (angle ψ j) := by
  refine Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)

/-- **The angle bound on one grid step**: for a path of unit vectors on `[v_a, v_b]` whose projected velocity
integrates to at most `δ` over `[v^j, v^{j+1}]`, `sin α ≤ δ` (item RMWEAK's `angle_bound`). -/
lemma sin_le_delta_of_path {ι : Type} [Fintype ι] [DecidableEq ι] {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε)
    {p p' : ℝ → EuclideanSpace ℂ ι}
    (hunit : ∀ v ∈ Icc (va κ) (vb κ), ‖p v‖ = 1)
    (hder : ∀ v ∈ Icc (va κ) (vb κ), HasDerivAt p (p' v) v)
    (hcont' : ContinuousOn p' (Icc (va κ) (vb κ))) {j : ℕ} (hj : j < qSteps κ ε)
    (hstep : (∫ v in vGrid κ ε j..vGrid κ ε (j + 1), ‖RMWEAK.app (RMWEAK.perp (p v)) (p' v)‖) ≤ delta κ ε)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 2)
    (hc : Real.cos α = ‖⟪p (vGrid κ ε j), p (vGrid κ ε (j + 1))⟫_ℂ‖) : Real.sin α ≤ delta κ ε := by
  obtain ⟨hab, hsub⟩ := grid_step hκ hε hj
  have hA := RMWEAK.angle_bound hab (fun v hv => hunit v (hsub hv))
    (fun v hv => (hder v (hsub hv)).continuousAt.continuousWithinAt)
    (fun v hv => hder v (hsub (Ioo_subset_Icc_self hv))) (hcont'.mono hsub) h0 h1 hc
  exact hA.trans hstep

section Method

variable {κ ε : ℝ} {M : ℝ → Op N} {G : Op N} {c : State N}

/-- **The angle per step for `|x(s)⟩`** (algorithm 1). -/
lemma sin_le_delta_1 (hκ : 1 ≤ κ) (hε : 0 < ε) (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s))
    (hpath : PathFacts κ M G c) {j : ℕ} (hj : j < qSteps κ ε) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 2)
    (hc : Real.cos α = ‖⟪solState (M (sGrid κ ε j)) c, solState (M (sGrid κ ε (j + 1))) c⟫_ℂ‖) :
    Real.sin α ≤ delta κ ε :=
  sin_le_delta_of_path (p := fun v => solState (M (sNat κ v)) c) (p' := xvel κ M G c) hκ hε
    (fun _ hv => (hspec _ (sNat_mem hκ hv)).1) (fun v hv => (hpath.2.2.2.2.1 v hv).1)
    hpath.2.2.2.2.2.1 hj (hpath.integral_step_le hκ hε hj) h0 h1 hc

/-- **The angle per step for `|0⟩|x(s)⟩`** (algorithm 2; SSOPATH's conjuncts (11)–(12)). -/
lemma sin_le_delta_2 (hκ : 1 ≤ κ) (hε : 0 < ε) (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s))
    (hpath : PathFacts κ M G c) {j : ℕ} (hj : j < qSteps κ ε) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 2)
    (hc : Real.cos α = ‖⟪tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε j)) c),
      tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε (j + 1))) c)⟫_ℂ‖) :
    Real.sin α ≤ delta κ ε := by
  have h11 := hpath.2.2.2.2.2.2.2.2.2.2.1
  have h12 := hpath.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hab, hsub⟩ := grid_step hκ hε hj
  refine sin_le_delta_of_path (p := fun v => tensor (ket (0 : Qubits 1)) (solState (M (sNat κ v)) c))
    (p' := fun v => tensor (ket (0 : Qubits 1)) (xvel κ M G c v)) hκ hε
    (fun v hv => by rw [norm_tensor, norm_ket, one_mul]; exact (hspec _ (sNat_mem hκ hv)).1)
    (fun v hv => (h11 v hv).1) h12 hj ?_ h0 h1 hc
  have e : (∫ v in vGrid κ ε j..vGrid κ ε (j + 1),
      ‖RMWEAK.app (RMWEAK.perp (tensor (ket (0 : Qubits 1)) (solState (M (sNat κ v)) c)))
        (tensor (ket (0 : Qubits 1)) (xvel κ M G c v))‖) =
      ∫ v in vGrid κ ε j..vGrid κ ε (j + 1), rateV κ M G c v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hab] at hv
    exact (h11 v (hsub hv)).2
  rw [e]
  exact hpath.integral_step_le hκ hε hj

/-- **Eq. (8)** for `|x(s)⟩`: `1 − |⟨x(s^{j−1})|x(s^j)⟩|² ≤ δ²` for `j = 1, …, q`. -/
theorem step_bound (hκ : 1 ≤ κ) (hε : 0 < ε) (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s))
    (hpath : PathFacts κ M G c) {j : ℕ} (hj : j ∈ Finset.Icc 1 (qSteps κ ε)) :
    1 - ‖⟪solState (M (sGrid κ ε (j - 1))) c, solState (M (sGrid κ ε j)) c⟫_ℂ‖ ^ 2 ≤ delta κ ε ^ 2 := by
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  obtain ⟨-, hδ, -, -, -, -, -, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  set ψ : ℕ → State N := fun i => solState (M (sGrid κ ε i)) c with hψ
  have hu : ∀ i ≤ qSteps κ ε, ‖ψ i‖ = 1 := fun i hi => (hspec _ (hsmem i hi)).1
  obtain ⟨a0, a1, ac⟩ := angle_spec (hu (j - 1) (by omega)) (hu j hj2)
  have hj' : j - 1 + 1 = j := by omega
  have hs := sin_le_delta_1 hκ hε hspec hpath (j := j - 1) (by omega) a0 a1 (by rw [hj']; exact ac)
  have hsq : Real.sin (angle ψ j) ^ 2 ≤ delta κ ε ^ 2 := pow_le_pow_left₀ (sin_angle_nonneg j) hs 2
  have hcs := Real.sin_sq_add_cos_sq (angle ψ j)
  rw [ac] at hcs
  show 1 - ‖⟪ψ (j - 1), ψ j⟫_ℂ‖ ^ 2 ≤ delta κ ε ^ 2
  linarith

end Method

/-! ## Spectral facts used by the method -/

/-- A real eigenvalue with a nonzero eigenvector is in the real spectrum. -/
lemma mem_realSpectrum_of_eigen {N' : ℕ} {H : Op N'} {φ : State N'} (hφ : φ ≠ 0) {E : ℝ}
    (h : mv H φ = (E : ℂ) • φ) : E ∈ realSpectrum H := by
  show (E : ℂ) ∈ spectrum ℂ H
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have h0 : mv (algebraMap ℂ (Op N') E - H) φ = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, RANDDEPHASE.mv_sub, SCHROD.mv_smul_mat, SCHROD.mv_one, h, sub_self]
  have h1 : mv (↑u⁻¹ * ↑u : Op N') φ = φ := by
    rw [Units.inv_mul, SCHROD.mv_one]
  rw [SCHROD.mv_mul, hu, h0, map_zero] at h1
  exact hφ h1.symm

/-- A kernel vector of `H(s)` orthogonal to `|x(s)⟩` is `0`, so the gap applies (`Q = 1`). -/
lemma gap_ham_eig {M' : Op N} {c : State N} {g : ℝ} (hs : Spectral M' c g) (E' : ℝ) (φ : State N)
    (hφ : φ ≠ 0) (heig : mv (Ham M' c) φ = (E' : ℂ) • φ) (hperp : ⟪solState M' c, φ⟫_ℂ = 0) :
    g ≤ |E' - 0| := by
  obtain ⟨hx1, -, -, -, hker, hgap, -⟩ := hs
  rw [sub_zero]
  by_cases hE : E' = 0
  · exfalso
    have hk : φ ∈ LinearMap.ker (act (Ham M' c) : State N →ₗ[ℂ] State N) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have h' : act (Ham M' c) φ = (E' : ℂ) • φ := heig
      rw [h', hE, Complex.ofReal_zero, zero_smul]
    rw [hker, Submodule.mem_span_singleton] at hk
    obtain ⟨a, ha⟩ := hk
    rw [← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, hx1] at hperp
    have ha0 : a = 0 := by simpa using hperp
    rw [ha0, zero_smul] at ha
    exact hφ ha.symm
  · exact (hgap E' (mem_realSpectrum_of_eigen hφ heig) hE).trans (le_abs_self _)

/-- `‖|1⟩|c⟩‖ = 1`. -/
lemma norm_tensor_one {c : State N} (hc : ‖c‖ = 1) : ‖tensor (ket (1 : Qubits 1)) c‖ = 1 := by
  rw [norm_tensor, norm_ket, hc, one_mul]

/-- `Qφ = φ` for `Q = 1 − |w⟩⟨w|` means `⟨w, φ⟩ = 0` (`w` a unit vector). -/
lemma inner_eq_zero_of_perp {N' : ℕ} {w φ : State N'} (hw : ‖w‖ = 1) (h : mv (1 - ketbra w) φ = φ) :
    ⟪w, φ⟫_ℂ = 0 := by
  rw [RANDDEPHASE.mv_sub, SCHROD.mv_one, RANDDEPHASE.mv_ketbra, sub_eq_self] at h
  rcases smul_eq_zero.1 h with h | h
  · exact h
  · rw [h, norm_zero] at hw
    exact absurd hw zero_ne_one

/-- On `V = {|1⟩|c⟩}^⊥`, a kernel vector of `H′(s)` orthogonal to `|0⟩|x(s)⟩` is `0`, so the gap `√g` applies
(issue SSO-3). -/
lemma gap_ham'_eig {M' : Op N} {c : State N} {g : ℝ} (hc : ‖c‖ = 1) (hs : Spectral M' c g) (E' : ℝ)
    (φ : State (1 + N)) (hφ : φ ≠ 0) (heig : mv (Ham' M' c) φ = (E' : ℂ) • φ)
    (hQ : mv (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) φ = φ)
    (hperp : ⟪tensor (ket (0 : Qubits 1)) (solState M' c), φ⟫_ℂ = 0) : Real.sqrt g ≤ |E' - 0| := by
  obtain ⟨hx1, -, -, -, -, -, -, -, -, -, -, hgap', -, hkerV⟩ := hs
  rw [sub_zero]
  by_cases hE : E' = 0
  · exfalso
    have hk : φ ∈ LinearMap.ker (act (Ham' M' c) : State (1 + N) →ₗ[ℂ] State (1 + N)) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have h' : act (Ham' M' c) φ = (E' : ℂ) • φ := heig
      rw [h', hE, Complex.ofReal_zero, zero_smul]
    have hV : φ ∈ Vsub c := SSOHAM.mem_Vsub.2 (inner_eq_zero_of_perp (norm_tensor_one hc) hQ)
    have hkV : φ ∈ LinearMap.ker (act (Ham' M' c) : State (1 + N) →ₗ[ℂ] State (1 + N)) ⊓ Vsub c := ⟨hk, hV⟩
    rw [hkerV, Submodule.mem_span_singleton] at hkV
    obtain ⟨a, ha⟩ := hkV
    have hn : ‖tensor (ket (0 : Qubits 1)) (solState M' c)‖ = 1 := by rw [norm_tensor, norm_ket, hx1, one_mul]
    rw [← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at hperp
    have ha0 : a = 0 := by simpa using hperp
    rw [ha0, zero_smul] at ha
    exact hφ ha.symm
  · exact hgap' E' (mem_realSpectrum_of_eigen hφ heig) hE

/-! ## The error budget (issues SSO-2, SSO-4) -/

/-- **The error of the method**: with `∑_j sin² α_j ≤ ε/4`, coherence factor `ε' = 1/π` and every
`0 ≤ sin α_j ≤ δ ≤ ε/4`, item RMWEAK's (i)–(iii) give `½‖ρ_q − |ψ_q⟩⟨ψ_q|‖₁ ≤ 3ε/4`. -/
theorem rm_error {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} {ψ : ℕ → EuclideanSpace ℂ ι} {α : ℕ → ℝ}
    {ε δ : ℝ} {S : Set (Matrix ι ι ℂ)} {R : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ}
    (h : RMWEAK.Setting q ψ α (ε / 4) (1 / Real.pi) S R) (hε : 0 < ε) (hε1 : ε < 1)
    (hsin : ∀ j, 1 ≤ j → j ≤ q → Real.sin (α j) ≤ δ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 4) :
    traceDist (RMWEAK.state R (ψ 0) q) (ketbra (ψ q)) ≤ 3 / 4 * ε := by
  have hpi := Real.pi_gt_three
  have hr0 : 0 < 1 / Real.pi := by positivity
  have hr3 : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi
  have hTD := RMWEAK.traceDistance_bound h
  have hF := RMWEAK.fidelity_bound h
  have hC := RMWEAK.coherence_bound h q le_rfl
  set r := 1 / Real.pi with hr
  set P := RMWEAK.pop (ψ q) (RMWEAK.state R (ψ 0) q)
  set C := RMWEAK.coh (ψ q) (RMWEAK.state R (ψ 0) q)
  have hsum : ∑ k ∈ Finset.Icc 1 q, r ^ k * Real.sin (α (q + 1 - k)) ≤ δ * (r / (1 - r)) := by
    calc ∑ k ∈ Finset.Icc 1 q, r ^ k * Real.sin (α (q + 1 - k))
        ≤ ∑ k ∈ Finset.Icc 1 q, r ^ k * δ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := Finset.mem_Icc.1 hk
          exact mul_le_mul_of_nonneg_left (hsin _ (by omega) (by omega)) (pow_nonneg hr0.le k)
      _ = δ * RMWEAK.Seq.filt r (fun _ => 1) q := by
          rw [RMWEAK.Seq.filt_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ δ * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left (RMWEAK.Seq.filt_one_le hr0.le (by linarith) q) hδ0
  have hrr : r / (1 - r) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h4 : 3 / 4 ≤ 1 - ε / 4 := by linarith
  have hinv : 1 / (1 - ε / 4) ≤ 4 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcoh : C ≤ ε / 6 := by
    have hs0 : 0 ≤ δ * (r / (1 - r)) := mul_nonneg hδ0 (div_nonneg hr0.le (by linarith))
    calc C ≤ 1 / (1 - ε / 4) * ∑ k ∈ Finset.Icc 1 q, r ^ k * Real.sin (α (q + 1 - k)) := hC
      _ ≤ 1 / (1 - ε / 4) * (δ * (r / (1 - r))) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (by linarith))
      _ ≤ 4 / 3 * (δ * (1 / 2)) := by
          gcongr
      _ ≤ ε / 6 := by nlinarith
  have hfid : 2 * (ε / 4) * r / ((1 - ε / 4) * (1 - r)) ≤ ε / 3 := by
    have hA : 1 / 2 ≤ (1 - ε / 4) * (1 - r) := by nlinarith
    rw [div_le_iff₀ (by nlinarith)]
    have h5 : ε / 2 * r ≤ ε / 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ ε / 3)]
  linarith

/-! ## The settings of item RMWEAK for the two algorithms -/

/-- The sum of `sin² α_j` over the grid is at most `qδ² ≤ ε/4`. -/
lemma sum_sin_sq_le {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) {ι : Type} [Fintype ι] (ψ : ℕ → EuclideanSpace ℂ ι)
    (hsin : ∀ j, 1 ≤ j → j ≤ qSteps κ ε → Real.sin (angle ψ j) ≤ delta κ ε) :
    ∑ j ∈ Finset.Icc 1 (qSteps κ ε), Real.sin (angle ψ j) ^ 2 ≤ ε / 4 := by
  calc ∑ j ∈ Finset.Icc 1 (qSteps κ ε), Real.sin (angle ψ j) ^ 2
      ≤ ∑ j ∈ Finset.Icc 1 (qSteps κ ε), delta κ ε ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have := Finset.mem_Icc.1 hj
        exact pow_le_pow_left₀ (sin_angle_nonneg j) (hsin j this.1 this.2) 2
    _ = (qSteps κ ε : ℝ) * delta κ ε ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    _ ≤ ε / 4 := q_delta_sq_le hκ hε

/-- **The setting of item RMWEAK on all density operators** (algorithm 1): random-time maps of Hermitian
Hamiltonians with `ψ_j` in their kernel, coherence factor `1/π`. -/
lemma setting_all {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ℝ} (hε1 : ε < 1) (q : ℕ)
    (ψ : ℕ → EuclideanSpace ℂ ι) (Hs : ℕ → Matrix ι ι ℂ) (τ : ℕ → ℝ) (hunit : ∀ j ≤ q, ‖ψ j‖ = 1)
    (hsmall : ∑ j ∈ Finset.Icc 1 q, Real.sin (angle ψ j) ^ 2 ≤ ε / 4)
    (hstep : ∀ j, 1 ≤ j → j ≤ q →
      (Hs j).IsHermitian ∧ 0 < τ j ∧ mv (Hs j) (ψ j) = ((0 : ℝ) : ℂ) • ψ j)
    (hcoh : ∀ j, 1 ≤ j → j ≤ q → ∀ ρ, IsDensity ρ →
      RMWEAK.coh (ψ j) (RANDDEPHASE.randEvol (Hs j) (τ j) ρ) ≤ 1 / Real.pi * RMWEAK.coh (ψ j) ρ) :
    RMWEAK.Setting q ψ (angle ψ) (ε / 4) (1 / Real.pi) {ρ | IsDensity ρ}
      (fun j ρ => RANDDEPHASE.randEvol (Hs j) (τ j) ρ) :=
  { unit := hunit
    angle := fun j h1 h2 => angle_spec (hunit _ (by omega)) (hunit j h2)
    factor := ⟨by positivity, by rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]⟩
    small := ⟨hsmall, by linarith⟩
    density := fun ρ hρ => hρ
    start := isDensity_ketbra (hunit 0 (Nat.zero_le _))
    maps := fun j h1 h2 ρ hρ => RANDDEPHASE.isDensity_randEvol (hstep j h1 h2).1 (hstep j h1 h2).2.1 hρ
    population := fun j h1 h2 ρ _ =>
      RANDDEPHASE.population (ι := ι) (Hs j) (τ j) (hstep j h1 h2).1 (hstep j h1 h2).2.1 (ψ j) 0
        (hunit j h2) (hstep j h1 h2).2.2 ρ
    contraction := fun j h1 h2 ρ hρ => hcoh j h1 h2 ρ hρ }

/-- **The setting of item RMWEAK on the density operators supported in the range of `Q`** (algorithm 2,
issue SSO-3). -/
lemma setting_Q {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ℝ} (hε1 : ε < 1) (q : ℕ)
    (ψ : ℕ → EuclideanSpace ℂ ι) (Hs : ℕ → Matrix ι ι ℂ) (τ : ℕ → ℝ) (Q : Matrix ι ι ℂ)
    (hunit : ∀ j ≤ q, ‖ψ j‖ = 1)
    (hsmall : ∑ j ∈ Finset.Icc 1 q, Real.sin (angle ψ j) ^ 2 ≤ ε / 4)
    (hstart : Q * ketbra (ψ 0) * Q = ketbra (ψ 0))
    (hstep : ∀ j, 1 ≤ j → j ≤ q →
      (Hs j).IsHermitian ∧ 0 < τ j ∧ mv (Hs j) (ψ j) = ((0 : ℝ) : ℂ) • ψ j)
    (hcoh : ∀ j, 1 ≤ j → j ≤ q → ∀ ρ, IsDensity ρ → Q * ρ * Q = ρ →
      Q * RANDDEPHASE.randEvol (Hs j) (τ j) ρ * Q = RANDDEPHASE.randEvol (Hs j) (τ j) ρ ∧
      RMWEAK.coh (ψ j) (RANDDEPHASE.randEvol (Hs j) (τ j) ρ) ≤ 1 / Real.pi * RMWEAK.coh (ψ j) ρ) :
    RMWEAK.Setting q ψ (angle ψ) (ε / 4) (1 / Real.pi) {ρ | IsDensity ρ ∧ Q * ρ * Q = ρ}
      (fun j ρ => RANDDEPHASE.randEvol (Hs j) (τ j) ρ) :=
  { unit := hunit
    angle := fun j h1 h2 => angle_spec (hunit _ (by omega)) (hunit j h2)
    factor := ⟨by positivity, by rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]⟩
    small := ⟨hsmall, by linarith⟩
    density := fun ρ hρ => hρ.1
    start := ⟨isDensity_ketbra (hunit 0 (Nat.zero_le _)), hstart⟩
    maps := fun j h1 h2 ρ hρ =>
      ⟨RANDDEPHASE.isDensity_randEvol (hstep j h1 h2).1 (hstep j h1 h2).2.1 hρ.1,
        (hcoh j h1 h2 ρ hρ.1 hρ.2).1⟩
    population := fun j h1 h2 ρ _ =>
      RANDDEPHASE.population (ι := ι) (Hs j) (τ j) (hstep j h1 h2).1 (hstep j h1 h2).2.1 (ψ j) 0
        (hunit j h2) (hstep j h1 h2).2.2 ρ
    contraction := fun j h1 h2 ρ hρ => (hcoh j h1 h2 ρ hρ.1 hρ.2).2 }

/-! ## Algorithm 1: `H(s^j)` with `Q = 1` -/

section Method1

variable {κ ε : ℝ} {M : ℝ → Op N} {G : Op N} {c : State N}

/-- `sin α_j ≤ δ` for `ψ_j = x(s^j)`, `j = 1, …, q`. -/
lemma sin_angle_le_1 (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s)) (hpath : PathFacts κ M G c) :
    ∀ j, 1 ≤ j → j ≤ qSteps κ ε →
      Real.sin (angle (fun i => solState (M (sGrid κ ε i)) c) j) ≤ delta κ ε := by
  obtain ⟨-, -, -, -, -, -, -, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hunit : ∀ j ≤ qSteps κ ε, ‖solState (M (sGrid κ ε j)) c‖ = 1 := fun j hj => (hspec _ (hsmem j hj)).1
  intro j h1 h2
  obtain ⟨a0, a1, ac⟩ := angle_spec (ψ := fun i => solState (M (sGrid κ ε i)) c)
    (hunit (j - 1) (by omega)) (hunit j h2)
  have hj' : j - 1 + 1 = j := by omega
  exact sin_le_delta_1 hκ hε hspec hpath (j := j - 1) (by omega) a0 a1 (by rw [hj']; exact ac)

/-- The data of step `j` of algorithm 1: `H(s^j)` Hermitian, `τ_j > 0`, `H(s^j)x(s^j) = 0`, and the coherence
contraction by `1/π` (item RANDDEPHASE's (c) with `Q = 1`, (d) with `Δ = Δ*(s^j)`). -/
lemma step_data_1 (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s)) {j : ℕ} (h2 : j ≤ qSteps κ ε) :
    (Ham (M (sGrid κ ε j)) c).IsHermitian ∧ 0 < 2 * Real.pi / gapStar κ (sGrid κ ε j) ∧
      mv (Ham (M (sGrid κ ε j)) c) (solState (M (sGrid κ ε j)) c) =
        ((0 : ℝ) : ℂ) • solState (M (sGrid κ ε j)) c ∧
      ∀ ρ, IsDensity ρ →
        RMWEAK.coh (solState (M (sGrid κ ε j)) c)
            (RANDDEPHASE.randEvol (Ham (M (sGrid κ ε j)) c) (2 * Real.pi / gapStar κ (sGrid κ ε j)) ρ) ≤
          1 / Real.pi * RMWEAK.coh (solState (M (sGrid κ ε j)) c) ρ := by
  obtain ⟨-, -, -, -, -, -, -, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hS := hspec _ (hsmem j h2)
  have hg : 0 < gapStar κ (sGrid κ ε j) := SSOTIME.gapStar_pos hκ _
  have hH : (Ham (M (sGrid κ ε j)) c).IsHermitian := hS.2.1.isHermitian
  have hτ : 0 < 2 * Real.pi / gapStar κ (sGrid κ ε j) := div_pos (by positivity) hg
  have heig : mv (Ham (M (sGrid κ ε j)) c) (solState (M (sGrid κ ε j)) c) =
      ((0 : ℝ) : ℂ) • solState (M (sGrid κ ε j)) c := by
    have h0 : act (Ham (M (sGrid κ ε j)) c) (solState (M (sGrid κ ε j)) c) = 0 := hS.2.2.2.1
    show act (Ham (M (sGrid κ ε j)) c) _ = _
    rw [h0, Complex.ofReal_zero, zero_smul]
  refine ⟨hH, hτ, heig, fun ρ hρ => ?_⟩
  exact (RANDDEPHASE.coherence (ι := Qubits N) _ _ hH hτ _ 0 hS.1 heig 1 isHermitian_one
    (Matrix.mul_one 1) (by rw [Matrix.one_mul, Matrix.mul_one]) (SCHROD.mv_one _) _ hg
    (fun E' φ hφ hφe _ hperp => gap_ham_eig hS E' φ hφ hφe hperp)
    (1 / Real.pi) ((RANDDEPHASE.uniformTime).2 _ hg).2.1 ρ hρ
    (by rw [Matrix.one_mul, Matrix.mul_one])).2

/-- **Algorithm 1 for a family with SSOHAM's spectral facts**: the method's final state is `3ε/4`-close to
`|x(1)⟩⟨x(1)|` in trace distance. -/
theorem method1 (hκ : 1 ≤ κ) (hε : 0 < ε) (hε1 : ε < 1)
    (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s)) (hpath : PathFacts κ M G c) :
    traceDist (RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (Ham (M (sGrid κ ε j)) c)
        (2 * Real.pi / gapStar κ (sGrid κ ε j)) ρ) (solState (M (sGrid κ ε 0)) c) (qSteps κ ε))
      (ketbra (solState (M (sGrid κ ε (qSteps κ ε))) c)) ≤ 3 / 4 * ε := by
  obtain ⟨-, hδ, -, -, -, -, -, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hunit : ∀ j ≤ qSteps κ ε, ‖solState (M (sGrid κ ε j)) c‖ = 1 := fun j hj => (hspec _ (hsmem j hj)).1
  have hsin := sin_angle_le_1 hκ hε hspec hpath
  have hset := setting_all hε1 (qSteps κ ε) (fun i => solState (M (sGrid κ ε i)) c)
    (fun i => Ham (M (sGrid κ ε i)) c) (fun i => 2 * Real.pi / gapStar κ (sGrid κ ε i)) hunit
    (sum_sin_sq_le hκ hε _ hsin)
    (fun _ _ h2 => ⟨(step_data_1 hκ hε hspec h2).1, (step_data_1 hκ hε hspec h2).2.1,
      (step_data_1 hκ hε hspec h2).2.2.1⟩)
    (fun _ _ h2 => (step_data_1 hκ hε hspec h2).2.2.2)
  have h := rm_error hset hε hε1 hsin hδ.le (delta_le hκ hε)
  exact h

end Method1

/-! ## Algorithm 2: `H′(s^j)` on `V = {|1⟩|c⟩}^⊥` (issue SSO-3) -/

section Method2

variable {κ ε : ℝ} {M : ℝ → Op N} {G : Op N} {c : State N}

/-- `|1⟩|c⟩` is in the kernel of `H′`. -/
lemma act_ham'_tensor_one {M' : Op N} {g : ℝ} (hs : Spectral M' c g) :
    mv (Ham' M' c) (tensor (ket (1 : Qubits 1)) c) = ((0 : ℝ) : ℂ) • tensor (ket (1 : Qubits 1)) c := by
  have hker := hs.2.2.2.2.2.2.2.2.2.1
  have hk : tensor (ket (1 : Qubits 1)) c ∈
      LinearMap.ker (act (Ham' M' c) : State (1 + N) →ₗ[ℂ] State (1 + N)) := by
    rw [hker]
    exact Submodule.subset_span (by simp)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
  show act (Ham' M' c) _ = _
  rw [hk, Complex.ofReal_zero, zero_smul]

/-- `|0⟩|x⟩` is in the kernel of `H′`. -/
lemma act_ham'_tensor_zero {M' : Op N} {g : ℝ} (hs : Spectral M' c g) :
    mv (Ham' M' c) (tensor (ket (0 : Qubits 1)) (solState M' c)) =
      ((0 : ℝ) : ℂ) • tensor (ket (0 : Qubits 1)) (solState M' c) := by
  have hker := hs.2.2.2.2.2.2.2.2.2.1
  have hk : tensor (ket (0 : Qubits 1)) (solState M' c) ∈
      LinearMap.ker (act (Ham' M' c) : State (1 + N) →ₗ[ℂ] State (1 + N)) := by
    rw [hker]
    exact Submodule.subset_span (by simp)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
  show act (Ham' M' c) _ = _
  rw [hk, Complex.ofReal_zero, zero_smul]

/-- `Q = 1 − |1,c⟩⟨1,c|` fixes `|0⟩|x⟩`. -/
lemma mv_Q_tensor_zero (x : State N) :
    mv (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) (tensor (ket (0 : Qubits 1)) x) =
      tensor (ket (0 : Qubits 1)) x := by
  rw [RANDDEPHASE.mv_sub, SCHROD.mv_one, RANDDEPHASE.mv_ketbra,
    SSOHAM.mem_Vsub.1 (SSOHAM.tensor0_mem_Vsub (c := c) x), zero_smul, sub_zero]

/-- `sin α_j ≤ δ` for `ψ_j = |0⟩x(s^j)`, `j = 1, …, q`. -/
lemma sin_angle_le_2 (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s)) (hpath : PathFacts κ M G c) :
    ∀ j, 1 ≤ j → j ≤ qSteps κ ε →
      Real.sin (angle (fun i => tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε i)) c)) j) ≤
        delta κ ε := by
  obtain ⟨-, -, -, -, -, -, -, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hunit : ∀ j ≤ qSteps κ ε, ‖tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε j)) c)‖ = 1 :=
    fun j hj => by rw [norm_tensor, norm_ket, one_mul]; exact (hspec _ (hsmem j hj)).1
  intro j h1 h2
  obtain ⟨a0, a1, ac⟩ :=
    angle_spec (ψ := fun i => tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε i)) c))
      (hunit (j - 1) (by omega)) (hunit j h2)
  have hj' : j - 1 + 1 = j := by omega
  exact sin_le_delta_2 hκ hε hspec hpath (j := j - 1) (by omega) a0 a1 (by rw [hj']; exact ac)

/-- The data of step `j` of algorithm 2: `H′(s^j)` Hermitian, `τ_j > 0`, `H′(s^j)|0⟩x(s^j) = 0`, and on the range of
`Q = 1 − |1,c⟩⟨1,c|` the invariance and the coherence contraction by `1/π` (item RANDDEPHASE's (c), (d) with
`Δ = √Δ*(s^j)`; issue SSO-3). -/
lemma step_data_2 (hκ : 1 ≤ κ) (hε : 0 < ε) (hc : ‖c‖ = 1)
    (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s)) {j : ℕ} (h2 : j ≤ qSteps κ ε) :
    (Ham' (M (sGrid κ ε j)) c).IsHermitian ∧ 0 < 2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j)) ∧
      mv (Ham' (M (sGrid κ ε j)) c) (tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε j)) c)) =
        ((0 : ℝ) : ℂ) • tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε j)) c) ∧
      ∀ ρ, IsDensity ρ →
        (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) * ρ * (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) = ρ →
        (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) *
            RANDDEPHASE.randEvol (Ham' (M (sGrid κ ε j)) c)
              (2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))) ρ *
            (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) =
          RANDDEPHASE.randEvol (Ham' (M (sGrid κ ε j)) c)
            (2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))) ρ ∧
        RMWEAK.coh (tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε j)) c))
            (RANDDEPHASE.randEvol (Ham' (M (sGrid κ ε j)) c)
              (2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))) ρ) ≤
          1 / Real.pi * RMWEAK.coh (tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε j)) c)) ρ := by
  obtain ⟨-, -, -, -, -, -, -, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hS := hspec _ (hsmem j h2)
  have hH : (Ham' (M (sGrid κ ε j)) c).IsHermitian := hS.2.2.2.2.2.2.1
  have hg : 0 < Real.sqrt (gapStar κ (sGrid κ ε j)) := Real.sqrt_pos.2 (SSOTIME.gapStar_pos hκ _)
  have hτ : 0 < 2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j)) := div_pos (by positivity) hg
  have hw1 : ‖tensor (ket (1 : Qubits 1)) c‖ = 1 := norm_tensor_one hc
  have hQH : (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) * Ham' (M (sGrid κ ε j)) c =
      Ham' (M (sGrid κ ε j)) c * (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) := by
    have hK := RANDDEPHASE.ketbra_mul_comm hH (act_ham'_tensor_one hS)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hK]
  have hx1 : ‖tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε j)) c)‖ = 1 := by
    rw [norm_tensor, norm_ket, one_mul]; exact hS.1
  refine ⟨hH, hτ, act_ham'_tensor_zero hS, fun ρ hρ hQρ => ?_⟩
  exact RANDDEPHASE.coherence (ι := Qubits (1 + N)) _ _ hH hτ _ 0 hx1 (act_ham'_tensor_zero hS) _
    (RANDDEPHASE.isHermitian_perp _) (RANDDEPHASE.perp_mul_perp hw1) hQH (mv_Q_tensor_zero _) _ hg
    (fun E' φ hφ hφe hφQ hperp => gap_ham'_eig hc hS E' φ hφ hφe hφQ hperp)
    (1 / Real.pi) ((RANDDEPHASE.uniformTime).2 _ hg).2.1 ρ hρ hQρ

/-- **Algorithm 2 for a family with SSOHAM's spectral facts**: the method's final state is `3ε/4`-close to
`|0⟩|x(1)⟩⟨0|⟨x(1)|` in trace distance. -/
theorem method2 (hκ : 1 ≤ κ) (hε : 0 < ε) (hε1 : ε < 1) (hc : ‖c‖ = 1)
    (hspec : ∀ s ∈ Icc (0 : ℝ) 1, Spectral (M s) c (gapStar κ s)) (hpath : PathFacts κ M G c) :
    traceDist (RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (Ham' (M (sGrid κ ε j)) c)
        (2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))) ρ)
        (tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε 0)) c)) (qSteps κ ε))
      (ketbra (tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε (qSteps κ ε))) c))) ≤ 3 / 4 * ε := by
  obtain ⟨-, hδ, -, -, -, -, -, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hunit : ∀ j ≤ qSteps κ ε, ‖tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε j)) c)‖ = 1 :=
    fun j hj => by rw [norm_tensor, norm_ket, one_mul]; exact (hspec _ (hsmem j hj)).1
  have hsin := sin_angle_le_2 hκ hε hspec hpath
  have hQψ := mv_Q_tensor_zero (c := c) (solState (M (sGrid κ ε 0)) c)
  have hstart : (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) *
      ketbra (tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε 0)) c)) *
      (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) =
      ketbra (tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε 0)) c)) := by
    rw [RANDDEPHASE.mul_ketbra_of_mv hQψ, RANDDEPHASE.ketbra_mul_of_mv (RANDDEPHASE.isHermitian_perp _) hQψ]
  have hset := setting_Q hε1 (qSteps κ ε)
    (fun i => tensor (ket (0 : Qubits 1)) (solState (M (sGrid κ ε i)) c))
    (fun i => Ham' (M (sGrid κ ε i)) c) (fun i => 2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε i)))
    (1 - ketbra (tensor (ket (1 : Qubits 1)) c)) hunit (sum_sin_sq_le hκ hε _ hsin) hstart
    (fun _ _ h2 => ⟨(step_data_2 hκ hε hc hspec h2).1, (step_data_2 hκ hε hc hspec h2).2.1,
      (step_data_2 hκ hε hc hspec h2).2.2.1⟩)
    (fun _ _ h2 => (step_data_2 hκ hε hc hspec h2).2.2.2)
  have h := rm_error hset hε hε1 hsin hδ.le (delta_le hκ hε)
  exact h

end Method2

end

end QCertBench.SSOQLSP
