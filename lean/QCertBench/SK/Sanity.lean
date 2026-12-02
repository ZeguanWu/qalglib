import QCertBench.SK.Statement
import QCertBench.HYBRID.Telescope
import QCertBench.CIRCUIT.Circuits

/-!
# SK: sanity checks for the statement

Everything here is proved; nothing here is part of the statement, and the proof does not use it.

1. **The definitions are the textbook ones.** `seqOp` is the product `g₁ ⋯ g_m` (`seqOp_append`),
   `seqInv` gives the inverse operator (`seqOp_seqInv`), `solovayKitaev` returns
   `U_n = V_{n-1} W_{n-1} V†_{n-1} W†_{n-1} U_{n-1}` (`seqOp_solovayKitaev_succ`), and `lookup`
   returns a closest sequence of length at most `l₀` (`lookup_spec`). `epsSeq` is (1)
   (`epsSeq_one`), `depth` is `0` at `ϵ = ϵ₀` (`depth_self`), and `3 < ln 5 / ln(3/2) < 4`
   (`skExponent_bounds`; DN05: `≈ 3.97`).
2. **The identity is approximated by the empty sequence** (`identity_by_empty`).
3. **All hypotheses can hold together** (`hypotheses_hold_one`): for `d = 1`, `{I}` is an instruction
   set, `(V, W) = (I, I)` is a `GC-Approx-Decompose` routine, and the table of length `0` is an
   `ϵ₀`-approximation with `ϵ₀ c²_approx < 1`. For `d ≥ 2` the existence of a routine is the
   statement's own claim `GCApproxDecompose`, and of a table `BasicApproximation`.
4. **A concrete instruction set for `SU(2)`** (`rotSet_isInstructionSet`): the rotations by one
   radian about the `x` and `z` axes of the Bloch sphere and their inverses,
   `{R_x(±1), R_z(±1)}`. It generates a dense subgroup because `1/(4π)` is irrational and every
   `U ∈ SU(2)` is `R_z(α) R_x(β) R_z(γ)` (`euler`).
5. **For `d = 2` a sequence is a one-qubit CIRCUIT circuit** (`circuit_bridge`): the gates in time
   order `g_m, …, g₁` on wire `0` have CIRCUIT's operator `op1 (g₁ ⋯ g_m)`, gate count `m`, and
   CIRCUIT's inverse circuit has the operator of `seqInv`.
-/

namespace QCertBench.SK.Sanity

open Matrix QCertBench.SK
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

/-! ## 1. The definitions in textbook form -/

theorem seqOp_nil : seqOp ([] : List (Mat d)) = 1 := by simp [seqOp]

theorem seqOp_append (S T : List (Mat d)) : seqOp (S ++ T) = seqOp S * seqOp T := by
  simp [seqOp, List.prod_append]

theorem seqOp_seqInv (S : List (Mat d)) : seqOp (seqInv S) = (seqOp S)ᴴ := by
  induction S with
  | nil => simp [seqOp, seqInv]
  | cons g S ih =>
    simp only [seqOp, seqInv, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, conjTranspose_mul] at ih ⊢
    rw [ih]

/-- The algorithm's step returns `U_n = V_{n-1} W_{n-1} V†_{n-1} W†_{n-1} U_{n-1}`. -/
theorem seqOp_solovayKitaev_succ (basic : Mat d → List (Mat d)) (gc : Mat d → Mat d × Mat d)
    (n : ℕ) (U : Mat d) :
    seqOp (solovayKitaev basic gc (n + 1) U) =
      seqOp (solovayKitaev basic gc n (gc (U * (seqOp (solovayKitaev basic gc n U))ᴴ)).1) *
      seqOp (solovayKitaev basic gc n (gc (U * (seqOp (solovayKitaev basic gc n U))ᴴ)).2) *
      (seqOp (solovayKitaev basic gc n (gc (U * (seqOp (solovayKitaev basic gc n U))ᴴ)).1))ᴴ *
      (seqOp (solovayKitaev basic gc n (gc (U * (seqOp (solovayKitaev basic gc n U))ᴴ)).2))ᴴ *
      seqOp (solovayKitaev basic gc n U) := by
  simp only [solovayKitaev, seqOp_append, seqOp_seqInv]

theorem solovayKitaev_zero (basic : Mat d → List (Mat d)) (gc : Mat d → Mat d × Mat d)
    (U : Mat d) : solovayKitaev basic gc 0 U = basic U := rfl

/-- `lookup 𝒢 l₀ U` is a sequence from `𝒢` of length at most `l₀`, and no such sequence is
closer to `U`. -/
theorem lookup_spec (𝒢 : Finset (Mat d)) (l₀ : ℕ) (U : Mat d) :
    IsSeq 𝒢 (lookup 𝒢 l₀ U) ∧ (lookup 𝒢 l₀ U).length ≤ l₀ ∧
      ∀ S, IsSeq 𝒢 S → S.length ≤ l₀ →
        opDist U (seqOp (lookup 𝒢 l₀ U)) ≤ opDist U (seqOp S) := by
  unfold lookup
  generalize_proofs h
  obtain ⟨hmem, hmin⟩ := h.choose_spec
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
    exact x.2
  · simpa using hmem
  · intro S hS hl
    lift S to List 𝒢 using hS
    exact hmin S (by simpa using hl)

theorem epsSeq_one (c ε₀ : ℝ) : epsSeq c ε₀ 1 = c * ε₀ ^ (3 / 2 : ℝ) := rfl

theorem depth_self (c ε₀ : ℝ) : depth c ε₀ ε₀ = 0 := by
  unfold depth
  simp

/-- DN05's `c ≈ 3.97`: `3 < ln 5 / ln(3/2) < 4`. -/
theorem skExponent_bounds : 3 < skExponent ∧ skExponent < 4 := by
  have h1 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h3 : Real.log ((3 / 2) ^ 3) < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 5 < Real.log ((3 / 2) ^ 4) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h3 h4
  push_cast at h3 h4
  unfold skExponent
  exact ⟨by rw [lt_div_iff₀ h1]; linarith, by rw [div_lt_iff₀ h1]; linarith⟩

/-! ## 2. The identity and the empty sequence -/

theorem identity_by_empty (𝒢 : Finset (Mat d)) (ε : ℝ) (hε : 0 < ε) :
    IsSeq 𝒢 [] ∧ ([] : List (Mat d)).length = 0 ∧ opDist 1 (seqOp ([] : List (Mat d))) < ε := by
  refine ⟨by simp [IsSeq], rfl, ?_⟩
  simpa [opDist, seqOp] using hε

/-- **Definition 1, item 3, two ways.** The operators of sequences from `𝒢` are the monoid generated
by `𝒢`; when `𝒢 ⊆ SU(d)` is closed under `g ↦ g† = g⁻¹`, that is the group generated by `𝒢`. So
"every `U ∈ SU(d)` is within every `ϵ > 0` of a sequence from `𝒢`" (DN05's "This means …", the
reading of `IsInstructionSet`) is the same as "`SU(d)` lies in the closure of the generated group". -/
theorem approx_iff_closure (𝒢 : Finset (Mat d)) :
    (∀ U ∈ SU d, ∀ ϵ : ℝ, 0 < ϵ → ∃ S, IsSeq 𝒢 S ∧ opDist U (seqOp S) < ϵ) ↔
      (SU d : Set (Mat d)) ⊆ closure (Submonoid.closure (𝒢 : Set (Mat d)) : Set (Mat d)) := by
  constructor
  · intro h U hU
    rw [Metric.mem_closure_iff]
    intro ϵ hϵ
    obtain ⟨S, hS, hd⟩ := h U hU ϵ hϵ
    refine ⟨seqOp S, Submonoid.list_prod_mem _ fun g hg => Submonoid.subset_closure (hS g hg), ?_⟩
    rw [dist_eq_norm]; exact hd
  · intro h U hU ϵ hϵ
    obtain ⟨m, hm, hd⟩ := Metric.mem_closure_iff.1 (h hU) ϵ hϵ
    obtain ⟨S, hS, rfl⟩ := Submonoid.exists_list_of_mem_closure hm
    exact ⟨S, fun g hg => hS g hg, by rw [opDist, ← dist_eq_norm]; exact hd⟩

/-- For `𝒢` closed under `g ↦ g†` inside `SU(d)`, the monoid generated by `𝒢` is closed under
inverses (`(g₁ ⋯ g_m)⁻¹ = g_m† ⋯ g₁†`), so it is the group generated by `𝒢`. -/
theorem closure_inv_mem {𝒢 : Finset (Mat d)} (h𝒢 : ∀ g ∈ 𝒢, g ∈ SU d) (hinv : ∀ g ∈ 𝒢, gᴴ ∈ 𝒢)
    {m : Mat d} (hm : m ∈ Submonoid.closure (𝒢 : Set (Mat d))) :
    m * mᴴ = 1 ∧ mᴴ ∈ Submonoid.closure (𝒢 : Set (Mat d)) := by
  obtain ⟨S, hS, rfl⟩ := Submonoid.exists_list_of_mem_closure hm
  have hSU : S.prod ∈ SU d := Submonoid.list_prod_mem _ fun g hg => h𝒢 g (hS g hg)
  refine ⟨?_, ?_⟩
  · rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hSU).1
  · have : (S.prod)ᴴ = seqOp (seqInv S) := (seqOp_seqInv S).symm
    rw [this]
    refine Submonoid.list_prod_mem _ fun g hg => Submonoid.subset_closure ?_
    simp only [seqInv, List.mem_reverse, List.mem_map] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    exact hinv x (hS x hx)

/-! ## 3. All hypotheses together, for `d = 1` -/

theorem su_one_eq {U : Mat 1} (hU : U ∈ SU 1) : U = 1 := by
  have hdet := (mem_specialUnitaryGroup_iff.1 hU).2
  ext i j
  fin_cases i; fin_cases j
  simpa [det_unique] using hdet

theorem isInstructionSet_one : IsInstructionSet ({1} : Finset (Mat 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rw [Finset.mem_singleton.1 hg]
    exact one_mem _
  · intro g hg
    rw [Finset.mem_singleton.1 hg]
    simp
  · intro U hU ε hε
    refine ⟨[], by simp [IsSeq], ?_⟩
    simpa [opDist, seqOp, su_one_eq hU] using hε

theorem gc_one : IsGCApproxDecompose (d := 1) 1 1 (fun _ => (1, 1)) := by
  intro Δ hΔ
  refine ⟨one_mem _, one_mem _, fun ε hε _ => ?_⟩
  simp only [groupComm, su_one_eq hΔ, opDist, conjTranspose_one, mul_one, sub_self, norm_zero,
    one_mul]
  exact ⟨Real.rpow_pos_of_pos hε _, Real.sqrt_pos.2 hε, Real.sqrt_pos.2 hε⟩

theorem net_one (U : Mat 1) (hU : U ∈ SU 1) :
    opDist U (seqOp (lookup ({1} : Finset (Mat 1)) 0 U)) < 1 / 1000 := by
  have h := (lookup_spec ({1} : Finset (Mat 1)) 0 U).2.2 [] (by simp [IsSeq]) (by simp)
  have h0 : opDist U (seqOp ([] : List (Mat 1))) = 0 := by simp [opDist, seqOp, su_one_eq hU]
  linarith

/-- For `d = 1` every hypothesis of `Recursion` and `Theorem1Algorithm` holds at once. -/
theorem hypotheses_hold_one :
    IsInstructionSet ({1} : Finset (Mat 1)) ∧
    IsGCApproxDecompose (d := 1) 1 1 (fun _ => (1, 1)) ∧
    (0 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) * cApprox 1 1 ^ 2 < 1 ∧
    ∀ U ∈ SU 1, opDist U (seqOp (lookup ({1} : Finset (Mat 1)) 0 U)) < 1 / 1000 :=
  ⟨isInstructionSet_one, gc_one, by norm_num, by norm_num [cApprox], net_one⟩


/-! ## 4. An instruction set for `SU(2)`: rotations by one radian -/

/-- Pauli `X`. -/
def pauliX : Mat 2 := !![0, 1; 1, 0]

/-- Pauli `Z`. -/
def pauliZ : Mat 2 := !![1, 0; 0, -1]

/-- The rotation of the Bloch sphere by `θ` about the axis of the Pauli matrix `P`:
`cos(θ/2) I − i sin(θ/2) P`. -/
def rot (P : Mat 2) (θ : ℝ) : Mat 2 :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Mat 2) + (-Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • P

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX, mul_fin_two, one_fin_two]; norm_num

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ, mul_fin_two, one_fin_two]; norm_num

theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem rot_mul (P : Mat 2) (hP : P * P = 1) (a b : ℝ) : rot P a * rot P b = rot P (a + b) := by
  have hc : Real.cos ((a + b) / 2) =
      Real.cos (a / 2) * Real.cos (b / 2) - Real.sin (a / 2) * Real.sin (b / 2) := by
    rw [add_div, Real.cos_add]
  have hs : Real.sin ((a + b) / 2) =
      Real.sin (a / 2) * Real.cos (b / 2) + Real.cos (a / 2) * Real.sin (b / 2) := by
    rw [add_div, Real.sin_add]
  simp only [rot, hc, hs, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hP]
  push_cast
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem rot_zero (P : Mat 2) : rot P 0 = 1 := by simp [rot]

theorem rot_conjTranspose (P : Mat 2) (hP : Pᴴ = P) (θ : ℝ) : (rot P θ)ᴴ = rot P (-θ) := by
  have h1 : star ((Real.cos (θ / 2) : ℝ) : ℂ) = ((Real.cos (-θ / 2) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, neg_div, Real.cos_neg]
  have h2 : star (-Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) =
      -Complex.I * ((Real.sin (-θ / 2) : ℝ) : ℂ) := by
    rw [star_mul', Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_div,
      Real.sin_neg]
    push_cast
    ring
  rw [rot, rot, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hP,
    h1, h2]

theorem rot_mem_unitaryGroup (P : Mat 2) (hP2 : P * P = 1) (hP : Pᴴ = P) (θ : ℝ) :
    rot P θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, rot_conjTranspose P hP, rot_mul P hP2]
  simp [rot_zero]

/-- The phase `e^{ix}`. -/
def ph (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem ph_eq (x : ℝ) : ph x = ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
  rw [ph, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem ph_add (x y : ℝ) : ph x * ph y = ph (x + y) := by
  simp only [ph, ← Complex.exp_add]; push_cast; ring_nf

theorem star_ph (x : ℝ) : star (ph x) = ph (-x) := by
  rw [ph, ph, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem ph_pi_div_two : ph (Real.pi / 2) = Complex.I := by
  rw [ph_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

theorem ph_neg_pi_div_two : ph (-(Real.pi / 2)) = -Complex.I := by
  rw [← star_ph, ph_pi_div_two, Complex.star_def, Complex.conj_I]

theorem rot_pauliZ_eq (θ : ℝ) : rot pauliZ θ = !![ph (-(θ / 2)), 0; 0, ph (θ / 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, pauliZ, ph_eq, one_fin_two] <;> ring

theorem rot_pauliX_eq (θ : ℝ) : rot pauliX θ =
    !![((Real.cos (θ / 2) : ℝ) : ℂ), -Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ);
      -Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ), ((Real.cos (θ / 2) : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, pauliX, one_fin_two]

theorem det_rot_pauliX (θ : ℝ) : (rot pauliX θ).det = 1 := by
  rw [rot_pauliX_eq, det_fin_two_of]
  linear_combination (exp := 1) (by exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2) :
      ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1) -
    ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq

theorem det_rot_pauliZ (θ : ℝ) : (rot pauliZ θ).det = 1 := by
  rw [rot_pauliZ_eq, det_fin_two_of, ph_add]
  simp [ph]

theorem rot_pauliX_mem (θ : ℝ) : rot pauliX θ ∈ SU 2 :=
  mem_specialUnitaryGroup_iff.2
    ⟨rot_mem_unitaryGroup _ pauliX_mul_self pauliX_conjTranspose θ, det_rot_pauliX θ⟩

theorem rot_pauliZ_mem (θ : ℝ) : rot pauliZ θ ∈ SU 2 :=
  mem_specialUnitaryGroup_iff.2
    ⟨rot_mem_unitaryGroup _ pauliZ_mul_self pauliZ_conjTranspose θ, det_rot_pauliZ θ⟩

theorem norm_pauli_le {P : Mat 2} (hP2 : P * P = 1) (hP : Pᴴ = P) : ‖P‖ ≤ 1 :=
  HYBRID.norm_le_one_of_mem_unitaryGroup (by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hP, hP2])

/-- `‖R_P(a) − R_P(b)‖ ≤ |a − b|`. -/
theorem norm_rot_sub_le {P : Mat 2} (hP : ‖P‖ ≤ 1) (a b : ℝ) :
    ‖rot P a - rot P b‖ ≤ |a - b| := by
  have h : rot P a - rot P b =
      ((Real.cos (a / 2) - Real.cos (b / 2) : ℝ) : ℂ) • (1 : Mat 2) +
        (-Complex.I * ((Real.sin (a / 2) - Real.sin (b / 2) : ℝ) : ℂ)) • P := by
    simp only [rot]; push_cast; module
  rw [h]
  have hc := Real.abs_cos_sub_cos_le (a / 2) (b / 2)
  have hs := Real.abs_sin_sub_sin_le (a / 2) (b / 2)
  have h1 : ‖(1 : Mat 2)‖ ≤ 1 := HYBRID.norm_one_le
  calc _ ≤ ‖((Real.cos (a / 2) - Real.cos (b / 2) : ℝ) : ℂ) • (1 : Mat 2)‖ +
          ‖(-Complex.I * ((Real.sin (a / 2) - Real.sin (b / 2) : ℝ) : ℂ)) • P‖ := norm_add_le _ _
    _ ≤ |Real.cos (a / 2) - Real.cos (b / 2)| * 1 + |Real.sin (a / 2) - Real.sin (b / 2)| * 1 := by
        rw [norm_smul, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        gcongr
    _ ≤ |a / 2 - b / 2| + |a / 2 - b / 2| := by linarith
    _ = |a - b| := by rw [← two_mul, ← abs_two, ← abs_mul]; ring_nf

theorem rot_add_int_mul (P : Mat 2) (θ : ℝ) (m : ℤ) :
    rot P (θ + m * (4 * Real.pi)) = rot P θ := by
  have h : (θ + m * (4 * Real.pi)) / 2 = θ / 2 + m * (2 * Real.pi) := by ring
  simp only [rot, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem rot_pow (P : Mat 2) (hP : P * P = 1) (θ : ℝ) (n : ℕ) : rot P θ ^ n = rot P (n * θ) := by
  induction n with
  | zero => simp [rot_zero]
  | succ n ih =>
    rw [pow_succ, ih, rot_mul P hP]
    congr 1
    push_cast
    ring

/-- The sequence of `|k|` copies of `R_P(1)` (if `k ≥ 0`) or of `R_P(−1)` (if `k < 0`). -/
def intSeq (P : Mat 2) (k : ℤ) : List (Mat 2) :=
  if 0 ≤ k then List.replicate k.toNat (rot P 1) else List.replicate (-k).toNat (rot P (-1))

theorem seqOp_intSeq (P : Mat 2) (hP : P * P = 1) (k : ℤ) : seqOp (intSeq P k) = rot P k := by
  unfold intSeq seqOp
  split_ifs with hk
  · rw [List.prod_replicate, rot_pow P hP]
    congr 1
    have : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by rw [Int.toNat_of_nonneg hk]
    push_cast at this
    rw [this, mul_one]
  · rw [List.prod_replicate, rot_pow P hP]
    congr 1
    have : (((-k).toNat : ℤ) : ℝ) = ((-k : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at this
    rw [this]
    ring

/-- `1/(4π)` is irrational, so the integers are dense modulo `4π`. -/
theorem exists_int_near (θ η : ℝ) (hη : 0 < η) :
    ∃ k m : ℤ, |(k : ℝ) + m * (4 * Real.pi) - θ| < η := by
  have hirr : Irrational ((1 : ℝ) / (4 * Real.pi)) := by
    have h := (irrational_pi.mul_ratCast (q := 4) (by norm_num)).inv
    rw [one_div]
    convert h using 2
    push_cast
    ring
  obtain ⟨z, hz1, hz2⟩ := Metric.dense_iff.1 (dense_addSubgroupClosure_pair_iff.2 hirr) θ η hη
  obtain ⟨k, m, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz2
  refine ⟨k, m, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hz1
  simpa [zsmul_eq_mul] using hz1

/-- Every rotation about a Pauli axis is within `η` of an integer power of `R_P(±1)`. -/
theorem exists_intSeq_near {P : Mat 2} (hP : ‖P‖ ≤ 1) (θ η : ℝ) (hη : 0 < η) :
    ∃ k : ℤ, ‖rot P θ - rot P k‖ < η := by
  obtain ⟨k, m, h⟩ := exists_int_near θ η hη
  refine ⟨k, ?_⟩
  rw [← rot_add_int_mul P k m]
  calc _ ≤ |θ - (k + m * (4 * Real.pi))| := norm_rot_sub_le hP _ _
    _ < η := by rw [abs_sub_comm]; exact h

/-- An `SU(2)` matrix has the form `[[a, −b̄], [b, ā]]` with `|a|² + |b|² = 1`. -/
theorem su2_form {U : Mat 2} (hU : U ∈ SU 2) :
    U 1 1 = star (U 0 0) ∧ U 0 1 = -star (U 1 0) ∧ ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
  obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hU
  have hinv : U⁻¹ = star U := inv_eq_right_inv (mem_unitaryGroup_iff.1 hu)
  rw [inv_def, hdet, Ring.inverse_one, one_smul, adjugate_fin_two] at hinv
  have e00 : U 1 1 = star (U 0 0) := by
    have := congrFun (congrFun hinv 0) 0
    simpa [star_eq_conjTranspose] using this
  have e01 : U 0 1 = -star (U 1 0) := by
    have := congrFun (congrFun hinv 0) 1
    simp at this
    rw [Complex.star_def]
    linear_combination (-1 : ℂ) * this
  refine ⟨e00, e01, ?_⟩
  rw [det_fin_two, e00, e01] at hdet
  have h : (U 0 0 * (starRingEnd ℂ) (U 0 0) + (starRingEnd ℂ) (U 1 0) * U 1 0) = 1 := by
    rw [← hdet]; simp only [Complex.star_def]; ring
  rw [Complex.mul_conj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- The product `R_z(α) R_x(β) R_z(γ)` entry by entry. -/
theorem rot_zxz (α β γ : ℝ) : rot pauliZ α * rot pauliX β * rot pauliZ γ =
    !![ph (-(α / 2)) * ((Real.cos (β / 2) : ℝ) : ℂ) * ph (-(γ / 2)),
        ph (-(α / 2)) * (-Complex.I * ((Real.sin (β / 2) : ℝ) : ℂ)) * ph (γ / 2);
      ph (α / 2) * (-Complex.I * ((Real.sin (β / 2) : ℝ) : ℂ)) * ph (-(γ / 2)),
        ph (α / 2) * ((Real.cos (β / 2) : ℝ) : ℂ) * ph (γ / 2)] := by
  rw [rot_pauliZ_eq, rot_pauliX_eq, rot_pauliZ_eq, mul_fin_two, mul_fin_two]
  simp

/-- **Euler decomposition:** every `U ∈ SU(2)` is `R_z(α) R_x(β) R_z(γ)`. -/
theorem euler {U : Mat 2} (hU : U ∈ SU 2) :
    ∃ α β γ : ℝ, U = rot pauliZ α * rot pauliX β * rot pauliZ γ := by
  obtain ⟨h11, h01, hn⟩ := su2_form hU
  have ha1 : ‖U 0 0‖ ≤ 1 := by nlinarith [norm_nonneg (U 0 0), norm_nonneg (U 1 0)]
  have hb : ‖U 1 0‖ = Real.sqrt (1 - ‖U 0 0‖ ^ 2) := by
    rw [← hn, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
  have hA : ((‖U 0 0‖ : ℝ) : ℂ) * ph (U 0 0).arg = U 0 0 := Complex.norm_mul_exp_arg_mul_I _
  have hB : ((‖U 1 0‖ : ℝ) : ℂ) * ph (U 1 0).arg = U 1 0 := Complex.norm_mul_exp_arg_mul_I _
  generalize (U 0 0).arg = θa at hA
  generalize (U 1 0).arg = θb at hB
  refine ⟨θb + Real.pi / 2 - θa, 2 * Real.arccos ‖U 0 0‖, -θa - θb - Real.pi / 2, ?_⟩
  have hcos : Real.cos (2 * Real.arccos ‖U 0 0‖ / 2) = ‖U 0 0‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact Real.cos_arccos (by linarith [norm_nonneg (U 0 0)]) ha1
  have hsin : Real.sin (2 * Real.arccos ‖U 0 0‖ / 2) = ‖U 1 0‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos, hb]
  rw [rot_zxz, hcos, hsin]
  set a := U 0 0
  set b := U 1 0
  have e00 : ph (-((θb + Real.pi / 2 - θa) / 2)) * ((‖a‖ : ℝ) : ℂ) *
      ph (-((-θa - θb - Real.pi / 2) / 2)) = a := by
    calc _ = ((‖a‖ : ℝ) : ℂ) * (ph (-((θb + Real.pi / 2 - θa) / 2)) *
          ph (-((-θa - θb - Real.pi / 2) / 2))) := by ring
      _ = ((‖a‖ : ℝ) : ℂ) * ph θa := by rw [ph_add]; congr 2; ring
      _ = a := hA
  have e10 : ph ((θb + Real.pi / 2 - θa) / 2) * (-Complex.I * ((‖b‖ : ℝ) : ℂ)) *
      ph (-((-θa - θb - Real.pi / 2) / 2)) = b := by
    calc _ = -Complex.I * ((‖b‖ : ℝ) : ℂ) * (ph ((θb + Real.pi / 2 - θa) / 2) *
          ph (-((-θa - θb - Real.pi / 2) / 2))) := by ring
      _ = -Complex.I * ((‖b‖ : ℝ) : ℂ) * (ph θb * ph (Real.pi / 2)) := by
          congr 1; rw [ph_add, ph_add]; congr 1; ring
      _ = ((‖b‖ : ℝ) : ℂ) * ph θb := by
          rw [ph_pi_div_two]; linear_combination (-(((‖b‖ : ℝ) : ℂ) * ph θb)) * Complex.I_sq
      _ = b := hB
  have e01 : ph (-((θb + Real.pi / 2 - θa) / 2)) * (-Complex.I * ((‖b‖ : ℝ) : ℂ)) *
      ph ((-θa - θb - Real.pi / 2) / 2) = -star b := by
    calc _ = -Complex.I * ((‖b‖ : ℝ) : ℂ) * (ph (-((θb + Real.pi / 2 - θa) / 2)) *
          ph ((-θa - θb - Real.pi / 2) / 2)) := by ring
      _ = -Complex.I * ((‖b‖ : ℝ) : ℂ) * (ph (-θb) * ph (-(Real.pi / 2))) := by
          congr 1; rw [ph_add, ph_add]; congr 1; ring
      _ = -(((‖b‖ : ℝ) : ℂ) * ph (-θb)) := by
          rw [ph_neg_pi_div_two]; linear_combination (((‖b‖ : ℝ) : ℂ) * ph (-θb)) * Complex.I_sq
      _ = -star b := by
          conv_rhs => rw [← hB]
          rw [star_mul', star_ph, Complex.star_def, Complex.conj_ofReal]
  have e11 : ph ((θb + Real.pi / 2 - θa) / 2) * ((‖a‖ : ℝ) : ℂ) *
      ph ((-θa - θb - Real.pi / 2) / 2) = star a := by
    calc _ = ((‖a‖ : ℝ) : ℂ) * (ph ((θb + Real.pi / 2 - θa) / 2) *
          ph ((-θa - θb - Real.pi / 2) / 2)) := by ring
      _ = ((‖a‖ : ℝ) : ℂ) * ph (-θa) := by rw [ph_add]; congr 2; ring
      _ = star a := by
          conv_rhs => rw [← hA]
          rw [star_mul', star_ph, Complex.star_def, Complex.conj_ofReal]
  rw [e00, e10, e01, e11, ← h11, ← h01]
  exact (eta_fin_two U)

/-- `{R_x(1), R_x(−1), R_z(1), R_z(−1)}`. -/
def rotSet : Finset (Mat 2) :=
  {rot pauliX 1, rot pauliX (-1), rot pauliZ 1, rot pauliZ (-1)}

theorem intSeq_isSeq_X (k : ℤ) : IsSeq rotSet (intSeq pauliX k) := by
  intro g hg
  unfold intSeq at hg
  split_ifs at hg <;> obtain ⟨-, rfl⟩ := List.mem_replicate.1 hg <;> simp [rotSet]

theorem intSeq_isSeq_Z (k : ℤ) : IsSeq rotSet (intSeq pauliZ k) := by
  intro g hg
  unfold intSeq at hg
  split_ifs at hg <;> obtain ⟨-, rfl⟩ := List.mem_replicate.1 hg <;> simp [rotSet]

/-- Three unitary factors: `‖ABC − A'B'C'‖ ≤ ‖A − A'‖ + ‖B − B'‖ + ‖C − C'‖`, from HYBRID's
Eq. (1.68) (`HYBRID.eq168`). -/
theorem norm_mul3_sub_le {A B C A' B' C' : Mat 2}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) (hB : B ∈ unitaryGroup (Fin 2) ℂ)
    (hC : C ∈ unitaryGroup (Fin 2) ℂ) (hA' : A' ∈ unitaryGroup (Fin 2) ℂ)
    (hB' : B' ∈ unitaryGroup (Fin 2) ℂ) (hC' : C' ∈ unitaryGroup (Fin 2) ℂ) :
    ‖A * B * C - A' * B' * C'‖ ≤ ‖A - A'‖ + ‖B - B'‖ + ‖C - C'‖ := by
  let U : ℕ → Mat 2 := fun i => if i = 3 then A else if i = 2 then B else C
  let V : ℕ → Mat 2 := fun i => if i = 3 then A' else if i = 2 then B' else C'
  have h := HYBRID.eq168 (Fin 2) 3 U V (by
    intro i _
    simp only [U, V]
    split_ifs <;> exact ⟨‹_›, ‹_›⟩)
  have hU3 : HYBRID.orderedProd U 3 = A * B * C := by
    simp [HYBRID.orderedProd, U, mul_assoc]
  have hV3 : HYBRID.orderedProd V 3 = A' * B' * C' := by
    simp [HYBRID.orderedProd, V, mul_assoc]
  have hs : ∑ i ∈ Finset.Icc 1 3, ‖U i - V i‖ = ‖A - A'‖ + ‖B - B'‖ + ‖C - C'‖ := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by rfl]
    simp [U, V]
    ring
  rw [hU3, hV3, hs] at h
  exact h

/-- **The instruction set `{R_x(±1), R_z(±1)}` for `SU(2)`.** -/
theorem rotSet_isInstructionSet : IsInstructionSet rotSet := by
  have hXn : ‖pauliX‖ ≤ 1 := norm_pauli_le pauliX_mul_self pauliX_conjTranspose
  have hZn : ‖pauliZ‖ ≤ 1 := norm_pauli_le pauliZ_mul_self pauliZ_conjTranspose
  have uX := fun θ => rot_mem_unitaryGroup pauliX pauliX_mul_self pauliX_conjTranspose θ
  have uZ := fun θ => rot_mem_unitaryGroup pauliZ pauliZ_mul_self pauliZ_conjTranspose θ
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [rotSet, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    exacts [rot_pauliX_mem _, rot_pauliX_mem _, rot_pauliZ_mem _, rot_pauliZ_mem _]
  · intro g hg
    simp only [rotSet, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      simp [rotSet, rot_conjTranspose _ pauliX_conjTranspose,
        rot_conjTranspose _ pauliZ_conjTranspose]
  · intro U hU ε hε
    obtain ⟨α, β, γ, rfl⟩ := euler hU
    obtain ⟨kα, hkα⟩ := exists_intSeq_near hZn α (ε / 3) (by linarith)
    obtain ⟨kβ, hkβ⟩ := exists_intSeq_near hXn β (ε / 3) (by linarith)
    obtain ⟨kγ, hkγ⟩ := exists_intSeq_near hZn γ (ε / 3) (by linarith)
    refine ⟨intSeq pauliZ kα ++ intSeq pauliX kβ ++ intSeq pauliZ kγ, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      exacts [intSeq_isSeq_Z kα g hg, intSeq_isSeq_X kβ g hg, intSeq_isSeq_Z kγ g hg]
    · rw [opDist, seqOp_append, seqOp_append, seqOp_intSeq _ pauliZ_mul_self,
        seqOp_intSeq _ pauliX_mul_self, seqOp_intSeq _ pauliZ_mul_self]
      calc _ ≤ ‖rot pauliZ α - rot pauliZ kα‖ + ‖rot pauliX β - rot pauliX kβ‖ +
              ‖rot pauliZ γ - rot pauliZ kγ‖ :=
            norm_mul3_sub_le (uZ _) (uX _) (uZ _) (uZ _) (uX _) (uZ _)
        _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
        _ = ε := by ring

/-! ## 5. Sequences as one-qubit CIRCUIT circuits (`d = 2`) -/

/-- The gates of `𝒢` as a CIRCUIT alphabet of one-qubit symbols. -/
def SKGate (𝒢 : Finset (Mat 2)) : ℕ → Type
  | 1 => 𝒢
  | _ => PEmpty

/-- A gate of `𝒢` as a one-qubit symbol. -/
def toGate (𝒢 : Finset (Mat 2)) (g : 𝒢) : SKGate 𝒢 1 := g

/-- A one-qubit symbol as a gate of `𝒢`. -/
def ofGate (𝒢 : Finset (Mat 2)) (g : SKGate 𝒢 1) : 𝒢 := g

/-- Each symbol's matrix, through CIRCUIT's `op1`. -/
def skInterp (𝒢 : Finset (Mat 2)) : ∀ k, SKGate 𝒢 k → CIRCUIT.Op k
  | 0, g => PEmpty.elim g
  | 1, g => CIRCUIT.op1 (ofGate 𝒢 g).1
  | _ + 2, g => PEmpty.elim g

/-- Each symbol's adjoint symbol, for `𝒢` closed under `g ↦ g†`. -/
def skAdj (𝒢 : Finset (Mat 2)) (h : ∀ g ∈ 𝒢, gᴴ ∈ 𝒢) : ∀ k, SKGate 𝒢 k → SKGate 𝒢 k
  | 0, g => g
  | 1, g => toGate 𝒢 ⟨(ofGate 𝒢 g).1ᴴ, h _ (ofGate 𝒢 g).2⟩
  | _ + 2, g => g

/-- The instruction "gate `g` on wire `0`". -/
def gateInstr (𝒢 : Finset (Mat 2)) (g : 𝒢) : CIRCUIT.Instr (SKGate 𝒢) 1 :=
  CIRCUIT.Instr.mk (arity := 1) (toGate 𝒢 g) (Function.Embedding.refl (Fin 1))

/-- The sequence `[g₁, …, g_m]` as a circuit on wire `0`, in time order `g_m, …, g₁`. -/
def toCircuit (𝒢 : Finset (Mat 2)) (S : List 𝒢) : CIRCUIT.Circuit (SKGate 𝒢) 1 :=
  S.reverse.map (gateInstr 𝒢)

theorem op1_mul (A B : Mat 2) : CIRCUIT.op1 (A * B) = CIRCUIT.op1 A * CIRCUIT.op1 B := by
  ext x z
  simp only [CIRCUIT.op1, of_apply, mul_apply]
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun y => rfl)).symm

theorem op1_one : CIRCUIT.op1 (1 : Mat 2) = 1 := by
  ext x z
  simp only [CIRCUIT.op1, of_apply, one_apply]
  by_cases h : x = z
  · simp [h]
  · have : x 0 ≠ z 0 := fun h0 => h (funext fun i => by fin_cases i; exact h0)
    simp [h, this]

theorem op1_conjTranspose (A : Mat 2) : CIRCUIT.op1 Aᴴ = (CIRCUIT.op1 A)ᴴ := by
  ext x z
  simp [CIRCUIT.op1]

theorem eval_gateInstr (𝒢 : Finset (Mat 2)) (g : 𝒢) :
    CIRCUIT.Instr.eval (skInterp 𝒢) (gateInstr 𝒢 g) = CIRCUIT.op1 g.1 :=
  CIRCUIT.embed_refl _

theorem eval_toCircuit (𝒢 : Finset (Mat 2)) (S : List 𝒢) :
    CIRCUIT.Circuit.eval (skInterp 𝒢) (toCircuit 𝒢 S) =
      CIRCUIT.op1 (seqOp (S.map Subtype.val)) := by
  induction S with
  | nil =>
    show (1 : CIRCUIT.Op 1) = CIRCUIT.op1 (seqOp ([] : List (Mat 2)))
    rw [seqOp_nil, op1_one]
  | cons g S ih =>
    have h : toCircuit 𝒢 (g :: S) = toCircuit 𝒢 S ++ [gateInstr 𝒢 g] := by
      rw [toCircuit, toCircuit, List.reverse_cons, List.map_append]
      rfl
    rw [h, CIRCUIT.Circuit.eval_append, ih]
    show (1 * CIRCUIT.Instr.eval (skInterp 𝒢) (gateInstr 𝒢 g)) * _ = _
    rw [one_mul, eval_gateInstr]
    simp only [List.map_cons, seqOp, List.prod_cons, op1_mul]

/-- **The bridge:** for `d = 2`, the sequence `[g₁, …, g_m]` from `𝒢` and the CIRCUIT circuit
`toCircuit 𝒢 S` have the same operator (up to CIRCUIT's `op1` relabelling of `Fin 2` as one qubit)
and the same gate count, and CIRCUIT's inverse circuit (reversed adjoint gates) has the operator
of `seqInv`. -/
theorem circuit_bridge (𝒢 : Finset (Mat 2)) (h : ∀ g ∈ 𝒢, gᴴ ∈ 𝒢) (S : List 𝒢) :
    CIRCUIT.Circuit.eval (skInterp 𝒢) (toCircuit 𝒢 S) =
        CIRCUIT.op1 (seqOp (S.map Subtype.val)) ∧
      CIRCUIT.Circuit.size (toCircuit 𝒢 S) = S.length ∧
      CIRCUIT.Circuit.eval (skInterp 𝒢) (CIRCUIT.Circuit.inverse (skAdj 𝒢 h) (toCircuit 𝒢 S)) =
        CIRCUIT.op1 (seqOp (seqInv (S.map Subtype.val))) := by
  refine ⟨eval_toCircuit 𝒢 S, ?_, ?_⟩
  · rw [CIRCUIT.Circuit.size, toCircuit, List.length_map, List.length_reverse]
  · rw [CIRCUIT.Circuit.eval_inverse _ (skAdj 𝒢 h), eval_toCircuit, seqOp_seqInv,
      op1_conjTranspose]
    intro k g
    match k, g with
    | 0, g => exact PEmpty.elim g
    | 1, g => exact op1_conjTranspose _
    | _ + 2, g => exact PEmpty.elim g

end

end QCertBench.SK.Sanity
