import QCertBench.APPROXREFL.Copies
import QCertBench.APPROXREFL.Spectral

/-!
# APPROXREFL: MNRS Theorem 6, properties 2 and 3

`C` is the operator of the `k` copies, `F` that of the flip. `R(P) = C†FC` and `R(P) + I = C†(F + I)C`
with `F + I = 2(|0⟩⟨0| ⊗ I)` (`eval_add_one`), so `‖(R(P) + I)|0⟩|ψ⟩‖ = 2‖(|0⟩⟨0| ⊗ I)C|0⟩|ψ⟩‖`.
* Property 2: `|π⟩` is fixed by the box (`W(P)|π⟩ = |π⟩`), so each copy leaves `|0^s⟩|π⟩` unchanged
  (item QPE's exact case at `φ = 0`), and so do `C`, `F` and `C†`.
* Property 3 (MNRS p. 10): `ψ = ∑_z u_z`, pairwise orthogonal eigenvectors with `z = e^{2πiφ}`,
  `Δ(P)/2π ≤ φ ≤ 1 − Δ(P)/2π` (`walk_decomp`). Each copy gives the outcome `0` the amplitude
  `amp s φ 0`, of modulus at most `1/2` when `2^s Δ(P) ≥ 2π` (`norm_amp_zero_le`, item QPE's (C3)),
  so the all-zero part of `C|0⟩|u_z⟩` is `c_z|0⟩|u_z⟩` with `|c_z| ≤ 2^{−k}`, and the all-zero part
  of `C|0⟩|ψ⟩` has norm at most `2^{−k}‖ψ‖` (orthogonality).
-/

namespace QCertBench.APPROXREFL

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.SZEGEDYSPEC (walkA walkB spanOf phaseGap)
open QCertBench.BACKTRACK (encode IsReflBox)
open scoped InnerProductSpace

noncomputable section

variable {k s q : ℕ}

/-! ## The structure of `R(P)` -/

/-- `R(P) + I = C†(F + I)C`. -/
theorem eval_add_one (U : Op q) (hU : U ∈ unitaryGroup (Qubits q) ℂ) :
    Program.eval (fun _ => U) (approxRefl k s q) + 1 =
      (Program.eval (fun _ => U) (estimates k s q))ᴴ *
        ((2 : ℂ) • embed (Fin.castAddEmb q) (proj (0 : Qubits (k * s)))) *
        Program.eval (fun _ => U) (estimates k s q) := by
  set C := Program.eval (fun _ => U) (estimates k s q)
  have hC := eval_mem_unitaryGroup U hU (estimates k s q)
  have hCC : Cᴴ * C = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hC
  have hR : Program.eval (fun _ => U) (approxRefl k s q) =
      Cᴴ * Program.eval (fun _ => U) (flip k s q) * C := by
    rw [approxRefl, Program.eval, Circuit.eval_append, Circuit.eval_append, ← Program.eval,
      ← Program.eval, ← Program.eval, eval_dagger, mul_assoc]
  rw [hR, ← eval_flip_add_one U k s, mul_add, add_mul, mul_one, hCC]

/-- `|0⟩⟨0| ⊗ I` on `|χ⟩|ψ⟩` keeps `χ(0)|0⟩|ψ⟩`. -/
lemma act_proj_zero_tensor (χ : State (k * s)) (ψ : State q) :
    act (embed (Fin.castAddEmb q) (proj (0 : Qubits (k * s)))) (tensor χ ψ) =
      χ 0 • tensor (ket 0) ψ := by
  have h := QPE.measProj_tensor χ ψ 0
  rw [measProj_eq] at h
  rw [h, tensor_smul_left]

lemma norm_two_smul_act (U : Op q) (hU : U ∈ unitaryGroup (Qubits q) ℂ) (Φ : State (k * s + q)) :
    ‖act (Program.eval (fun _ => U) (approxRefl k s q) + 1) Φ‖ =
      2 * ‖act (embed (Fin.castAddEmb q) (proj (0 : Qubits (k * s))))
        (act (Program.eval (fun _ => U) (estimates k s q)) Φ)‖ := by
  rw [eval_add_one U hU, act_mul, act_mul]
  have hC := eval_mem_unitaryGroup U hU (estimates k s q)
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    AA.norm_act_unitary (Unitary.star_mem hC |> fun h => by rwa [star_eq_conjTranspose] at h),
    act_smul, ContinuousLinearMap.smul_apply, norm_smul]
  norm_num

/-! ## Property 2 -/

theorem property2 {X : Type} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ} {π : X → ℝ}
    (h : ChainHyps P π) {enc : X × X ↪ Qubits q} {U : Op q}
    (hU : IsReflBox (SZEGEDYDETECT.mu P) enc U) :
    act (Program.eval (fun _ => U) (approxRefl k s q))
        (tensor (ket 0) (encode enc (statState P π))) =
      tensor (ket 0) (encode enc (statState P π)) := by
  set ψ := encode enc (statState P π)
  have hfix : act U ψ = ψ := by
    rw [hU.2, mu_statState h]
  -- one copy leaves `|0⟩|π⟩` unchanged (QPE's exact case at `φ = 0`)
  have hcopy : act (Program.eval (fun _ => U) (phaseEst s q)) (tensor (ket 0) ψ) =
      tensor (ket 0) ψ := by
    rw [eval_phaseEst]
    have hset : QPE.Setup s q U (fun j : Fin s => controlled (U ^ 2 ^ (j : ℕ))) ψ 0 :=
      ⟨hU.1, fun _ => rfl, by simpa using hfix, le_rfl, by norm_num⟩
    exact (QPE.exactCase s q U _ ψ 0 hset 0 (by simp [CIRCUIT.toNat])).1
  have hC : act (Program.eval (fun _ => U) (estimates k s q)) (tensor (ket 0) ψ) =
      tensor (ket 0) ψ := by
    rw [act_estimates U hcopy, omegaT_ket_zero]
  have h2 : act (Program.eval (fun _ => U) (approxRefl k s q) + 1) (tensor (ket 0) ψ) =
      (2 : ℂ) • tensor (ket 0) ψ := by
    rw [eval_add_one U hU.1, act_mul, act_mul, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, hC, act_smul, ContinuousLinearMap.smul_apply,
      act_proj_zero_tensor, ket_apply, if_pos rfl, one_smul, map_smul]
    have hC' : act (Program.eval (fun _ => U) (estimates k s q))ᴴ (tensor (ket 0) ψ) =
        tensor (ket 0) ψ := by
      conv_lhs => rw [← hC]
      rw [← ContinuousLinearMap.mul_apply, ← act_mul, ← star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.1 (eval_mem_unitaryGroup U hU.1 (estimates k s q)), act_one]
      rfl
    rw [hC']
  rw [act_add, act_one, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at h2
  rw [two_smul] at h2
  exact add_right_cancel h2

/-! ## Property 3 -/

/-- Item QPE's (C3) at the outcome `0`: for `φ` at circular distance at least `Δ/2π` from `0`
and `2^s Δ ≥ 2π`, `|amp s φ 0| ≤ 1/2`. -/
lemma norm_amp_zero_le {Δ φ : ℝ} (hΔ : 0 < Δ) (hs : 2 * Real.pi ≤ 2 ^ s * Δ)
    (h0 : Δ / (2 * Real.pi) ≤ φ) (h1 : φ ≤ 1 - Δ / (2 * Real.pi)) :
    ‖QPE.amp s φ 0‖ ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  have hd : 0 < Δ / (2 * Real.pi) := by positivity
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hkey : 1 ≤ 2 ^ s * (Δ / (2 * Real.pi)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  rw [QPE.amp_eq_geo]
  simp only [Nat.cast_zero, zero_div, sub_zero]
  -- reduce to a point `v` with `Δ/2π ≤ |v| ≤ 1/2`
  obtain ⟨v, hv, hvlo, hvhi⟩ : ∃ v : ℝ, QPE.geo s φ = QPE.geo s v ∧
      Δ / (2 * Real.pi) ≤ |v| ∧ |v| ≤ 1 / 2 := by
    by_cases hφ : φ ≤ 1 / 2
    · refine ⟨φ, rfl, ?_, ?_⟩ <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    · refine ⟨φ - 1, ?_, ?_, ?_⟩
      · have := QPE.geo_add_int s (φ - 1) 1
        rw [Int.cast_one, sub_add_cancel] at this
        exact this
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  have hv0 : v ≠ 0 := fun h => by rw [h, abs_zero] at hvlo; linarith
  rw [hv]
  refine (QPE.norm_geo_le hv0 hvhi).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hvlo h2s.le]

/-- `‖∑ c_i x_i‖² = ∑ |c_i|²‖x_i‖²` for pairwise orthogonal `x_i`. -/
lemma norm_sq_sum_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    [DecidableEq ι] (S : Finset ι) (x : ι → E) (c : ι → ℂ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i ∈ S, c i • x i‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 * ‖x i‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hin : ⟪c a • x a, ∑ i ∈ S, c i • x i⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [inner_smul_left, inner_smul_right,
        h a (Finset.mem_insert_self a S) j (Finset.mem_insert_of_mem hj)
          (fun e => ha (e ▸ hj)), mul_zero, mul_zero]
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hin
    rw [← sq, ← sq, ← sq] at hp
    rw [hp, norm_smul, mul_pow,
      ih fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)]

variable {X : Type} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ} {π : X → ℝ}

/-- **One eigenvector**: the all-zero part of `C|0⟩|u⟩` is `c|0⟩|u⟩` with `|c| ≤ 2^{−k}`. -/
lemma component (h : ChainHyps P π) (hs : 2 * Real.pi ≤ 2 ^ s * phaseGap P)
    {enc : X × X ↪ Qubits q} {U : Op q} (hU : IsReflBox (SZEGEDYDETECT.mu P) enc U)
    {u : EuclideanSpace ℂ (X × X)} {z : ℂ} (hu : SZEGEDYDETECT.mu P u = z • u)
    (hz : u ≠ 0 → ∃ θ ∈ Set.Icc (phaseGap P) (2 * Real.pi - phaseGap P),
      z = Complex.exp ((θ : ℂ) * Complex.I)) :
    ∃ c : ℂ, ‖c‖ ≤ (1 / 2) ^ k ∧
      act (embed (Fin.castAddEmb q) (proj (0 : Qubits (k * s))))
          (act (Program.eval (fun _ => U) (estimates k s q)) (tensor (ket 0) (encode enc u))) =
        c • tensor (ket 0) (encode enc u) := by
  by_cases hu0 : u = 0
  · refine ⟨0, by rw [norm_zero]; positivity, ?_⟩
    have he : encode enc u = 0 := by
      rw [hu0]
      exact map_zero (BACKTRACK.encodeL enc)
    rw [he, show tensor (ket (0 : Qubits (k * s))) (0 : State q) = 0 by ext; simp [tensor_apply],
      map_zero, map_zero, zero_smul]
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hzθ⟩ := hz hu0
  have hΔ := (phaseGap_pos_le h).1
  have hpi := Real.pi_pos
  set φ := θ / (2 * Real.pi) with hφ
  have hlo : phaseGap P / (2 * Real.pi) ≤ φ := div_le_div_of_nonneg_right hθ0 (by positivity)
  have hhi : φ ≤ 1 - phaseGap P / (2 * Real.pi) := by
    rw [hφ, le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
    linarith
  have hd : 0 < phaseGap P / (2 * Real.pi) := by positivity
  have hφpos : 0 ≤ φ := by linarith
  have hφ1 : φ < 1 := by linarith
  have hzφ : z = Complex.exp (2 * Real.pi * Complex.I * φ) := by
    rw [hzθ, hφ]
    congr 1
    push_cast
    field_simp
  have heig : act U (encode enc u) = Complex.exp (2 * Real.pi * Complex.I * φ) • encode enc u := by
    rw [hU.2, hu, BACKTRACK.encode_smul, hzφ]
  have hcopy := act_phaseEst U s hU.1 heig hφpos hφ1
  refine ⟨QPE.amp s φ 0 ^ k, ?_, ?_⟩
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_amp_zero_le hΔ hs hlo hhi) k
  · have ht : CIRCUIT.toNat (0 : Qubits s) = 0 := by simp [CIRCUIT.toNat]
    rw [act_estimates U hcopy, act_proj_zero_tensor, omegaT_univ_zero, QPE.sum_smul_ket_apply, ht]

/-- **Property 3**: `‖(R(P) + I)|0^{ks}⟩|ψ⟩‖ ≤ 2^{1−k}‖ψ‖` for `ψ ∈ A + B` orthogonal to `|π⟩`. -/
theorem property3 (h : ChainHyps P π) (hs : 2 * Real.pi ≤ 2 ^ s * phaseGap P)
    {enc : X × X ↪ Qubits q} {U : Op q} (hU : IsReflBox (SZEGEDYDETECT.mu P) enc U)
    {v : EuclideanSpace ℂ (X × X)} (hv : v ∈ spanOf (walkA P) ⊔ spanOf (walkB P))
    (hvπ : ⟪statState P π, v⟫_ℂ = 0) :
    ‖act (Program.eval (fun _ => U) (approxRefl k s q) + 1) (tensor (ket 0) (encode enc v))‖ ≤
      2 / 2 ^ k * ‖v‖ := by
  classical
  obtain ⟨S, u, hvS, hu, horth, hang⟩ := walk_decomp h hv hvπ
  have hcomp : ∀ z ∈ S, ∃ c : ℂ, ‖c‖ ≤ (1 / 2) ^ k ∧
      act (embed (Fin.castAddEmb q) (proj (0 : Qubits (k * s))))
          (act (Program.eval (fun _ => U) (estimates k s q))
            (tensor (ket 0) (encode enc (u z)))) =
        c • tensor (ket 0) (encode enc (u z)) :=
    fun z hz => component h hs hU (hu z) (hang z hz)
  choose! c hc hcact using hcomp
  set Y := ∑ z ∈ S, c z • encode enc (u z) with hY
  have henc : encode enc v = ∑ z ∈ S, encode enc (u z) := by
    rw [hvS]
    exact map_sum (BACKTRACK.encodeL enc) u S
  have hsum : act (embed (Fin.castAddEmb q) (proj (0 : Qubits (k * s))))
      (act (Program.eval (fun _ => U) (estimates k s q)) (tensor (ket 0) (encode enc v))) =
      tensor (ket 0) Y := by
    have h1 : tensor (ket (0 : Qubits (k * s))) (encode enc v) =
        ∑ z ∈ S, tensor (ket 0) (encode enc (u z)) := by
      rw [henc]
      have := QPE.tensor_sum_smul_right S (ket (0 : Qubits (k * s))) (fun _ => 1)
        (fun z => encode enc (u z))
      simpa using this
    rw [h1, map_sum, map_sum, Finset.sum_congr rfl hcact, hY, QPE.tensor_sum_smul_right]
  have horth' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪encode enc (u i), encode enc (u j)⟫_ℂ = 0 :=
    fun i hi j hj hij => by rw [BACKTRACK.inner_encode]; exact horth i hi j hj hij
  have hnu : ∀ z, ‖encode enc (u z)‖ = ‖u z‖ := fun z => (BACKTRACK.encodeL enc).norm_map (u z)
  have hY2 : ‖Y‖ ^ 2 ≤ ((1 / 2) ^ k * ‖v‖) ^ 2 := by
    rw [hY, norm_sq_sum_smul S _ c horth']
    have hv2 : ‖v‖ ^ 2 = ∑ z ∈ S, ‖u z‖ ^ 2 := by
      have := norm_sq_sum_smul S u (fun _ => (1 : ℂ)) horth
      simp only [one_smul, norm_one, one_pow, one_mul] at this
      rw [hvS, this]
    rw [mul_pow, hv2, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [hnu]
    have hcz := hc z hz
    have := pow_le_pow_left₀ (norm_nonneg (c z)) hcz 2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hYle : ‖Y‖ ≤ (1 / 2) ^ k * ‖v‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hY2
  rw [norm_two_smul_act U hU.1, hsum, norm_tensor, norm_ket, one_mul]
  calc 2 * ‖Y‖ ≤ 2 * ((1 / 2) ^ k * ‖v‖) := by linarith
    _ = 2 / 2 ^ k * ‖v‖ := by rw [_root_.one_div_pow]; ring

end

end QCertBench.APPROXREFL
