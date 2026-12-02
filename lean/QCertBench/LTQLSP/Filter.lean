import QCertBench.LTQLSP.Compile
import QCertBench.LTQLSP.AQC
import QCertBench.LCUEXACT.Basic
import QCertBench.OAA2D.Basic

/-!
# LTQLSP: the filtering stage of §4.3 (`FilterStage`)

The program is item `EIGFILTER`'s Theorem 3 circuit for `H = H₁`, `U_H = U_{H₁}` (`h1Prog`), `λ = 0`, `Δ = 1/κ`
(`H1Spectral`) and precision `ε' = γε/2`, compiled by `fsym`. Its block `W` is within `ε'` of the projection
`P₀ = |0, x⟩⟨0, x| + |1, b⟩⟨1, b|` onto the null space of `H₁` (`act_bandProjection_eq`). Measuring the
`k` ancillas and the first system qubit in `0` leaves `w = (⟨0|⊗I)W|x̃₀⟩ = γ₀|x⟩ + e`, `‖e‖ ≤ ε'`
(`measProj_flag`), so the probability is `‖w‖² ≥ (γ − ε')² ≥ γ²/4` and the fidelity is
`|⟨x|w⟩|/‖w‖ ≥ (|γ₀| − ε')/(|γ₀| + ε') ≥ 1 − 2ε'/γ = 1 − ε`.
-/

namespace QCertBench.LTQLSP

open Matrix Set QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC QCertBench.StatePrep
open QCertBench.QLSP (IsQLSPMatrix solState)
open QCertBench.ADIABATIC (realSpectrum bandProjection)
open QCertBench.DENSITY (kron ketbra kron_apply)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {m n : ℕ}

/-! ### The measurement -/

theorem down_apply {μ N : ℕ} (φ : State (μ + N)) (y : Qubits N) : OAA2D.down φ y = φ (Fin.append 0 y) := by
  rw [OAA2D.down, QUBITIZATION.mv_apply]
  simp only [zeroIn_conjTranspose_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

theorem append_comp_flagWires {k : ℕ} (t : Qubits k) (c : Qubits 1) (y : Qubits n) :
    Fin.append t (Fin.append c y) ∘ flagWires k n = Fin.append t c := by
  refine (eq_append_iff _ t c).2 ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have e : flagWires k n (Fin.castAdd 1 i) = Fin.castAdd (1 + n) i := Fin.ext rfl
    simp only [Function.comp_apply, e, Fin.append_left]
  · have e : flagWires k n (Fin.natAdd k j) = Fin.natAdd k (Fin.castAdd n j) := Fin.ext rfl
    simp only [Function.comp_apply, e, Fin.append_right, Fin.append_left]

theorem top_apply (ψ : State (1 + n)) (y : Qubits n) : top ψ y = ψ (Fin.append 0 y) :=
  rfl

/-- Outcome `0` on the `k` ancillas and the first system qubit leaves `|0^k⟩|0⟩ ⊗ top((⟨0^k| ⊗ I)φ)`. -/
theorem measProj_flag {k : ℕ} (φ : State (k + (1 + n))) :
    measProj (flagWires k n) 0 φ = tensor (ket 0) (tensor (ket 0) (top (OAA2D.down φ))) := by
  refine LCUEXACT.state_ext_append fun t z => ?_
  obtain ⟨c, y, rfl⟩ : ∃ c y, z = Fin.append c y := ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
  rw [measProj_apply, append_comp_flagWires, LCUEXACT.tensor_append, LCUEXACT.tensor_append, top_apply,
    down_apply, BEPROD.zero_eq_append' (a := k) (b := 1)]
  by_cases ht : t = 0 <;> by_cases hc : c = 0
  · subst ht hc
    simp [ket_apply]
  · simp [ket_apply, DENSITY.append_inj, hc]
  · simp [ket_apply, DENSITY.append_inj, ht]
  · simp [ket_apply, DENSITY.append_inj, ht]

/-! ### `top` is linear and contracting -/

theorem top_add (φ χ : State (1 + n)) : top (φ + χ) = top φ + top χ := by
  ext y
  simp [top]

theorem top_smul (c : ℂ) (φ : State (1 + n)) : top (c • φ) = c • top φ := by
  ext y
  simp [top]

theorem top_tensor0 (u : State n) : top (tensor (ket (0 : Qubits 1)) u) = u := by
  have h := top_eq u 0
  rwa [tensor_zero_right, add_zero] at h

theorem top_tensor1 (v : State n) : top (tensor (ket (1 : Qubits 1)) v) = 0 := by
  have h := top_eq 0 v
  rwa [tensor_zero_right, zero_add] at h

theorem norm_top_le (φ : State (1 + n)) : ‖top φ‖ ≤ ‖φ‖ := by
  have h := norm_parts_sq (top φ) (bot φ)
  rw [← decomp φ] at h
  nlinarith [norm_nonneg (top φ), norm_nonneg φ, sq_nonneg ‖bot φ‖]

/-! ### Real-number steps -/

theorem fidelity_bound {g e γ : ℝ} (hγ : 0 < γ) (hg : γ ≤ g) (he : 0 ≤ e) :
    1 - 2 * e / γ ≤ (g - e) / (g + e) := by
  have hg0 : 0 < g := lt_of_lt_of_le hγ hg
  have h1 : (g - e) / (g + e) = 1 - 2 * e / (g + e) := by
    field_simp
    ring
  have h2 : 2 * e / (g + e) ≤ 2 * e / γ := div_le_div_of_nonneg_left (by linarith) hγ (by linarith)
  linarith

/-- **`FilterStage`**, with `K = max(5K₀, 1)` for item `EIGFILTER`'s constant `K₀`. -/
theorem filterStage : FilterStage := by
  obtain ⟨K₀, hK₀⟩ := EIGFILTER.theorem3
  refine ⟨max (5 * K₀) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro m n α κ γ ε hα hκ hγ hγ1 hε hε1
  set ε' := γ * ε / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'γ : ε' ≤ γ / 2 := by rw [hε']; nlinarith
  have hε'h : ε' ≤ 1 / 2 := by linarith
  have hΔ : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨C, hCq, -, hC⟩ := hK₀ (m + 2) (1 + n) α 0 κ⁻¹ ε' hα hΔ hε'0 hε'h
  refine ⟨1 + (1 + (m + 2)), by omega, EIGFILTER.subst (fsym m n) C, ?_, ?_⟩
  · rw [queries_subst_fsym]
    have hlog : 0 ≤ Real.log (2 / (γ * ε)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith)
    have e1 : α / κ⁻¹ * Real.log (1 / ε') = α * κ * Real.log (2 / (γ * ε)) := by
      rw [div_inv_eq_mul, hε', one_div_div]
    have hq : (EIGFILTER.queries C : ℝ) ≤ K₀ * (α * κ) * Real.log (2 / (γ * ε)) := by
      calc (EIGFILTER.queries C : ℝ) ≤ K₀ * (α / κ⁻¹) * Real.log (1 / ε') := hCq
        _ = K₀ * (α * κ) * Real.log (2 / (γ * ε)) := by rw [mul_assoc, e1, ← mul_assoc]
    have hnn : 0 ≤ α * κ * Real.log (2 / (γ * ε)) := mul_nonneg (by positivity) hlog
    push_cast
    calc 5 * (EIGFILTER.queries C : ℝ) ≤ 5 * (K₀ * (α * κ) * Real.log (2 / (γ * ε))) := by linarith
      _ = 5 * K₀ * (α * κ * Real.log (2 / (γ * ε))) := by ring
      _ ≤ max (5 * K₀) 1 * (α * κ * Real.log (2 / (γ * ε))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
      _ = max (5 * K₀) 1 * (α * κ) * Real.log (2 / (γ * ε)) := by ring
  · intro A UA b OB hA hb hUA hOB x0 hx0 hγ0
    set U1 := Program.eval (boxes UA OB) (h1Prog m n) with hU1
    have hBE := h1Prog_isBlockEncoding (OB := OB) hUA hb hOB
    obtain ⟨hH, hker, -, hgap⟩ := h1Spectral n κ A b hA hb
    have he2 : act (H1 A b) (tensor (ket 1) b) = 0 := by
      have hmem : tensor (ket 1) b ∈
          LinearMap.ker (act (H1 A b) : State (1 + n) →ₗ[ℂ] State (1 + n)) := by
        rw [hker]
        exact Submodule.subset_span (by simp)
      exact hmem
    have h0 : (0 : ℝ) ∈ realSpectrum (H1 A b) :=
      zero_mem_realSpectrum (tensor01_ne_zero (b_ne_zero hb) 1) he2
    have hF := hC (H1 A b) U1 hH hBE h0 (fun μ hμ hμ0 => by rw [sub_zero]; exact hgap μ hμ hμ0)
    have hW : Program.eval (boxes UA OB) (EIGFILTER.subst (fsym m n) C) =
        Circuit.eval (EIGFILTER.Sym.mat U1) C := by
      show Circuit.eval (interp (boxes UA OB)) (EIGFILTER.subst (fsym m n) C) = _
      rw [EIGFILTER.eval_subst]
      exact congrArg (fun I => Circuit.eval I C) (eval_fsym hOB)
    set W := Program.eval (boxes UA OB) (EIGFILTER.subst (fsym m n) C) with hWdef
    obtain ⟨-, -, -, hFn⟩ := hF
    rw [← hW, Complex.ofReal_one, one_smul] at hFn
    set x := solState A b with hxdef
    have hx1 : ‖x‖ = 1 := QLSP.targetUnit n A b (QLSP.invertible n κ A hA) (b_ne_zero hb)
    have hn1 : ‖tensor (ket (0 : Qubits 1)) x‖ = 1 := by rw [norm_tensor, norm_ket, hx1, one_mul]
    have hn2 : ‖tensor (ket (1 : Qubits 1)) b‖ = 1 := by rw [norm_tensor, norm_ket, hb, one_mul]
    have hP0 := act_bandProjection_eq (lo := 0) (hi := 0) ⟨le_rfl, le_rfl⟩
      (fun μ _ hμ => le_antisymm hμ.2 hμ.1) hker hn1 hn2 (inner_tensor01 _ _)
    set γ0 := ⟪tensor (ket (0 : Qubits 1)) x, x0⟫_ℂ with hγ0def
    set err := act (block W - EIGFILTER.eigProj (H1 A b) 0) x0 with herrdef
    have herr : ‖err‖ ≤ ε' := by
      calc ‖err‖ ≤ ‖block W - EIGFILTER.eigProj (H1 A b) 0‖ * ‖x0‖ := ADIABATIC.norm_op_apply_le _ _
        _ ≤ ε' := by rw [hx0, mul_one, norm_sub_rev]; exact hFn
    have hv : OAA2D.down (act W (tensor (ket 0) x0)) =
        γ0 • tensor (ket (0 : Qubits 1)) x + ⟪tensor (ket (1 : Qubits 1)) b, x0⟫_ℂ • tensor (ket 1) b +
          err := by
      have hsplit : act (block W) x0 = act (EIGFILTER.eigProj (H1 A b) 0) x0 + err := by
        rw [herrdef]
        change _ = _ + Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits (1 + n))
          (block W - EIGFILTER.eigProj (H1 A b) 0) x0
        rw [map_sub, _root_.sub_apply]
        change _ = act _ x0 + (act (block W) x0 - act _ x0)
        abel
      rw [← OAA2D.act_block, hsplit, EIGFILTER.eigProj, hP0]
    set w := top (OAA2D.down (act W (tensor (ket 0) x0))) with hwdef
    have hw : w = γ0 • x + top err := by
      rw [hwdef, hv, top_add, top_add, top_smul, top_smul, top_tensor0, top_tensor1, smul_zero, add_zero]
    have he' : ‖top err‖ ≤ ε' := (norm_top_le err).trans herr
    have hγ0' : γ ≤ ‖γ0‖ := hγ0
    have hwup : ‖w‖ ≤ ‖γ0‖ + ε' := by
      rw [hw]
      calc ‖γ0 • x + top err‖ ≤ ‖γ0 • x‖ + ‖top err‖ := norm_add_le _ _
        _ ≤ ‖γ0‖ + ε' := by rw [norm_smul, hx1, mul_one]; linarith
    have hwlow : ‖γ0‖ - ε' ≤ ‖w‖ := by
      have h := norm_sub_le w (top err)
      rw [hw, add_sub_cancel_right, norm_smul, hx1, mul_one] at h
      rw [hw]
      linarith
    have hwpos : 0 < ‖w‖ := by linarith
    have hmeas : measProj (flagWires (1 + (1 + (m + 2))) n) 0 (act W (tensor (ket 0) x0)) =
        tensor (ket 0) (tensor (ket 0) w) := measProj_flag _
    have hnw : ‖tensor (ket (0 : Qubits (1 + (1 + (m + 2))))) (tensor (ket (0 : Qubits 1)) w)‖ = ‖w‖ := by
      rw [norm_tensor, norm_tensor, norm_ket, norm_ket, one_mul, one_mul]
    have hinner : ⟪x, w⟫_ℂ = γ0 + ⟪x, top err⟫_ℂ := by
      rw [hw, inner_add_right, inner_smul_right, inner_self_one hx1, mul_one]
    refine ⟨?_, (‖w‖ : ℂ)⁻¹ • w, ?_, ?_, ?_⟩
    · show γ ^ 2 / 4 ≤ ‖measProj (flagWires (1 + (1 + (m + 2))) n) 0 (act W (tensor (ket 0) x0))‖ ^ 2
      rw [hmeas, hnw]
      nlinarith
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos,
        inv_mul_cancel₀ hwpos.ne']
    · show ((‖measProj (flagWires (1 + (1 + (m + 2))) n) 0 (act W (tensor (ket 0) x0))‖ : ℂ))⁻¹ •
          measProj (flagWires (1 + (1 + (m + 2))) n) 0 (act W (tensor (ket 0) x0)) = _
      rw [hmeas, hnw, ← tensor_smul_right, ← tensor_smul_right]
    · rw [inner_smul_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos,
        hinner]
      have hce : ‖⟪x, top err⟫_ℂ‖ ≤ ε' :=
        (norm_inner_le_norm x (top err)).trans (by rw [hx1, one_mul]; exact he')
      have hnum : ‖γ0‖ - ε' ≤ ‖γ0 + ⟪x, top err⟫_ℂ‖ := by
        have h := norm_sub_le (γ0 + ⟪x, top err⟫_ℂ) ⟪x, top err⟫_ℂ
        rw [add_sub_cancel_right] at h
        linarith
      have hfb := fidelity_bound hγ hγ0' hε'0.le
      have h2 : 2 * ε' / γ = ε := by
        rw [hε']
        field_simp
      calc 1 - ε = 1 - 2 * ε' / γ := by rw [h2]
        _ ≤ (‖γ0‖ - ε') / (‖γ0‖ + ε') := hfb
        _ ≤ (‖γ0‖ - ε') / ‖w‖ := div_le_div_of_nonneg_left (by linarith) hwpos hwup
        _ ≤ ‖w‖⁻¹ * ‖γ0 + ⟪x, top err⟫_ℂ‖ := by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left hnum (inv_nonneg.2 hwpos.le)

end

end QCertBench.LTQLSP
