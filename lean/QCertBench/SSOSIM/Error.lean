import QCertBench.SSOSIM.Counts
import QCertBench.SSOSIM.Bounds
import QCertBench.SSOLCU.Main
import QCertBench.ONEBITTELE.Basic
import QCertBench.BESPARSE.Basic
import QCertBench.DENSITY.Sanity
import QCertBench.TAYLORSIM.Main

/-!
# SSOSIM: the error of the gate-based algorithm (proof module)

Claim (1) of block `ssosim` (issue SSO-22 (b)–(c)), by the block's route:
* the select of SSOLCU's 32 unitaries is TAYLORSIM's `select(H)` for `H = ((d + 1)/16) ∑_l V_l = H̃'(s)` (block
  `ssolcu` (49)): `selV_eq`, `isSelectH`, `ham_eq`;
* a segment program's channel is TAYLORSIM's segment channel of TAYLORGATES's `segOpT` (`segChan_seg`);
* one averaged step is within `D(σ, ρ) + 28 r_j δ` of the random-time map of `H̃'(s^j)` (`step_bound`), using
  block `taylorgates` (3)–(4);
* the random-time map of `H̃' = H' ⊗ P` keeps `ρ ⊗ P` (block `ssolcu` (4), `randEvol_kron_P`), so the ideal states
  are SSOQLSP's states of algorithm 2 tensored with `P` (`ideal_eq`);
* the errors add over the steps (`28δR = ε/2`), and block `ssoqlsp` (1) at `ε/2` gives the rest (`error`).
-/

namespace QCertBench.SSOSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.DENSITY QCertBench.TRACEDIST
open QCertBench.SSOORACLE (Box size access sys selV Ubar IsValXor callCount)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-! ## The 32 unitaries as a select box -/

/-- The labels `Fin 32 ≃ Qubits 5` by the number a label encodes. -/
def labEquiv : Fin (2 ^ 5) ≃ Qubits 5 where
  toFun ℓ := BESPARSE.ofNat 5 ℓ
  invFun x := ⟨toNat x, toNat_lt x⟩
  left_inv ℓ := Fin.ext (BESPARSE.toNat_ofNat ℓ.isLt)
  right_inv x := BESPARSE.toNat_injective (BESPARSE.toNat_ofNat (toNat_lt x))

/-- SSOLCU's 32 unitaries `V_l(s)` as TAYLORSIM's family indexed by `Fin (2^5)`. -/
def Hs (Ux Uy : Op ((1 + n) + SSOLCU.L n)) (Ub : Op (1 + n)) (ℓ : Fin (2 ^ 5)) : Op (sys n) :=
  SSOLCU.unassoc (SSOLCU.Vterm Ux Uy Ub (labEquiv ℓ))

lemma selV_eq (Ux Uy : Op ((1 + n) + SSOLCU.L n)) (Ub : Op (1 + n)) :
    selV Ux Uy Ub = LCUEXACT.select 5 (Hs Ux Uy Ub) := by
  unfold selV LCUEXACT.select
  rw [← Matrix.coe_reindexLinearEquiv ℂ ℂ, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.coe_reindexLinearEquiv]
  have : LCUEXACT.selOp (Hs Ux Uy Ub) x = SSOLCU.unassoc (SSOLCU.Vterm Ux Uy Ub x) := by
    unfold LCUEXACT.selOp
    simp only [toNat_lt x, ↓reduceDIte]
    show SSOLCU.unassoc (SSOLCU.Vterm Ux Uy Ub (labEquiv ⟨toNat x, toNat_lt x⟩)) = _
    rw [show labEquiv ⟨toNat x, toNat_lt x⟩ = x from labEquiv.right_inv x]
  rw [this]
  rfl

lemma hs_mem {Ux Uy : Op ((1 + n) + SSOLCU.L n)} {Ub : Op (1 + n)} (hUx : SSOLCU.IsU Ux) (hUy : SSOLCU.IsU Uy)
    (hUb : SSOLCU.IsU Ub) (ℓ : Fin (2 ^ 5)) : Hs Ux Uy Ub ℓ ∈ unitaryGroup (Qubits (sys n)) ℂ :=
  SSOLCU.statement.2.2.2.2.2.2.2.1 n Ux Uy Ub hUx hUy hUb _

/-- **The select of the 32 unitaries is a `select(H)` box** (TAYLORSIM's `OracleForm`). -/
lemma isSelectH {Ux Uy : Op ((1 + n) + SSOLCU.L n)} {Ub : Op (1 + n)} (hUx : SSOLCU.IsU Ux)
    (hUy : SSOLCU.IsU Uy) (hUb : SSOLCU.IsU Ub) : TAYLORSIM.IsSelectH (Hs Ux Uy Ub) (selV Ux Uy Ub) := by
  rw [selV_eq]
  exact (TAYLORSIM.statement.1 5 (sys n) (2 ^ 5) (Hs Ux Uy Ub) (hs_mem hUx hUy hUb) le_rfl).1

/-- **`((d + 1)/16) ∑_ℓ V_ℓ = H̃'(s)`** (block `ssolcu` (49), for the family on `Fin 32`). -/
lemma ham_eq {d : ℕ} {Ux Uy : Op ((1 + n) + SSOLCU.L n)} {Ub : Op (1 + n)} {H : Op (sys n)}
    (h49 : H = ∑ l : Qubits 5, (((d + 1 : ℕ) : ℂ) / 16) • SSOLCU.unassoc (SSOLCU.Vterm Ux Uy Ub l)) :
    TAYLORSIM.ham (fun _ => weight d) (Hs Ux Uy Ub) = H := by
  rw [h49, TAYLORSIM.ham]
  refine Fintype.sum_equiv labEquiv _ _ fun ℓ => ?_
  rw [Hs]
  congr 1
  simp only [weight]
  push_cast
  ring

lemma isU_Ubar {Ub : Op n} (h : SSOLCU.IsU Ub) : SSOLCU.IsU (Ubar Ub) :=
  SSOLCU.kron_mem_unitaryGroup (gate_mat_mem_unitaryGroup_and_adjoint Gate.H).1 h

lemma act_Ubar {Ub : Op n} {b : State n} (h : act Ub (ket 0) = b) :
    act (Ubar Ub) (ket 0) = SSOHAM.bbar b := by
  have e : (ket (0 : Qubits (1 + n))) = tensor (ket (0 : Qubits 1)) (ket 0) := by
    rw [tensor_ket]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e, Ubar, LTQLSP.act_kron, h]
  show tensor (act Gate.H.mat (ket 0)) b = tensor ONEBITTELE.plus b
  rw [show (0 : Qubits 1) = ![0] from funext fun i => by fin_cases i; rfl, ONEBITTELE.hadamard_ket0]

/-! ## Segments and evolutions -/

/-- **The channel of a segment program** is TAYLORSIM's segment channel of TAYLORGATES's operator. -/
theorem segChan_seg {p wk : ℕ} {CS CSi : OProg n p ((1 + (5 + sys n)) + wk)} (O : ∀ i, Op (size n p i))
    {Osel : Op (5 + sys n)} (hCS : MCGATE.CleanImpl (interp O) CS (controlled Osel))
    (hCSi : MCGATE.CleanImpl (interp O) CSi (controlled Oselᴴ)) (K r : ℕ) (α t : ℝ) (σ : Op (sys n)) :
    segChan (Program.eval O (MCGATE.substW (repl CS CSi) (TAYLORGATES.segT 5 (sys n) K r α t))) σ =
      TAYLORSIM.segChannel (TAYLORGATES.segOpT 5 (sys n) K r α t Osel) σ :=
  segChan_eq (I' := interp (TAYLORSIM.boxes Osel)) (cleanImpl_seg O hCS hCSi _ (noPlain_segT K r α t))
    (TAYLORGATES.statement.2.2.1 K 5 (sys n) _ Osel).1 σ

lemma taylorsim_evol {N : ℕ} (H : Op N) (t : ℝ) : TAYLORSIM.evol H t = DUHAMEL.evol H t := by
  unfold TAYLORSIM.evol DUHAMEL.evol
  congr 1
  rw [smul_neg, ← Complex.coe_smul, smul_smul, neg_smul, mul_comm]

/-- **One averaged step against the random-time map** of `H` (`H = H̃'(s^j)`). -/
theorem step_bound {p d : ℕ} {κ ε : ℝ} (I : Impl n p) (hκ : 1 ≤ κ)
    (hε0 : 0 < ε) (O : ∀ i, Op (size n p i)) (j : ℕ) {Ux Uy : Op ((1 + n) + SSOLCU.L n)}
    (hUx : SSOLCU.IsU Ux) (hUy : SSOLCU.IsU Uy) (hUb : SSOLCU.IsU (O .ub))
    (hCS : MCGATE.CleanImpl (interp O) (I.CS j) (controlled (selV Ux Uy (Ubar (O .ub)))))
    (hCSi : MCGATE.CleanImpl (interp O) (I.CSi j) (controlled (selV Ux Uy (Ubar (O .ub)))ᴴ))
    {H : Op (sys n)} (hH : TAYLORSIM.ham (fun _ => weight d) (Hs Ux Uy (Ubar (O .ub))) = H)
    (hHh : H.IsHermitian) (σ ρ : Op (sys n)) (hρ : IsDensity ρ) :
    traceDist (I.step d κ ε O j σ) (RANDDEPHASE.randEvol H (tau κ ε j) ρ) ≤
      traceDist σ ρ + 28 * segs d κ ε j * TAYLORSIM.stepError (totalSegs d κ ε * Real.log 2) (ε / 2) := by
  have hτ : 0 < tau κ ε j := tau_pos hκ j
  have hUb' := isU_Ubar hUb
  have hsel := isSelectH hUx hUy hUb'
  have hseg : ∀ t, segChan (Program.eval O (I.seg d κ ε j t)) =
      TAYLORSIM.segChannel (TAYLORGATES.segOpT 5 (sys n) (order d κ ε) (segs d κ ε j) (weight d) t
        (selV Ux Uy (Ubar (O .ub)))) :=
    fun t => funext fun σ' => segChan_seg O hCS hCSi _ _ _ t σ'
  have htail := (TAYLORGATES.statement.2.2.2.2.2.1.1 (totalSegs d κ ε * Real.log 2) (ε / 2)
    (by linarith)).2
  have hSE := TAYLORGATES.statement.2.2.2.2.1 5 (sys n) (order d κ ε) (segs d κ ε j) (weight d) (tau κ ε j)
    _ (one_le_segs hκ j) (by unfold weight; positivity) hτ.le (cover j) htail (Hs Ux Uy (Ubar (O .ub)))
    (selV Ux Uy (Ubar (O .ub))) (hs_mem hUx hUy hUb') (hH ▸ hHh) hsel
  unfold Impl.step RANDDEPHASE.randEvol
  simp_rw [hseg]
  refine traceDist_avg_le ((TAYLORGATES.statement.2.2.2.2.2.2 5 (sys n) (order d κ ε) (segs d κ ε j)
    (weight d) (selV Ux Uy (Ubar (O .ub)))).2.2 _ σ) (RANDDEPHASE.continuous_conjEvol H ρ) hτ fun t ht => ?_
  obtain ⟨-, -, -, h4⟩ := hSE t ht ρ hρ
  rw [hH, taylorsim_evol, DUHAMEL.conjTranspose_evol hHh] at h4
  refine (TAYLORSIM.traceDist_triangle _ _ _).trans (add_le_add ?_ h4)
  exact traceDist_iter_le (TAYLORGATES.segOpT_mem_unitaryGroup hsel.1) _ σ ρ

/-- **One averaged step keeps states.** -/
theorem step_density {p : ℕ} {d : ℕ} {κ ε : ℝ} (I : Impl n p) (hκ : 1 ≤ κ) (O : ∀ i, Op (size n p i))
    (j : ℕ) {Ux Uy : Op ((1 + n) + SSOLCU.L n)} (hUx : SSOLCU.IsU Ux) (hUy : SSOLCU.IsU Uy)
    (hUb : SSOLCU.IsU (O .ub))
    (hCS : MCGATE.CleanImpl (interp O) (I.CS j) (controlled (selV Ux Uy (Ubar (O .ub)))))
    (hCSi : MCGATE.CleanImpl (interp O) (I.CSi j) (controlled (selV Ux Uy (Ubar (O .ub)))ᴴ))
    {σ : Op (sys n)} (hσ : IsDensity σ) : IsDensity (I.step d κ ε O j σ) := by
  have hsel := isSelectH hUx hUy (isU_Ubar hUb)
  have hseg : ∀ t, segChan (Program.eval O (I.seg d κ ε j t)) =
      TAYLORSIM.segChannel (TAYLORGATES.segOpT 5 (sys n) (order d κ ε) (segs d κ ε j) (weight d) t
        (selV Ux Uy (Ubar (O .ub)))) :=
    fun t => funext fun σ' => segChan_seg O hCS hCSi _ _ _ t σ'
  unfold Impl.step
  simp_rw [hseg]
  exact isDensity_avg ((TAYLORGATES.statement.2.2.2.2.2.2 5 (sys n) (order d κ ε) (segs d κ ε j)
    (weight d) (selV Ux Uy (Ubar (O .ub)))).2.2 _ σ) (tau_pos hκ j)
    fun t _ => isDensity_iter (TAYLORGATES.segOpT_mem_unitaryGroup hsel.1) _ hσ

/-! ## The ideal process -/

/-- `X ↦ X ⊗ Q` as a continuous linear map. -/
def kronRight {k m : ℕ} (Q : Op m) : Op k →L[ℂ] Op (k + m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => kron X Q
      map_add' := fun X Y => LTQLSP.kron_add_left X Y Q
      map_smul' := fun c X => SSOLCU.kron_smul_left c X Q }

lemma kron_conj_P {k m : ℕ} (E E' ρ : Op k) (Q : Op m) (hQ : Q * Q = Q) :
    (kron E Q + kron 1 (1 - Q)) * kron ρ Q * (kron E' Q + kron 1 (1 - Q)) = kron (E * ρ * E') Q := by
  have h0 : Q * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hQ, sub_self]
  have h0' : (1 - Q) * Q = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQ, sub_self]
  have hz : ∀ X : Op k, kron X (0 : Op m) = 0 := fun X => by simp [kron]
  rw [Matrix.add_mul, kron_mul_kron, kron_mul_kron, hQ, h0', hz, add_zero, Matrix.mul_add, kron_mul_kron,
    kron_mul_kron, hQ, h0, hz, add_zero]

/-- **The random-time map of `H ⊗ Q` keeps `ρ ⊗ Q`**, when `e^{−it(H⊗Q)} = e^{−itH} ⊗ Q + 1 ⊗ (1 − Q)` (block
`ssolcu` (4)). -/
theorem randEvol_kron_P {k m : ℕ} (H : Op k) (Q : Op m) (hQ : Q * Q = Q)
    (hev : ∀ t, DUHAMEL.evol (kron H Q) t = kron (DUHAMEL.evol H t) Q + kron 1 (1 - Q)) (τ : ℝ) (ρ : Op k) :
    RANDDEPHASE.randEvol (kron H Q) τ (kron ρ Q) = kron (RANDDEPHASE.randEvol H τ ρ) Q := by
  unfold RANDDEPHASE.randEvol
  simp_rw [hev, kron_conj_P _ _ _ Q hQ]
  rw [← Complex.coe_smul, ← Complex.coe_smul, SSOLCU.kron_smul_left]
  congr 1
  exact (kronRight Q).intervalIntegral_comp_comm (RANDDEPHASE.intervalIntegrable_conjEvol H ρ 0 τ)

/-- **The ideal states** of `H̃'(s^j) = H'(s^j) ⊗ P` from `ψ ⊗ |0̃⟩` are SSOQLSP's states tensored with `P`. -/
theorem ideal_eq (H' : ℕ → Op (1 + (1 + n))) (τ : ℕ → ℝ)
    (hev : ∀ j t, DUHAMEL.evol (kron (H' j) (SSOLCU.P n)) t =
      kron (DUHAMEL.evol (H' j) t) (SSOLCU.P n) + kron 1 (1 - SSOLCU.P n))
    (ψ : State (1 + (1 + n))) :
    ∀ k, RMWEAK.state (fun j σ => RANDDEPHASE.randEvol (kron (H' j) (SSOLCU.P n)) (τ j) σ)
        (tensor ψ (SSOLCU.zt n)) k =
      kron (RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (H' j) (τ j) ρ) ψ k) (SSOLCU.P n)
  | 0 => by
    show ketbra (tensor ψ (ket 0)) = kron (ketbra ψ) (proj 0)
    rw [ketbra_tensor, ketbra_ket]
  | k + 1 => by
    show RANDDEPHASE.randEvol _ _ (RMWEAK.state _ _ k) = kron (RANDDEPHASE.randEvol _ _ (RMWEAK.state _ _ k)) _
    rw [ideal_eq H' τ hev ψ k]
    exact randEvol_kron_P _ _ (by rw [SSOLCU.P, proj, Matrix.single_mul_single_same, mul_one]) (hev (k + 1)) _ _

lemma trB_kron_P (X : Op (1 + (1 + n))) : trB (kron X (SSOLCU.P n)) = X := by
  rw [trB_kron, SSOLCU.P, ← ketbra_ket, (isDensity_ketbra (norm_ket _)).2, one_smul]

lemma numSeg_totalSegs (d : ℕ) (κ ε : ℝ) :
    TAYLORSIM.numSeg (totalSegs d κ ε * Real.log 2) = totalSegs d κ ε := by
  unfold TAYLORSIM.numSeg
  rw [mul_div_cancel_right₀ _ TAYLORSIM.log_two_pos'.ne', Nat.ceil_natCast]

end

end QCertBench.SSOSIM
