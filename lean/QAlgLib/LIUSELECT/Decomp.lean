import QAlgLib.LIUSELECT.Round

/-!
# LIUSELECT, part 1: the decomposition into rounded uniformly controlled gates (proof)

Liu26 p. 18 (proof of Lemma 11): every `V_x` is the product of the same sequence of `d − 1`
uniformly controlled single-qubit gates (Tan25 Theorem 3.5, item `RECURSIVECSD`); each gate is
rounded (`Round`), at most `4π 2^{−B}` per gate, and `4π(d − 1)2^{−B} ≤ 4π d 2^{−B}` in all.
For `d = 1` only the scalar phase is needed.

`rounded`: for all `κ` and `B`, a sequence of `L₀ ≤ 3 · 2^κ` steps that depends only on `κ` and,
for every unitary `V`, a table of integers such that the steps realize `Ṽ` with
`‖Ṽ − V‖ ≤ 4π 2^κ / 2^B`.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

lemma grp_lt {m : ℕ} (g : Fin m) (j : Fin 3) : (g : ℕ) * 3 + j < m * 3 := by
  have := g.isLt
  have := j.isLt
  omega

/-- **Steps in groups of three**: the steps realize the product of what the groups realize. -/
lemma realize_split (B : ℕ) {κ m : ℕ} (sq : Fin (m * 3) → Option (Fin κ))
    (tab : Fin (m * 3) → Qubits κ → ℤ) :
    realize B sq tab = (List.ofFn fun g : Fin m =>
      realize B (fun j : Fin 3 => sq ⟨(g : ℕ) * 3 + j, grp_lt g j⟩)
        (fun j : Fin 3 => tab ⟨(g : ℕ) * 3 + j, grp_lt g j⟩)).reverse.prod := by
  unfold realize
  rw [List.ofFn_mul, prod_reverse_flatten, List.map_ofFn]
  rfl

lemma finProdFinEquiv_symm_mk {m : ℕ} (g : Fin m) (j : Fin 3) (h : (g : ℕ) * 3 + j < m * 3) :
    finProdFinEquiv.symm (⟨(g : ℕ) * 3 + j, h⟩ : Fin (m * 3)) = (g, j) := by
  rw [Equiv.symm_apply_eq]
  refine Fin.ext ?_
  show (g : ℕ) * 3 + j = j + 3 * g
  ring

/-! ## The decomposition (`κ ≥ 1`) -/

/-- The number of gates, `2^κ − 1`. -/
abbrev ng (κ : ℕ) : ℕ := 2 ^ κ - 1

/-- **Tan's target wire of the `i`-th factor**, `t_κ(i) − 1` (item `RECURSIVECSD`). -/
def tgw (κ : ℕ) (hk : 1 ≤ κ) (i : ℕ) : Fin κ :=
  if h : 1 ≤ i ∧ i < 2 ^ κ then
    ⟨RECURSIVECSD.tpos κ i - 1, by
      have := RECURSIVECSD.tposRange κ i h.1 h.2
      omega⟩
  else ⟨0, hk⟩

/-- **The recursive cosine–sine decomposition** (Tan25 Theorem 3.5, item `RECURSIVECSD`): `V` is
the product of the `2^κ − 1` uniformly controlled gates on Tan's target wires. -/
lemma exists_factors {κ : ℕ} (hk : 1 ≤ κ) (V : Op κ) (hV : V ∈ unitaryGroup (Qubits κ) ℂ) :
    ∃ W : (i : ℕ) → ({j : Fin κ // j ≠ tgw κ hk i} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, 1 ≤ i → i < 2 ^ κ → ∀ c, W i c ∈ unitaryGroup (Fin 2) ℂ) ∧
      V = (List.ofFn fun g : Fin (ng κ) =>
        TANPROD.mcOne (tgw κ hk (g + 1)) (W (g + 1))).prod := by
  obtain ⟨F, hF, hVF⟩ := RECURSIVECSD.recursive (n := κ) κ hk 0 (Nat.zero_add κ) V hV
    (fun x y j hj _ => absurd (Nat.zero_le _) hj)
  have hW : ∀ i, 1 ≤ i → i < 2 ^ κ →
      ∃ W : ({j : Fin κ // j ≠ tgw κ hk i} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ c, W c ∈ unitaryGroup (Fin 2) ℂ) ∧ F i = TANPROD.mcOne (tgw κ hk i) W := by
    intro i hi hi'
    obtain ⟨W, hWu, hFW⟩ := RECURSIVECSD.exists_mcOne_of_supp (tgw κ hk i) (hF i hi hi').1
      ((hF i hi hi').2.mono fun j hj => by
        rw [tgw, dite_eq_left ⟨hi, hi'⟩]
        exact Fin.ext (by simpa using hj))
    exact ⟨W, hWu, hFW⟩
  classical
  refine ⟨fun i => if h : 1 ≤ i ∧ i < 2 ^ κ then Classical.choose (hW i h.1 h.2)
    else fun _ => 1, ?_, ?_⟩
  · intro i hi hi' c
    simp only [dite_eq_left (And.intro hi hi')]
    exact (Classical.choose_spec (hW i hi hi')).1 c
  · rw [hVF, RECURSIVECSD.oprod, range'_map_eq_ofFn]
    congr 1
    refine List.ofFn_inj.2 (funext fun g => ?_)
    have hg : 1 ≤ (g : ℕ) + 1 ∧ (g : ℕ) + 1 < 2 ^ κ := ⟨by omega, by have := g.isLt; omega⟩
    simp only [dite_eq_left hg]
    rw [add_comm 1 (g : ℕ)]
    exact (Classical.choose_spec (hW _ hg.1 hg.2)).2

/-- **The steps** (`κ ≥ 1`): group `g` (applied `g`-th) realizes the gate `ng κ − g`; each group
is `R_z`, conjugated `R_z`, phase and `R_z`. The steps depend only on `κ`. -/
def sqR (κ : ℕ) (hk : 1 ≤ κ) (s : Fin (ng κ * 3)) : Option (Fin κ) :=
  gateSq (tgw κ hk (ng κ - (finProdFinEquiv.symm s).1)) (finProdFinEquiv.symm s).2

/-- **The table** (`κ ≥ 1`) for the gates `W`: the rounded Euler angles of each branch. -/
def tabR (κ : ℕ) (hk : 1 ≤ κ) (B : ℕ)
    (W : (i : ℕ) → ({j : Fin κ // j ≠ tgw κ hk i} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin (ng κ * 3)) : Qubits κ → ℤ :=
  gateTab (tgw κ hk (ng κ - (finProdFinEquiv.symm s).1))
    (fun c => rdq B (eul (W (ng κ - (finProdFinEquiv.symm s).1) c)).1)
    (fun c => rdq B (eul (W (ng κ - (finProdFinEquiv.symm s).1) c)).2.1)
    (fun c => rdq B (eul (W (ng κ - (finProdFinEquiv.symm s).1) c)).2.2.1)
    (fun c => rdq B (eul (W (ng κ - (finProdFinEquiv.symm s).1) c)).2.2.2)
    (finProdFinEquiv.symm s).2

/-- **The steps realize the product of the rounded gates.** -/
lemma realize_sqK (κ : ℕ) (hk : 1 ≤ κ) (B : ℕ)
    (W : (i : ℕ) → ({j : Fin κ // j ≠ tgw κ hk i} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    realize B (sqR κ hk) (tabR κ hk B W) =
      (List.ofFn fun g : Fin (ng κ) =>
        TANPROD.mcOne (tgw κ hk (g + 1)) (fun c => rgate B (W (g + 1) c))).prod := by
  have hgrp : ∀ g : Fin (ng κ),
      realize B (fun j : Fin 3 => sqR κ hk ⟨(g : ℕ) * 3 + j, grp_lt g j⟩)
        (fun j : Fin 3 => tabR κ hk B W ⟨(g : ℕ) * 3 + j, grp_lt g j⟩) =
      TANPROD.mcOne (tgw κ hk (ng κ - g)) (fun c => rgate B (W (ng κ - g) c)) := by
    intro g
    have e1 : (fun j : Fin 3 => sqR κ hk ⟨(g : ℕ) * 3 + j, grp_lt g j⟩) =
        gateSq (tgw κ hk (ng κ - g)) := by
      funext j
      rw [sqR, finProdFinEquiv_symm_mk]
    have e2 : (fun j : Fin 3 => tabR κ hk B W ⟨(g : ℕ) * 3 + j, grp_lt g j⟩) =
        gateTab (tgw κ hk (ng κ - g)) (fun c => rdq B (eul (W (ng κ - g) c)).1)
          (fun c => rdq B (eul (W (ng κ - g) c)).2.1)
          (fun c => rdq B (eul (W (ng κ - g) c)).2.2.1)
          (fun c => rdq B (eul (W (ng κ - g) c)).2.2.2) := by
      funext j
      rw [tabR, finProdFinEquiv_symm_mk]
    rw [e1, e2]
    exact realize_gate B (tgw κ hk (ng κ - g)) _ _ _ _
  rw [realize_split, ofFn_reverse_eq]
  congr 1
  refine List.ofFn_inj.2 (funext fun g => (hgrp (Fin.rev g)).trans ?_)
  have hg : ng κ - ((Fin.rev g : Fin (ng κ)) : ℕ) = (g : ℕ) + 1 := by
    rw [Fin.val_rev]
    have := g.isLt
    omega
  rw [hg]

/-- **The rounding error for `κ ≥ 1`**: at most `4π/2^B` per gate (Liu26 p. 18). -/
lemma norm_realize_sqK_sub_le (κ : ℕ) (hk : 1 ≤ κ) (B : ℕ)
    (W : (i : ℕ) → ({j : Fin κ // j ≠ tgw κ hk i} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ i, 1 ≤ i → i < 2 ^ κ → ∀ c, W i c ∈ unitaryGroup (Fin 2) ℂ) :
    ‖(List.ofFn fun g : Fin (ng κ) => TANPROD.mcOne (tgw κ hk (g + 1)) (W (g + 1))).prod -
        realize B (sqR κ hk) (tabR κ hk B W)‖ ≤ ng κ * (4 * Real.pi / 2 ^ B) := by
  rw [realize_sqK]
  have hr : ∀ g : Fin (ng κ), (g : ℕ) + 1 < 2 ^ κ := fun g => by
    have h := g.isLt
    simp only [ng] at h
    omega
  refine TANPROD.norm_prod_sub_le (fun g => TANPROD.mcOne_mem_unitaryGroup _
    (hW _ (by omega) (hr g))) (fun g => ?_) (fun g => ?_)
  · have e := realize_gate B (tgw κ hk ((g : ℕ) + 1))
      (fun c => rdq B (eul (W ((g : ℕ) + 1) c)).1) (fun c => rdq B (eul (W ((g : ℕ) + 1) c)).2.1)
      (fun c => rdq B (eul (W ((g : ℕ) + 1) c)).2.2.1)
      (fun c => rdq B (eul (W ((g : ℕ) + 1) c)).2.2.2)
    rw [show (fun c => rgate B (W ((g : ℕ) + 1) c)) = fun c =>
      gateMat B (rdq B (eul (W ((g : ℕ) + 1) c)).1) (rdq B (eul (W ((g : ℕ) + 1) c)).2.1)
        (rdq B (eul (W ((g : ℕ) + 1) c)).2.2.1) (rdq B (eul (W ((g : ℕ) + 1) c)).2.2.2) from rfl,
      ← e]
    exact realize_mem B _ _
  · rw [TANPROD.mcOne_sub]
    exact TANPROD.norm_mcOne_le _ _ (by positivity) fun c =>
      norm_sub_rgate_le B (hW _ (by omega) (hr g) c)

/-! ## The rounded oracle -/

/-- **Rounding the angles** (Liu26 p. 18, proof of Lemma 11): for all `κ` and `B` a sequence of
`L₀ ≤ 3 · 2^κ` steps, which depends only on `κ`, and for every unitary `V` a table of integers,
such that the steps realize `Ṽ` with `‖Ṽ − V‖ ≤ 4π 2^κ/2^B`. -/
theorem rounded (κ B : ℕ) : ∃ (L0 : ℕ) (sq : Fin L0 → Option (Fin κ))
    (tab : Op κ → Fin L0 → Qubits κ → ℤ), 1 ≤ L0 ∧ L0 ≤ 3 * 2 ^ κ ∧
    ∀ V : Op κ, V ∈ unitaryGroup (Qubits κ) ℂ →
      ‖realize B sq (tab V) - V‖ ≤ 4 * Real.pi * 2 ^ κ / 2 ^ B := by
  rcases Nat.eq_zero_or_pos κ with rfl | hk
  · -- `d = 1`: only the scalar phase (Liu26 p. 18)
    refine ⟨1, fun _ => none,
      fun V _ _ => 2 * rdq B (Complex.arg (V default default)), le_rfl, by norm_num, ?_⟩
    intro V hV
    set v := V default default with hv
    have hsub : ∀ y y' : Qubits 0, y = y' := fun y y' => Subsingleton.elim y y'
    have hVd : V = Matrix.diagonal fun _ => v := by
      ext y y'
      rw [hsub y default, hsub y' default, Matrix.diagonal_apply_eq]
    have hv1 : ‖v‖ = 1 := by
      have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).1 hV) default) default
      rw [hVd, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
      have h' : v * star v = 1 := h
      have h2 : ‖v‖ * ‖v‖ = 1 := by
        have := congrArg norm h'
        rwa [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg v]
    have hR : realize B (fun _ : Fin 1 => (none : Option (Fin 0)))
        (fun _ _ => 2 * rdq B (Complex.arg v)) =
        Matrix.diagonal fun _ => phz B (2 * rdq B (Complex.arg v)) := by
      simp [realize, stepOp]
    have hpol : v = Complex.exp ((Complex.arg v : ℂ) * Complex.I) := by
      have h := EXACTUNIV.polar v
      rw [hv1, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hph : phz B (2 * rdq B (Complex.arg v)) =
        Complex.exp ((ang B (rdq B (Complex.arg v)) : ℂ) * Complex.I) := by
      rw [phz_eq_exp]
      congr 1
      push_cast [ang]
      ring
    have key : ‖phz B (2 * rdq B (Complex.arg v)) - v‖ ≤ Real.pi / 2 ^ B := by
      rw [hph]
      calc ‖Complex.exp ((ang B (rdq B (Complex.arg v)) : ℂ) * Complex.I) - v‖
          = ‖Complex.exp ((ang B (rdq B (Complex.arg v)) : ℂ) * Complex.I) -
              Complex.exp ((Complex.arg v : ℂ) * Complex.I)‖ := by rw [← hpol]
        _ ≤ |ang B (rdq B (Complex.arg v)) - Complex.arg v| := norm_exp_sub_exp_le _ _
        _ = |Complex.arg v - ang B (rdq B (Complex.arg v))| := abs_sub_comm _ _
        _ ≤ Real.pi / 2 ^ B := abs_sub_ang_rdq_le B _
    rw [hR, hVd, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => key.trans ?_
    have hπ := Real.pi_pos
    rw [pow_zero, mul_one]
    gcongr
    linarith
  · -- `d ≥ 2`: the recursive cosine–sine decomposition and rounded Euler angles
    classical
    refine ⟨ng κ * 3, sqR κ hk, fun V =>
      if hV : V ∈ unitaryGroup (Qubits κ) ℂ then
        tabR κ hk B (Classical.choose (exists_factors hk V hV))
      else 0, ?_, ?_, ?_⟩
    · have : 2 ≤ 2 ^ κ := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hk
      unfold ng
      omega
    · unfold ng
      have : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
      omega
    · intro V hV
      simp only [dite_eq_left hV]
      obtain ⟨hWu, hVW⟩ := Classical.choose_spec (exists_factors hk V hV)
      have h := norm_realize_sqK_sub_le κ hk B _ hWu
      rw [← hVW, norm_sub_rev] at h
      refine h.trans ?_
      have hng : (ng κ : ℝ) ≤ 2 ^ κ := by
        unfold ng
        have : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
        exact_mod_cast Nat.sub_le _ _
      have hπ := Real.pi_pos
      have h2 : (0 : ℝ) < 2 ^ B := by positivity
      calc (ng κ : ℝ) * (4 * Real.pi / 2 ^ B) ≤ 2 ^ κ * (4 * Real.pi / 2 ^ B) := by gcongr
        _ = 4 * Real.pi * 2 ^ κ / 2 ^ B := by ring

end

end QAlgLib.LIUSELECT
