import QCertBench.TAYLORSIM.Segment
import QCertBench.TAYLORSIM.Params

/-!
# TAYLORSIM: the algorithm, BCCKS15 p. 3, and the oracle form (7)

* `oracleForm`: LCUEXACT's `select` is a `select(H)` oracle, the only one when `L = 2^d`;
* `simulation`: `r = ⌈T/ln 2⌉` segment programs: `r − 1` full segments with `(∑α)τ₀ = ln 2` and `c = 1`, and a
  final one of the remaining time, compensated by the rotation qubit (`c = s/2`, issue TAYLOR-2); each within
  `28δ` on pure states (`seg_error`), so within `r·28δ = ε` together (`foldl_error`).
-/

namespace QCertBench.TAYLORSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.DENSITY QCertBench.TRACEDIST
open QCertBench.DYSONSIM (Realizable)

noncomputable section

/-! ## BCCKS15 (7) for `select(H)` -/

lemma act_select_tensor {d n L : ℕ} (Hs : Fin L → Op n) (x : Qubits d) (hx : toNat x < L) (ψ : State n) :
    act (LCUEXACT.select d Hs) (tensor (ket x) ψ) = tensor (ket x) (act (Hs ⟨toNat x, hx⟩) ψ) := by
  refine LCUEXACT.state_ext_append fun x' y' => ?_
  rw [act_apply, LCUEXACT.sum_append, LCUEXACT.tensor_append, act_apply]
  simp only [LCUEXACT.select_apply, LCUEXACT.tensor_append, ket_apply]
  rw [Finset.sum_eq_single x']
  · by_cases h : x' = x
    · subst h
      simp only [if_true, one_mul, LCUEXACT.selOp, dif_pos hx]
    · simp [h]
  · intro b _ hb
    exact Finset.sum_eq_zero fun y'' _ => by rw [if_neg (Ne.symm hb), zero_mul]
  · simp

/-- **The claim `OracleForm`.** -/
theorem oracleForm : OracleForm := by
  intro d n L Hs hH hL
  have hsel : IsSelectH Hs (LCUEXACT.select d Hs) :=
    ⟨LCUEXACT.select_mem_unitaryGroup hH, fun x hx ψ => act_select_tensor Hs x hx ψ⟩
  refine ⟨hsel, fun hL2 O => ⟨fun hO => ?_, fun h => by rw [h]; exact hsel⟩⟩
  refine LCUEXACT.op_ext_append fun x y x' y' => ?_
  have hx : toNat x' < L := hL2 ▸ toNat_lt x'
  rw [entry_eq_act O, entry_eq_act (LCUEXACT.select d Hs), ← tensor_ket, hO.2 x' hx, hsel.2 x' hx]

/-! ## Products along the segments -/

lemma foldl_act_replicate {n : ℕ} {β : Type*} (U : Op n) (b : β) :
    ∀ (k : ℕ) (ψ : State n), (List.replicate k b).foldl (fun χ _ => act U χ) ψ = act (U ^ k) ψ
  | 0, ψ => by simp [act_one]
  | k + 1, ψ => by
    rw [List.replicate_succ, List.foldl_cons, foldl_act_replicate U b k, pow_succ, act_mul]
    rfl

lemma evol_pow {n : ℕ} (H : Op n) (τ : ℝ) : ∀ k : ℕ, evol H τ ^ k = evol H (k * τ)
  | 0 => by simp [evol_zero]
  | k + 1 => by
    rw [pow_succ, evol_pow H τ k, ← evol_add]
    congr 1
    push_cast
    ring

/-! ## The algorithm -/

/-- **The claim `Simulation`.** -/
theorem simulation : Simulation := by
  intro n L α t ε hα ht hε
  have hA0 : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => (hα i).le
  have hT0 : 0 ≤ bigT α t := mul_nonneg hA0 ht
  set T := bigT α t with hTdef
  set K := order T ε with hKdef
  set r := numSeg T with hrdef
  by_cases hr : r = 0
  · -- `T = 0`: no segment, and the evolution is the identity.
    refine ⟨[], by simp [hr], by simp, by simp [totalQueries, hr], fun Hs O hH hherm hO ψ hψ => ?_⟩
    have hT : T = 0 := by
      have h1 : T / Real.log 2 ≤ 0 := Nat.ceil_eq_zero.1 hr
      have h2 : T ≤ 0 := by
        have := (div_le_iff₀ log_two_pos').1 h1
        linarith
      linarith
    have hz : ∀ i, α i * t = 0 := by
      have hsum : ∑ i, α i * t = 0 := by
        rw [← Finset.sum_mul]
        exact hT
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hα i).le ht)).1 hsum i
        (Finset.mem_univ _)
    have hgen : (-(Complex.I * (t : ℂ))) • ham α Hs = 0 := by
      rw [ham, Finset.smul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_smul]
      have : -(Complex.I * (t : ℂ)) * (α i : ℂ) = -(Complex.I * ((α i * t : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [this, hz i]
      simp
    have hev : evol (ham α Hs) t = 1 := by rw [evol, hgen, NormedSpace.exp_zero]
    simp only [output, List.foldl_nil, hev, act_one, ContinuousLinearMap.one_apply]
    refine ⟨isDensity_ketbra hψ, ?_⟩
    rw [traceDist, sub_self, DIAMOND.traceNorm_zero, zero_div]
    exact hε.le
  -- `r ≥ 1`
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr
  have hTpos : 0 < T := by
    rcases hT0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hr
      rw [hrdef, ← h]
      simp [numSeg]
  set A := ∑ i, α i with hAdef
  have hApos : 0 < A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : T = 0 := by rw [hTdef, bigT, ← hAdef, ← h, zero_mul]
      linarith
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      simp [hAdef] at hApos
    · exact h
  set d := Nat.clog 2 L with hddef
  have hd : L ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) L
  have hδ : 0 < stepError T ε := stepError_pos T hε
  -- the segment lengths
  set τ₀ := Real.log 2 / A with hτ₀def
  set τf := t - ((r - 1 : ℕ) : ℝ) * τ₀ with hτfdef
  have hx₀ : A * τ₀ = Real.log 2 := by
    rw [hτ₀def]
    field_simp
  have hτ₀ : 0 < τ₀ := div_pos log_two_pos' hApos
  have hr1' : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr1]
    simp
  have hT_le : T ≤ r * Real.log 2 := (div_le_iff₀ log_two_pos').1 (le_numSeg T)
  have hT_gt : ((r - 1 : ℕ) : ℝ) * Real.log 2 < T := by
    have h1 := numSeg_lt hT0
    rw [hr1']
    have h2 : (r : ℝ) - 1 < T / Real.log 2 := by linarith
    have := (lt_div_iff₀ log_two_pos').1 h2
    linarith
  have hxf : A * τf = T - ((r - 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [hτfdef, hτ₀def, mul_sub, hTdef, bigT, ← hAdef]
    field_simp
  have hxf0 : 0 < A * τf := by rw [hxf]; linarith
  have hxf1 : A * τf ≤ Real.log 2 := by
    rw [hxf, hr1']
    rw [hr1'] at hT_gt
    nlinarith
  have hτf : 0 < τf := (mul_pos_iff_of_pos_left hApos).1 hxf0
  -- the truncation
  obtain ⟨-, htail₀⟩ := order_facts T hε log_two_pos'.le le_rfl
  obtain ⟨-, htailf⟩ := order_facts T hε hxf0.le hxf1
  -- the full segment: `c = 1`
  obtain ⟨B₀, hB₀r, hB₀⟩ := DYSONSIM.exists_prep _ (vB α (A * τ₀) 1 K d) (vB_real _ _ _ _)
    (norm_vB hα hL hd (by rw [hx₀]; exact log_two_pos'.le) (by norm_num) K)
  -- the final segment: `c = s/2`
  set sf := sTrunc (A * τf) K with hsfdef
  have hsf1 : 1 ≤ sf := one_le_sTrunc hxf0.le K
  have hsf2 : sf ≤ 2 := by
    refine (sTrunc_le_exp hxf0.le K).trans ?_
    calc Real.exp (A * τf) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hxf1
      _ = 2 := Real.exp_log (by norm_num)
  have hcf : |sf / 2| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨Bf, hBfr, hBf⟩ := DYSONSIM.exists_prep _ (vB α (A * τf) (sf / 2) K d) (vB_real _ _ _ _)
    (norm_vB hα hL hd hxf0.le hcf K)
  set Pfull : Program Box (size d n) access (ancillas L K + n) := segProg (n := n) hB₀r with hPfull
  set Pfin : Program Box (size d n) access (ancillas L K + n) := segProg (n := n) hBfr with hPfin
  have hqf : Program.queries Pfull = 3 * K := queries_segProg hB₀r
  have hqi : Program.queries Pfin = 3 * K := queries_segProg hBfr
  refine ⟨List.replicate (r - 1) Pfull ++ [Pfin], ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  · intro P hP i c
    rcases List.mem_append.1 hP with h | h
    · rw [List.eq_of_mem_replicate h]
      exact calls_segProg _ i c
    · rw [List.mem_singleton.1 h]
      exact calls_segProg _ i c
  · simp only [totalQueries, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_eq_mul, hqf, hqi]
    have : r = (r - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  · intro Hs O hH hherm hO ψ hψ
    set H := ham α Hs with hHdef
    set Ps : List (Op (ancillas L K + n) × Op n) :=
      (List.replicate (r - 1) Pfull).map (fun P => (Program.eval (boxes O) P, evol H τ₀)) ++
        [(Program.eval (boxes O) Pfin, evol H τf)] with hPs
    have hout : output (boxes O) (List.replicate (r - 1) Pfull ++ [Pfin]) (ketbra ψ) =
        Ps.foldl (fun σ p => segChannel p.1 σ) (ketbra ψ) := by
      simp only [output, hPs, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
    have hact : Ps.foldl (fun χ p => act p.2 χ) ψ = act (evol H t) ψ := by
      simp only [hPs, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
      have e : ∀ (U V : Op n) (v : State n), act U (act V v) = act (U * V) v := fun U V v => by
        rw [act_mul]
        rfl
      rw [foldl_act_replicate, e, evol_pow, ← evol_add]
      congr 2
      rw [hτfdef]
      ring
    have hseg : ∀ p ∈ Ps, p.1 ∈ unitaryGroup (Qubits (ancillas L K + n)) ℂ ∧
        p.2 ∈ unitaryGroup (Qubits n) ℂ ∧
        ∀ φ : State n, ‖φ‖ = 1 → traceDist (segChannel p.1 (ketbra φ)) (ketbra (act p.2 φ)) ≤
          28 * stepError T ε := by
      intro p hp
      rcases List.mem_append.1 hp with h | h
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
        rw [List.eq_of_mem_replicate hP]
        refine ⟨eval_mem_unitaryGroup hO.1 _, evol_mem_unitaryGroup hherm τ₀, fun φ hφ => ?_⟩
        refine seg_error hα hL hτ₀.le one_pos le_rfl (by rw [hx₀]; exact htail₀) ?_ hB₀r hB₀ hH hherm hO
          φ hφ
        rw [hx₀, div_one, sTrunc_eq_exp_sub, Real.exp_log (by norm_num),
          show (2 : ℝ) - DYSONTRUNC.expTail (K + 1) (Real.log 2) - 2 =
            -DYSONTRUNC.expTail (K + 1) (Real.log 2) by ring, abs_neg,
          abs_of_nonneg (DYSONTRUNC.expTail_nonneg _ log_two_pos'.le)]
        exact htail₀
      · rw [List.mem_singleton.1 h]
        refine ⟨eval_mem_unitaryGroup hO.1 _, evol_mem_unitaryGroup hherm τf, fun φ hφ => ?_⟩
        refine seg_error hα hL hτf.le (by linarith) (by linarith) htailf ?_ hBfr hBf hH hherm hO φ hφ
        rw [← hsfdef, div_div_cancel₀ (by linarith : sf ≠ 0), sub_self, abs_zero]
        exact hδ.le
    obtain ⟨hdens, hb⟩ := foldl_error Ps hseg (ketbra ψ) ψ (isDensity_ketbra hψ) hψ
    rw [hout]
    refine ⟨hdens, ?_⟩
    rw [← hact]
    refine hb.trans (le_of_eq ?_)
    have hlen : (Ps.length : ℝ) = r := by
      simp only [hPs, List.length_append, List.length_map, List.length_replicate, List.length_singleton]
      push_cast
      rw [hr1']
      ring
    rw [traceDist, sub_self, DIAMOND.traceNorm_zero, zero_div, zero_add, hlen,
      numSeg_mul_stepError hTpos]

end

end QCertBench.TAYLORSIM
