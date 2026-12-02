import QCertBench.QUNIONBOUND.Statement
import QCertBench.DENSITY.Basic
import QCertBench.TRACEDIST.Pure

/-!
# QUNIONBOUND: pure states, Lemma 1 and (1-a)

Gao (arXiv:1410.5688v2), pp. 5–8, for a unit vector `ψ` on a qubit register and projectors measured
in the order of a list `L` (head first):
* projector algebra (`IsProj.compl`, `IsProj.inner_split`, `IsProj.norm_sq_split`);
* Gao's (10) as `|⟨u, ψ⟩| ≤ ‖Pu‖ |⟨v, ψ⟩| + ‖(I − P)u‖ ‖(I − P)ψ‖` for `v = Pu/‖Pu‖` (`overlap_le`),
  and its form without `v` (`overlap_le'`);
* **Lemma 1** in the form its proof gives, `1 − |⟨v, ψ⟩|² ≤ (1 − |⟨u, ψ⟩|²) + ‖(I − P)ψ‖²`
  (`lemma1_vec`; `‖(I − P)ψ‖² = ε` for unit `ψ`); its printed form with `D²` is `lemma1`;
* the telescoped bound `1 − |⟨ψ_N, ψ⟩|² ≤ ∑ ε_i` (`dist_seq`), which is (1-a) for pure states.
-/

namespace QCertBench.QUNIONBOUND

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.TRACEDIST
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

lemma inner_act_left (A : Op n) (u v : State n) : ⟪act A u, v⟫_ℂ = ⟪u, act Aᴴ v⟫_ℂ := by
  rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma act_sub (A B : Op n) : act (A - B) = act A - act B := by
  simp only [act, map_sub]

/-! ## Projectors -/

namespace IsProj

variable {P : Op n} (hP : IsProj P)
include hP

lemma compl : IsProj (1 - P) := by
  refine ⟨by rw [conjTranspose_sub, conjTranspose_one, hP.1], ?_⟩
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP.2]
  abel

lemma act_act (v : State n) : act P (act P v) = act P v := by
  rw [← ContinuousLinearMap.mul_apply, ← act_mul, hP.2]

lemma inner_act (u v : State n) : ⟪act P u, v⟫_ℂ = ⟪u, act P v⟫_ℂ := by
  rw [inner_act_left, hP.1]

lemma inner_act_act (u v : State n) : ⟪act P u, act P v⟫_ℂ = ⟪act P u, v⟫_ℂ := by
  rw [hP.inner_act, hP.act_act, ← hP.inner_act]

lemma inner_act_act' (u v : State n) : ⟪act P u, act P v⟫_ℂ = ⟪u, act P v⟫_ℂ := by
  rw [hP.inner_act, hP.act_act]

lemma act_compl (v : State n) : act (1 - P) v = v - act P v := by
  rw [act_sub, act_one]
  rfl

/-- `⟨u, v⟩ = ⟨Pu, Pv⟩ + ⟨(I − P)u, (I − P)v⟩`. -/
lemma inner_split (u v : State n) :
    ⟪u, v⟫_ℂ = ⟪act P u, act P v⟫_ℂ + ⟪act (1 - P) u, act (1 - P) v⟫_ℂ := by
  rw [hP.inner_act_act', hP.compl.inner_act_act', hP.act_compl, inner_sub_right]
  ring

lemma norm_sq_split (v : State n) : ‖act P v‖ ^ 2 + ‖act (1 - P) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := congrArg (fun z : ℂ => RCLike.re z) (hP.inner_split v v)
  simp only [map_add, inner_self_eq_norm_sq] at h
  linarith

end IsProj

/-! ## Gao's (10) and Lemma 1 -/

/-- The normalized vector `w/‖w‖`. -/
def unit (w : State n) : State n :=
  ((‖w‖⁻¹ : ℝ) : ℂ) • w

lemma norm_unit {w : State n} (hw : w ≠ 0) : ‖unit w‖ = 1 := by
  rw [unit, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

lemma unit_of_norm_one {w : State n} (hw : ‖w‖ = 1) : unit w = w := by
  rw [unit, hw, inv_one, Complex.ofReal_one, one_smul]

lemma smul_unit {w : State n} (hw : w ≠ 0) : ((‖w‖ : ℝ) : ℂ) • unit w = w := by
  rw [unit, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),
    Complex.ofReal_one, one_smul]

lemma unit_smul {w : State n} {c : ℝ} (hc : 0 < c) : unit (((c : ℝ) : ℂ) • w) = unit w := by
  rw [unit, unit, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, smul_smul,
    ← Complex.ofReal_mul]
  congr 2
  rw [mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- `⟨Pu, ψ⟩ = ‖Pu‖ ⟨v, ψ⟩` with `v = Pu/‖Pu‖`. -/
lemma inner_unit {w ψ : State n} (hw : w ≠ 0) : ⟪w, ψ⟫_ℂ = ((‖w‖ : ℝ) : ℂ) * ⟪unit w, ψ⟫_ℂ := by
  conv_lhs => rw [← smul_unit hw]
  rw [inner_smul_left, Complex.conj_ofReal]

/-- **Gao's (10)** (with (9)): `|⟨u, ψ⟩| ≤ ‖Pu‖ |⟨v, ψ⟩| + ‖(I − P)u‖ ‖(I − P)ψ‖`, `v = Pu/‖Pu‖`. -/
lemma overlap_le {P : Op n} (hP : IsProj P) {u : State n} (ψ : State n) (hPu : act P u ≠ 0) :
    ‖⟪u, ψ⟫_ℂ‖ ≤ ‖act P u‖ * ‖⟪unit (act P u), ψ⟫_ℂ‖ +
      ‖act (1 - P) u‖ * ‖act (1 - P) ψ‖ := by
  rw [hP.inner_split, hP.inner_act_act, inner_unit hPu]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]

/-- Gao's (10) with `|⟨ψ_i, ψ'_i⟩| ≤ 1`: `|⟨u, ψ⟩| ≤ ‖Pu‖ ‖Pψ‖ + ‖(I − P)u‖ ‖(I − P)ψ‖`. -/
lemma overlap_le' {P : Op n} (hP : IsProj P) (u ψ : State n) :
    ‖⟪u, ψ⟫_ℂ‖ ≤ ‖act P u‖ * ‖act P ψ‖ + ‖act (1 - P) u‖ * ‖act (1 - P) ψ‖ := by
  rw [hP.inner_split]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

/-- **Gao's Lemma 1**, as its proof gives it (`sin²β_i ≤ sin²β_{i−1} + sin²α_i`): for a unit `u`
(Gao's `ψ_{i−1}`) and `v = Pu/‖Pu‖` (Gao's `ψ_i`), `1 − |⟨v, ψ⟩|² ≤ (1 − |⟨u, ψ⟩|²) + ‖(I − P)ψ‖²`. -/
theorem lemma1_vec {P : Op n} (hP : IsProj P) {u : State n} (ψ : State n) (hu : ‖u‖ = 1)
    (hPu : act P u ≠ 0) :
    ‖⟪u, ψ⟫_ℂ‖ ^ 2 ≤ ‖⟪unit (act P u), ψ⟫_ℂ‖ ^ 2 + ‖act (1 - P) ψ‖ ^ 2 := by
  have h := overlap_le hP ψ hPu
  have hcs := hP.norm_sq_split u
  rw [hu, one_pow] at hcs
  set c := ‖act P u‖
  set s := ‖act (1 - P) u‖
  set x := ‖⟪unit (act P u), ψ⟫_ℂ‖
  set b := ‖act (1 - P) ψ‖
  have h0 : 0 ≤ ‖⟪u, ψ⟫_ℂ‖ := norm_nonneg _
  have hle : ‖⟪u, ψ⟫_ℂ‖ ^ 2 ≤ (c * x + s * b) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (c * b - s * x)]

/-- **Gao's Lemma 1 as printed**, `D²(ψ, ψ_i) ≤ D²(ψ, ψ_{i−1}) + D²(ψ, ψ'_i)` with `D` the trace norm
of the difference of the projections, for unit `ψ, u` with `Pu ≠ 0`, `Pψ ≠ 0`. -/
theorem lemma1 {P : Op n} (hP : IsProj P) {u ψ : State n} (hu : ‖u‖ = 1) (hψ : ‖ψ‖ = 1)
    (hPu : act P u ≠ 0) (hPψ : act P ψ ≠ 0) :
    traceNorm (ketbra ψ - ketbra (unit (act P u))) ^ 2 ≤
      traceNorm (ketbra ψ - ketbra u) ^ 2 +
        traceNorm (ketbra ψ - ketbra (unit (act P ψ))) ^ 2 := by
  have hD : ∀ w : State n, ‖w‖ = 1 →
      traceNorm (ketbra ψ - ketbra w) ^ 2 = 4 * (1 - ‖⟪w, ψ⟫_ℂ‖ ^ 2) := by
    intro w hw
    have h := (TRACEDIST.pureStates_claim (Qubits n) ψ w hψ hw).2.1
    have hle : ‖⟪ψ, w⟫_ℂ‖ ^ 2 ≤ 1 := by
      have := norm_inner_le_norm (𝕜 := ℂ) ψ w
      rw [hψ, hw, one_mul] at this
      nlinarith [norm_nonneg ⟪ψ, w⟫_ℂ]
    rw [h, mul_pow, Real.sq_sqrt (by linarith), ← inner_conj_symm, RCLike.norm_conj]
    ring
  rw [hD _ (norm_unit hPu), hD _ hu, hD _ (norm_unit hPψ)]
  have h1 := lemma1_vec hP ψ hu hPu
  have h2 : ‖⟪unit (act P ψ), ψ⟫_ℂ‖ ^ 2 = 1 - ‖act (1 - P) ψ‖ ^ 2 := by
    have := hP.norm_sq_split ψ
    rw [hψ, one_pow] at this
    have hin : ‖⟪unit (act P ψ), ψ⟫_ℂ‖ = ‖act P ψ‖ := by
      have h3 := congrArg norm (inner_unit (ψ := ψ) hPψ)
      rw [← hP.inner_act_act, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm] at h3
      have hc : 0 < ‖act P ψ‖ := norm_pos_iff.mpr hPψ
      exact (mul_left_cancel₀ hc.ne' (by rw [← h3]; ring)).symm
    rw [hin]
    linarith
  rw [h2]
  linarith

/-! ## The sequence of measurements -/

/-- The projectors of a list measured in order (head first): `P_N ⋯ P_1` for `[P_1, …, P_N]`. -/
def prodL (L : List (Op n)) : Op n :=
  L.reverse.prod

/-- `P_N ⋯ P_1 v`. -/
def run (L : List (Op n)) (v : State n) : State n :=
  act (prodL L) v

lemma run_nil (v : State n) : run [] v = v := by
  simp [run, prodL, act_one]

lemma run_cons (P : Op n) (L : List (Op n)) (v : State n) : run (P :: L) v = run L (act P v) := by
  simp only [run, prodL, List.reverse_cons, List.prod_append, List.prod_singleton, act_mul]
  rfl

lemma run_smul (L : List (Op n)) (c : ℂ) (v : State n) : run L (c • v) = c • run L v :=
  map_smul _ _ _

lemma run_append (L L' : List (Op n)) (v : State n) : run (L ++ L') v = run L' (run L v) := by
  induction L generalizing v with
  | nil => rw [List.nil_append, run_nil]
  | cons P L ih => rw [List.cons_append, run_cons, run_cons, ih]

/-- `∑ ε_i` along a list, with `ε_P = ‖(I − P)ψ‖²` (`= 1 − tr(P|ψ⟩⟨ψ|)` for unit `ψ`). -/
def epsL (ψ : State n) (L : List (Op n)) : ℝ :=
  (L.map fun P => ‖act (1 - P) ψ‖ ^ 2).sum

lemma epsL_nil (ψ : State n) : epsL ψ [] = 0 := rfl

lemma epsL_cons (ψ : State n) (P : Op n) (L : List (Op n)) :
    epsL ψ (P :: L) = ‖act (1 - P) ψ‖ ^ 2 + epsL ψ L := by
  simp [epsL]

lemma epsL_append (ψ : State n) (L L' : List (Op n)) : epsL ψ (L ++ L') = epsL ψ L + epsL ψ L' := by
  simp [epsL]

lemma epsL_nonneg (ψ : State n) (L : List (Op n)) : 0 ≤ epsL ψ L :=
  List.sum_nonneg fun x hx => by
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp hx
    positivity

/-- If `run L u ≠ 0`, the first measurement gives `Pu ≠ 0` and the rest runs on `v = Pu/‖Pu‖`. -/
lemma run_cons_unit {P : Op n} {L : List (Op n)} {u : State n} (h : run (P :: L) u ≠ 0) :
    act P u ≠ 0 ∧ run (P :: L) u = ((‖act P u‖ : ℝ) : ℂ) • run L (unit (act P u)) := by
  rw [run_cons] at h ⊢
  have hPu : act P u ≠ 0 := by
    intro h0
    rw [h0] at h
    exact h (by simp [run])
  refine ⟨hPu, ?_⟩
  conv_lhs => rw [← smul_unit hPu]
  rw [run_smul]

/-- **(1-a) for pure states**, Gao p. 8: along the sequence, `1 − |⟨ψ_N, ψ⟩|² ≤ (1 − |⟨u, ψ⟩|²) + ∑ ε_i`
from any unit start `u` (`u = ψ` gives `D²(ψ, ψ_N) ≤ 4∑ε_i`). -/
theorem dist_seq (ψ : State n) :
    ∀ (L : List (Op n)) (u : State n), (∀ P ∈ L, IsProj P) → ‖u‖ = 1 → run L u ≠ 0 →
      1 - ‖⟪unit (run L u), ψ⟫_ℂ‖ ^ 2 ≤ (1 - ‖⟪u, ψ⟫_ℂ‖ ^ 2) + epsL ψ L
  | [], u, _, hu, _ => by
    rw [run_nil, unit_of_norm_one hu, epsL_nil, add_zero]
  | P :: L, u, hL, hu, h => by
    obtain ⟨hPu, heq⟩ := run_cons_unit h
    have hP : IsProj P := hL P List.mem_cons_self
    have hpos : 0 < ‖act P u‖ := norm_pos_iff.mpr hPu
    have hv : ‖unit (act P u)‖ = 1 := norm_unit hPu
    have hrun : run L (unit (act P u)) ≠ 0 := by
      intro h0
      rw [heq, h0, smul_zero] at h
      exact h rfl
    have ih := dist_seq ψ L (unit (act P u)) (fun Q hQ => hL Q (List.mem_cons_of_mem P hQ)) hv hrun
    have h1 := lemma1_vec hP ψ hu hPu
    rw [heq, unit_smul hpos, epsL_cons]
    linarith

end

end QCertBench.QUNIONBOUND
