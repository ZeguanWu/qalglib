import QCertBench.CASQLSP.Hyp3Sched

/-!
# CASQLSP: `Hyp3` for the walk along the schedule (`hyp3_sched`)
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc)
open scoped Matrix.Norms.L2Operator

noncomputable section

section Real

variable {a : ℝ} (ha : 0 ≤ a)
include ha

lemma rho_le : rho a ≤ a + 1 := by
  unfold rho; rw [div_le_iff₀ (by linarith)]; nlinarith

lemma uu_ratio {T i j : ℕ} (hT : 0 < T) (hTa : 4 * a ≤ T) (hij : i ≤ j) (hj : j ≤ i + 4) :
    uu a (tj T j) ≤ 2 * uu a (tj T i) := by
  have h1 := one_le_uu ha (tj_nonneg T i)
  have hd : uu a (tj T j) - uu a (tj T i) ≤ 1 := by
    unfold uu tj
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    have : ((j : ℝ) - i) ≤ 4 := by
      have : (j : ℝ) ≤ i + 4 := by exact_mod_cast hj
      linarith
    have e : 1 + a * (j / T) - (1 + a * (i / T)) = a * ((j - i) / T) := by ring
    rw [e]
    have hji : 0 ≤ ((j : ℝ) - i) := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    calc a * ((j - i) / T) ≤ a * (4 / T) := by gcongr
      _ = 4 * a / T := by ring
      _ ≤ 1 := by rw [div_le_one hTr]; exact hTa
  linarith

lemma c1s_step {T : ℕ} (hT : 0 < T) (j : ℕ) :
    2 * |angle a (tj T (j + 1)) - angle a (tj T j)| ≤ c1s a T j / T := by
  rw [tj_succ hT]
  have h1 := angle_diff_le a (tj T j) (tj T j + 1 / T)
  have h2 := sched_step_nonneg ha (tj_nonneg T j) (by positivity : (0 : ℝ) ≤ 1 / T)
  have h3 := sched_step_le ha (tj_nonneg T j) (by positivity : (0 : ℝ) ≤ 1 / T)
  rw [abs_of_nonneg h2] at h1
  have e : c1s a T j / T = 4 * (2 * rho a * (1 / T) / uu a (tj T j) ^ 3) := by
    unfold c1s; ring
  rw [e]; linarith

end Real

end

end QCertBench.CASQLSP
