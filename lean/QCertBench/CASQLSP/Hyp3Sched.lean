import QCertBench.CASQLSP.VwBounds2
import QCertBench.CASQLSP.SchedBounds

/-!
# CASQLSP: CAS22 Theorem 3's hypotheses for the walk along the schedule

Steps `j = 0, …, T` at times `t_j = j/T`, angles `φ_j = angle a t_j`, and
* `c₁(n) = 8ρ/u(t_n)³`, `c₂(n) = (24ρa + 160ρ²)/u(t_n)⁴` (`c1s`, `c2s`);
* `Δ(n) = 1/(2u(t_{min(n+2, T)})²)` (`gaps`), a lower bound for the gap of `H(s)` over the steps
  `n, n+1, n+2`, which is also a gap of the walk (CAS22 App. F: "the arcsine can only increase the
  gap").
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- `t_j = j/T`. -/
def tj (T j : ℕ) : ℝ := (j : ℝ) / T

/-- The angles `φ_j`. -/
def phis (a : ℝ) (T : ℕ) : ℕ → ℝ := fun j => angle a (tj T j)

/-- `c₁(n) = 8ρ/u(t_n)³`. -/
def c1s (a : ℝ) (T : ℕ) : ℕ → ℝ := fun n => 8 * rho a / uu a (tj T n) ^ 3

/-- `c₂(n) = (24ρa + 160ρ²)/u(t_n)⁴`. -/
def c2s (a : ℝ) (T : ℕ) : ℕ → ℝ := fun n => (24 * rho a * a + 160 * rho a ^ 2) / uu a (tj T n) ^ 4

/-- `Δ(n) = 1/(2u(t_{min(n+2,T)})²)`. -/
def gaps (a : ℝ) (T : ℕ) : ℕ → ℝ := fun n => 1 / (2 * uu a (tj T (min (n + 2) T)) ^ 2)

lemma tj_nonneg (T j : ℕ) : 0 ≤ tj T j := by unfold tj; positivity

lemma tj_succ {T : ℕ} (hT : 0 < T) (j : ℕ) : tj T (j + 1) = tj T j + 1 / T := by
  unfold tj; push_cast; field_simp

lemma tj_succ2 {T : ℕ} (hT : 0 < T) (j : ℕ) : tj T (j + 2) = tj T j + 2 * (1 / T) := by
  unfold tj; push_cast; field_simp

lemma tj_le_one {T j : ℕ} (hT : 0 < T) (h : j ≤ T) : tj T j ≤ 1 := by
  unfold tj; rw [div_le_one (by exact_mod_cast hT)]; exact_mod_cast h

lemma tj_mono {T i j : ℕ} (h : i ≤ j) : tj T i ≤ tj T j := by
  unfold tj; gcongr

variable {s n : ℕ}

lemma embed_sub' {k N : ℕ} (w : Fin k ↪ Fin N) (A B : Op k) : embed w (A - B) = embed w A - embed w B := by
  rw [sub_eq_add_neg, embed_add, ← neg_one_smul ℂ B, embed_smul, neg_one_smul, ← sub_eq_add_neg]

lemma norm_Rw_le : ‖(Rw s n)‖ ≤ 1 := norm_le_one_of_inv Rz_ct Rz_sq

/-- The walk's first difference is at most `2|Δφ|`. -/
lemma walk_diff1 {UA : Op (s + n)} {b' : State n} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (hb : ‖b'‖ = 1) (φ : ℕ → ℝ) (j : ℕ) :
    ‖walk (Rw s n) (Vw UA b' φ) (j + 1) - walk (Rw s n) (Vw UA b' φ) j‖ ≤ 2 * |φ (j + 1) - φ j| := by
  simp only [walk, Vw]
  rw [← mul_sub, ← embed_sub']
  calc ‖Rw s n * embed (sig s n) (Unest UA (Bp s b') (φ (j + 1)) - Unest UA (Bp s b') (φ j))‖
      ≤ ‖Rw s n‖ * ‖embed (sig s n) (Unest UA (Bp s b') (φ (j + 1)) - Unest UA (Bp s b') (φ j))‖ :=
        norm_mul_le _ _
    _ ≤ 1 * ‖Unest UA (Bp s b') (φ (j + 1)) - Unest UA (Bp s b') (φ j)‖ :=
        mul_le_mul norm_Rw_le (norm_embed_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (2 * |φ (j + 1) - φ j|) := by gcongr; exact norm_Unest_diff hUA hb _ _
    _ = _ := one_mul _

/-- The walk's second difference. -/
lemma walk_diff2 {UA : Op (s + n)} {b' : State n} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (hb : ‖b'‖ = 1) (φ : ℕ → ℝ) (j : ℕ) :
    ‖(walk (Rw s n) (Vw UA b' φ) (j + 2) - walk (Rw s n) (Vw UA b' φ) (j + 1)) -
        (walk (Rw s n) (Vw UA b' φ) (j + 1) - walk (Rw s n) (Vw UA b' φ) j)‖ ≤
      2 * |φ (j + 2) - 2 * φ (j + 1) + φ j| + 3 * ((φ (j + 2) - φ (j + 1)) ^ 2 + (φ (j + 1) - φ j) ^ 2) := by
  simp only [walk, Vw]
  rw [← mul_sub, ← mul_sub, ← mul_sub, ← embed_sub', ← embed_sub', ← embed_sub']
  calc _ ≤ ‖Rw s n‖ * ‖embed (sig s n) ((Unest UA (Bp s b') (φ (j + 2)) - Unest UA (Bp s b') (φ (j + 1))) -
          (Unest UA (Bp s b') (φ (j + 1)) - Unest UA (Bp s b') (φ j)))‖ := norm_mul_le _ _
    _ ≤ 1 * ‖(Unest UA (Bp s b') (φ (j + 2)) - Unest UA (Bp s b') (φ (j + 1))) -
          (Unest UA (Bp s b') (φ (j + 1)) - Unest UA (Bp s b') (φ j))‖ :=
        mul_le_mul norm_Rw_le (norm_embed_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (2 * |φ (j + 2) - 2 * φ (j + 1) + φ j| +
          3 * ((φ (j + 2) - φ (j + 1)) ^ 2 + (φ (j + 1) - φ j) ^ 2)) := by
        gcongr; exact norm_Unest_diff2 hUA hb _ _ _
    _ = _ := one_mul _

end

end QCertBench.CASQLSP
