import QCertBench.DISCADIAB.Steps

/-!
# DISCADIAB: the summation by parts formula (CAS22 Lemma 14, App. C)

An abstract form, for sequences `U^A, W^A, W, V, X, X̃, Y` and fixed `L₀, R₀` (`Q₀, P₀` or `P₀, Q₀`),
with the commutator relation (C1)–(C3) as a hypothesis with a sign `ε` (`ε = −1` for `Q₀ … P₀`, the
case CAS22 print, `ε = +1` for `P₀ … Q₀`):
`∑_{n=1}^l L₀U^A(n)†X(n)U^A(n)R₀Y(n) = −ε(𝓑 − ∑_{n=1}^l (C(n)Y(n) + f(n)DY(n)))` with
`f(n) = L₀U^A(n)†X̃(n+1)U^A(n+1)R₀`, `𝓑 = f(l)Y(l+1) − f(0)Y(1)` (78) and
`C(n) = L₀U^A(n)†([A(n), X̃(n)] + B(n))U^A(n)R₀`, `A = (V† − I)W^A` (39),
`B(n) = DX̃(n)W^A(n) + DW^A(n−1)X̃(n)` (40). With `ε = −1` this is (77)–(79), `Z = T([A, X̃] + B)`.
-/

namespace QCertBench.DISCADIAB

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Abstract

variable (UA WA Wm Vm X Xt Y : ℕ → Matrix ι ι ℂ) (L₀ R₀ : Matrix ι ι ℂ)

/-- `A(n) = (V(n)† − I)W^A(n)`, CAS22 (39). -/
def Aop (n : ℕ) : Matrix ι ι ℂ := (star (Vm n) - 1) * WA n

/-- `B(n) = (X̃(n+1) − X̃(n))W^A(n) + (W^A(n) − W^A(n−1))X̃(n)`, CAS22 (40). -/
def Bop (n : ℕ) : Matrix ι ι ℂ := (Xt (n + 1) - Xt n) * WA n + (WA n - WA (n - 1)) * Xt n

/-- `f(n) = L₀U^A(n)†X̃(n+1)U^A(n+1)R₀`. -/
def fop (n : ℕ) : Matrix ι ι ℂ := L₀ * star (UA n) * Xt (n + 1) * UA (n + 1) * R₀

/-- `C(n) = L₀U^A(n)†([A(n), X̃(n)] + B(n))U^A(n)R₀`. -/
def Cop (n : ℕ) : Matrix ι ι ℂ :=
  L₀ * star (UA n) * ((Aop WA Vm n * Xt n - Xt n * Aop WA Vm n) + Bop WA Xt n) * UA n * R₀

/-- (C4), sandwiched: for `n ≥ 1`,
`L₀U^A(n)†[W^A(n), X̃(n)]U^A(n)R₀ = f(n−1) − f(n) + L₀U^A(n)†B(n)U^A(n)R₀`. -/
theorem comm_WA_eq {n : ℕ} (hn : 1 ≤ n) (hU : UA n = WA (n - 1) * UA (n - 1))
    (hU' : UA (n + 1) = WA n * UA n) (hWA : star (WA (n - 1)) * WA (n - 1) = 1) :
    L₀ * star (UA n) * (WA n * Xt n - Xt n * WA n) * UA n * R₀ =
      fop UA Xt L₀ R₀ (n - 1) - fop UA Xt L₀ R₀ n + L₀ * star (UA n) * Bop WA Xt n * UA n * R₀ := by
  have e1 : star (UA n) * WA (n - 1) = star (UA (n - 1)) := by
    rw [hU, star_mul, mul_assoc, hWA, mul_one]
  unfold fop Bop
  rw [show n - 1 + 1 = n by omega, hU']
  have : L₀ * star (UA n) * (WA n * Xt n - Xt n * WA n) * UA n * R₀ =
      L₀ * (star (UA n) * WA (n - 1)) * Xt n * UA n * R₀ +
        L₀ * star (UA n) * (WA n - WA (n - 1)) * Xt n * UA n * R₀ -
        L₀ * star (UA n) * Xt n * (WA n * UA n) * R₀ := by noncomm_ring
  rw [this, e1]
  noncomm_ring

/-- One step: `L₀U^A(n)†X(n)U^A(n)R₀ = −ε(f(n) − f(n−1) − C(n))` for `n ≥ 1`. -/
theorem step_eq (ε : ℂ) {n : ℕ} (hn : 1 ≤ n) (hU : UA n = WA (n - 1) * UA (n - 1))
    (hU' : UA (n + 1) = WA n * UA n) (hWA : star (WA (n - 1)) * WA (n - 1) = 1)
    (hW : Wm n = star (Vm n) * WA n)
    (hLR : L₀ * star (UA n) * X n * UA n * R₀ =
      ε • (L₀ * star (UA n) * (Wm n * Xt n - Xt n * Wm n) * UA n * R₀)) :
    L₀ * star (UA n) * X n * UA n * R₀ =
      -ε • (fop UA Xt L₀ R₀ n - fop UA Xt L₀ R₀ (n - 1) - Cop UA WA Vm Xt L₀ R₀ n) := by
  rw [hLR]
  have hsplit : Wm n * Xt n - Xt n * Wm n =
      (WA n * Xt n - Xt n * WA n) + (Aop WA Vm n * Xt n - Xt n * Aop WA Vm n) := by
    rw [hW]; unfold Aop; noncomm_ring
  have hc := comm_WA_eq UA WA Xt L₀ R₀ hn hU hU' hWA
  rw [hsplit]
  have : L₀ * star (UA n) * ((WA n * Xt n - Xt n * WA n) +
      (Aop WA Vm n * Xt n - Xt n * Aop WA Vm n)) * UA n * R₀ =
      L₀ * star (UA n) * (WA n * Xt n - Xt n * WA n) * UA n * R₀ +
        L₀ * star (UA n) * (Aop WA Vm n * Xt n - Xt n * Aop WA Vm n) * UA n * R₀ := by
    noncomm_ring
  rw [this, hc]
  rw [show -ε • (fop UA Xt L₀ R₀ n - fop UA Xt L₀ R₀ (n - 1) - Cop UA WA Vm Xt L₀ R₀ n) =
      ε • (fop UA Xt L₀ R₀ (n - 1) - fop UA Xt L₀ R₀ n + Cop UA WA Vm Xt L₀ R₀ n) by
    rw [neg_smul, ← smul_neg]; congr 1; abel]
  congr 1
  unfold Cop
  noncomm_ring

/-- **CAS22 Lemma 14** (abstract): for `l ≥ 0`,
`∑_{n=1}^l L₀U^A(n)†X(n)U^A(n)R₀Y(n) = −ε(f(l)Y(l+1) − f(0)Y(1) − ∑_{n=1}^l (C(n)Y(n) + f(n)DY(n)))`. -/
theorem sum_by_parts (ε : ℂ) (l : ℕ)
    (hU : ∀ n, n ≤ l → UA (n + 1) = WA n * UA n)
    (hWA : ∀ n, n + 1 ≤ l → star (WA n) * WA n = 1)
    (hW : ∀ n, 1 ≤ n → n ≤ l → Wm n = star (Vm n) * WA n)
    (hLR : ∀ n, 1 ≤ n → n ≤ l → L₀ * star (UA n) * X n * UA n * R₀ =
      ε • (L₀ * star (UA n) * (Wm n * Xt n - Xt n * Wm n) * UA n * R₀)) :
    ∑ n ∈ Ico 1 (l + 1), L₀ * star (UA n) * X n * UA n * R₀ * Y n =
      -ε • (fop UA Xt L₀ R₀ l * Y (l + 1) - fop UA Xt L₀ R₀ 0 * Y 1 -
        ∑ n ∈ Ico 1 (l + 1), (Cop UA WA Vm Xt L₀ R₀ n * Y n +
          fop UA Xt L₀ R₀ n * (Y (n + 1) - Y n))) := by
  induction l with
  | zero => simp
  | succ l ih =>
    simp only [Finset.sum_Ico_succ_top (show 1 ≤ l + 1 by omega)]
    rw [ih (fun n hn => hU n (by omega)) (fun n hn => hWA n (by omega))
        (fun n h1 h2 => hW n h1 (by omega)) (fun n h1 h2 => hLR n h1 (by omega))]
    have hs := step_eq UA WA Wm Vm X Xt L₀ R₀ ε (n := l + 1) (by omega)
      (by rw [show l + 1 - 1 = l by omega]; exact hU l (by omega)) (hU (l + 1) le_rfl)
      (by rw [show l + 1 - 1 = l by omega]; exact hWA l le_rfl) (hW (l + 1) (by omega) le_rfl)
      (hLR (l + 1) (by omega) le_rfl)
    rw [hs, show l + 1 - 1 = l by omega]
    simp only [smul_sub, smul_add, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc]
    abel

end Abstract

end QCertBench.DISCADIAB
