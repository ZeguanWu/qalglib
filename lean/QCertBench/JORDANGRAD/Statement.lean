import QCertBench.JORDANGRAD.Defs

/-!
# JORDANGRAD: Jordan's quantum gradient algorithm (statement)

Item `JORDANGRAD` (`items/JORDANGRAD/ITEM.md`), library block `jordangrad`. The definitions are in
`QCertBench.JORDANGRAD.Defs`, whose header records the model; the circuit and measurement model is
CIRCUIT's (accepted), the box is one of AA's query model (accepted), the QFT circuit is QFT's
(accepted), the median is MEDIAN's (accepted). This file states; it proves nothing.
`QCertBench.JORDANGRAD.Main` states `statement : Statement`, which step 3 proves.

## Target

A. Gilyén, S. Arunachalam, N. Wiebe, arXiv:1711.00465v3 (`GAW17`), **Theorem 21**, query statement,
with Definitions 17–18, Claim 19, Algorithm 2 and Lemma 20 (§5.2, pp. 24–27). Formulas were checked
against rendered PDF pages on 2026-11-01.

* `Grid`: Def. 17, `G_n` has `2^n` points, inside `(-1/2, 1/2)`.
* `Claim19`: Def. 18 and its inverse (Algorithm 2 line 3) on basis states, unitarity, and Claim 19
  with the sign of the printed `U` corrected (`ITEM.md`, issue JG-1).
* `IdealProduct`, `IdealReadout`, `Closeness`, `Perturbation`: the steps of Lemma 20's proof (and of
  AGGW22 Lemma 8's): the product form of `|ψ⟩`; Pr ≤ 1/6 at `4/N` and ≤ 1/4 at `3/N`; `‖φ-ψ‖² ≤
  1/441 + 1/250 < 1/144`; a change of state by `η` changes the probability of any event by at most
  `η`.
* `Run`: the state after line 2 is `|φ⟩`; the final state is `QFT^{-1}` on each register of it.
* `Lemma20`: GAW17 Lemma 20. `CoreLemma8`: AGGW22 Lemma 8, for comparison and for `aggwtomo`.
* `Params`, `Theorem21`: GAW17 Theorem 21, query statement, explicit `∃ C` first.
* `Cost`: one forward query per run, from the program; other gates counted apart.
* `MedianValue`: the concrete median is one in MEDIAN's sense.
* `JordanKickback`: Jor04's adder black box with kickback, the exact computation only.

## Not stated (see `ITEM.md`)

* Theorem 21's gate complexity (issue JG-3): its proof cites an approximate QFT without analysing
  the approximation error, which Lemma 20's exact analysis does not cover, and a sorting circuit.
* The general-`κ` tail `Pr[|k_i - g_i| > κ/N] ≤ 1/(2(κ-1))` of Lemma 20's proof (only `κ = 3, 4` are
  needed; issue JG-2).
* Jordan's one-query claim for smooth `f` with fixed-point oracles (issue GRAD-1): an estimate in
  the letter, not a theorem.
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix MeasureTheory

noncomputable section

/-- **GAW17 Def. 17.** `G_n` has `2^n` distinct points (the labels are in bijection with them), all
in `(-1/2, 1/2)`. -/
def Grid : Prop :=
  ∀ n : ℕ, Function.Injective (gridPt (n := n)) ∧
    ∀ b : Qubits n, -(1 / 2) < gridPt b ∧ gridPt b < 1 / 2

/-- **GAW17 Def. 18, Algorithm 2 line 3, Claim 19.** `QFT_{G_n}` acts as Def. 18 prints and is
unitary; its adjoint acts as line 3 prints; `QFT_{G_n} = e^{iθ_n} D QFT_n D`, where `D` is the diagonal
of `e^{-2πi a j}`; the layer of `n` phase gates is `D†`; so the circuit `gridIQFT n` is
`e^{iθ_n} QFT_{G_n}^{-1}`. -/
def Claim19 : Prop :=
  ∀ n : ℕ,
    qftG n ∈ unitaryGroup (Qubits n) ℂ ∧
    (∀ x : Qubits n, act (qftG n) (ket x) = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ • ∑ k : Qubits n,
      Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt x * gridPt k : ℝ) : ℂ)) • ket k) ∧
    (∀ x : Qubits n, act (qftG n)ᴴ (ket x) = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ • ∑ k : Qubits n,
      Complex.exp (-(2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt x * gridPt k : ℝ) : ℂ))) •
        ket k) ∧
    qftG n = Complex.exp ((gridAngle n : ℂ) * Complex.I) • (gridD n * qftOp n * gridD n) ∧
    Circuit.eval (fun _ g => g.mat) (gridPhases n) = (gridD n)ᴴ ∧
    Circuit.eval (fun _ g => g.mat) (gridIQFT n) =
      Complex.exp ((gridAngle n : ℂ) * Complex.I) • (qftG n)ᴴ

/-- **GAW17 Lemma 20's proof, first displays.** The ideal state is the product
`e^{2πiNc} ⨂_i N^{-1/2} ∑_{x_i} e^{2πiN g_i x_i}|x_i⟩`; `QFT^{-1}` on each register acts factor by
factor; and on one factor it gives `N^{-1} ∑_{x, k} e^{2πiN x (g_i - k)}|k⟩`. -/
def IdealProduct : Prop :=
  (∀ (d n : ℕ) (c : ℝ) (g : Fin d → ℝ),
    uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c)) =
      Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * c : ℝ) : ℂ)) •
        regProd fun i => regIdeal n (g i)) ∧
  (∀ (d n : ℕ) (M : Op n) (v : Fin d → State n),
    act (onRegisters d M) (regProd v) = regProd fun i => act M (v i)) ∧
  ∀ (n : ℕ) (γ : ℝ), act (qftG n)ᴴ (regIdeal n γ) = ∑ k : Qubits n,
    (((2 : ℂ) ^ n)⁻¹ * ∑ x : Qubits n, Complex.exp
      (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt x * (γ - gridPt k) : ℝ) : ℂ))) • ket k

/-- **The ideal readout.** For `‖g‖_∞ ≤ 1/3`, measuring `QFT^{-1}` on each register of the ideal state:
`Pr[|k_i - g_i| > 4/N] ≤ 1/6` (GAW17 Lemma 20's proof, `κ = 4`) and `Pr[|k_i - g_i| > 3/N] ≤ 1/4`
(AGGW22 Lemma 8's proof). -/
def IdealReadout : Prop :=
  ∀ (d n : ℕ) (c : ℝ) (g : Fin d → ℝ), ‖g‖ ≤ 1 / 3 → ∀ i : Fin d,
    eventProb (act (onRegisters d (qftG n)ᴴ)
        (uniformPhase fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c)))
      (fun a => 4 / 2 ^ n < |gridVec a i - g i|) ≤ 1 / 6 ∧
    eventProb (act (onRegisters d (qftG n)ᴴ)
        (uniformPhase fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c)))
      (fun a => 3 / 2 ^ n < |gridVec a i - g i|) ≤ 1 / 4

/-- **GAW17 Lemma 20's proof, last display.** If `|f(x) - g·x - c| ≤ 1/(42πN)` for all but a `1/1000`
fraction of the points, then `‖|φ⟩ - |ψ⟩‖² ≤ 1/441 + 1/250 < 1/144`. -/
def Closeness : Prop :=
  (1 : ℝ) / 441 + 1 / 250 < 1 / 144 ∧
  ∀ (d n : ℕ) (c : ℝ) (g : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ),
    AllButFraction (fun a : Qubits (d * n) =>
      |f (gridVec a) - g ⬝ᵥ gridVec a - c| ≤ 1 / (42 * Real.pi * 2 ^ n)) →
    ‖uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * f (gridVec a)) -
      uniformPhase (fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a + c))‖ ^ 2 ≤
        1 / 441 + 1 / 250

/-- **GAW17 Lemma 20's proof, (22); AGGW22 Lemma 8's proof, "changes by at most".** For unit states,
the probability of any event changes by at most the distance of the states. -/
def Perturbation : Prop :=
  ∀ (d n : ℕ) (χ χ' : State (d * n)) (E : Qubits (d * n) → Prop) [DecidablePred E],
    ‖χ‖ = 1 → ‖χ'‖ = 1 → |eventProb χ E - eventProb χ' E| ≤ ‖χ - χ'‖

/-- **GAW17 Algorithm 2.** With the box `|a⟩ ↦ e^{2πiθ(a)}|a⟩`, the state after line 2 is
`N^{-d/2} ∑_a e^{2πiθ(a)}|a⟩`, and the final state is `QFT_{G_n}^{-1}` on each register of it, up to a
global phase; so the outcome law is the Born rule on the printed state. -/
def Run : Prop :=
  ∀ (d n : ℕ) (W : Op (d * n)) (θ : Qubits (d * n) → ℝ), IsPhaseBox W θ →
    (hLayer d n ++ oracleCall d n).run (fun _ => W) (ket 0) = uniformPhase θ ∧
    finalState d n W = Complex.exp (((d : ℝ) * gridAngle n : ℝ) * Complex.I) •
      act (onRegisters d (qftG n)ᴴ) (uniformPhase θ) ∧
    ∀ a, outcomeProb d n W a = measureProb (act (onRegisters d (qftG n)ᴴ) (uniformPhase θ)) a

/-- **GAW17 Lemma 20.** Let `N = 2^n`, `c ∈ ℝ` and `‖g‖_∞ ≤ 1/3`. If `f : G_n^d → ℝ` has
`|f(x) - g·x - c| ≤ 1/(42πN)` for all but a `1/1000` fraction of the points, and the box is the
modified phase oracle `|x⟩ ↦ e^{2πi 2^n f(x)}|x⟩`, then the output of Algorithm 2 has
`Pr[|k_i - g_i| > 4/N] ≤ 1/3` for every `i`. -/
def Lemma20 : Prop :=
  ∀ (d n : ℕ) (c : ℝ) (g : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (W : Op (d * n)),
    ‖g‖ ≤ 1 / 3 →
    AllButFraction (fun a : Qubits (d * n) =>
      |f (gridVec a) - g ⬝ᵥ gridVec a - c| ≤ 1 / (42 * Real.pi * 2 ^ n)) →
    IsPhaseBox W (fun a => (2 : ℝ) ^ n * f (gridVec a)) →
    ∀ i : Fin d, eventProb (finalState d n W) (fun a => 4 / 2 ^ n < |gridVec a i - g i|) ≤ 1 / 3

/-- **AGGW22 Lemma 8** (the core of Jordan's algorithm). Let `N = 2^n` and `‖g‖_∞ ≤ 1/3`. If a unit
state `|ψ⟩` has `‖QFT^{-1}|ψ⟩ - QFT^{-1} N^{-d/2} ∑_x e^{2πiN g·x}|x⟩‖ ≤ 1/12` (`QFT^{-1}` on each
register), then measuring `QFT^{-1}|ψ⟩` gives `Pr[|k_i - g_i| > 3/N] ≤ 1/3` for every `i`. -/
def CoreLemma8 : Prop :=
  ∀ (d n : ℕ) (g : Fin d → ℝ) (ψ : State (d * n)), ‖g‖ ≤ 1 / 3 → ‖ψ‖ = 1 →
    ‖act (onRegisters d (qftG n)ᴴ) ψ - act (onRegisters d (qftG n)ᴴ)
      (uniformPhase fun a : Qubits (d * n) => (2 : ℝ) ^ n * (g ⬝ᵥ gridVec a))‖ ≤ 1 / 12 →
    ∀ i : Fin d,
      eventProb (act (onRegisters d (qftG n)ᴴ) ψ) (fun a => 3 / 2 ^ n < |gridVec a i - g i|) ≤ 1 / 3

/-- **GAW17 Theorem 21, the bit counts.** For `r, ε > 0` and `ε < M`, `n = n_ε + n_M` is a positive
integer (at least `4`), `4/(rε) ≤ N_ε < 8/(rε)` and `3rM ≤ N_M`. -/
def Params : Prop :=
  ∀ r ε M : ℝ, 0 < r → 0 < ε → ε < M →
    ((gridBits r ε M : ℕ) : ℤ) = nEps r ε + nMag r M ∧ 4 ≤ gridBits r ε M ∧
    4 / (r * ε) ≤ (2 : ℝ) ^ nEps r ε ∧ (2 : ℝ) ^ nEps r ε < 8 / (r * ε) ∧
    3 * r * M ≤ (2 : ℝ) ^ nMag r M

/-- **GAW17 Theorem 21, query statement.** A constant `C` is chosen first. For every `d ≥ 1`, `r, ρ > 0`
and `0 < ε < M`, and every number of runs `t ≥ C log(d/ρ)` (with `⌈C log(d/ρ)⌉` one such number,
which is `O(log(d/ρ))` once `d/ρ ≥ 2`), the program with `n = n_ε + n_M` qubits per register, fixed
from these numbers, makes `t` queries in `t` runs. And for every `c`, `y`, `‖g‖_∞ ≤ M`, every `f` with
`|f(y + rx) - g·rx - c| ≤ εr/(8·42π)` for all but a `1/1000` fraction of the points `x ∈ G_n^d`, and
every phase oracle `O : |x⟩ ↦ e^{2πi 2^{n_ε} f(y + rx)}|x⟩`: if `Y_j` are `t` independent outcomes of the
program with the box `O`, the coordinate-wise median `g̃` of the rescaled outputs has
`Pr[‖g̃ - g‖_∞ > ε] ≤ ρ`. -/
def Theorem21 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (r ε M ρ : ℝ), 1 ≤ d → 0 < r → 0 < ε → ε < M → 0 < ρ →
    C * Real.log (d / ρ) ≤ jordanReps C d ρ ∧
    (d / ρ ≤ 1 → jordanReps C d ρ = 0) ∧
    (1 ≤ d / ρ → (jordanReps C d ρ : ℝ) ≤ C * Real.log (d / ρ) + 1) ∧
    (2 ≤ d / ρ → (jordanReps C d ρ : ℝ) ≤ (C + 2) * Real.log (d / ρ)) ∧
    ∀ t : ℕ, C * Real.log (d / ρ) ≤ t →
      t * (jordanProgram d (gridBits r ε M)).queries = t ∧
      ∀ (c : ℝ) (y g : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (O : Op (d * gridBits r ε M)),
        ‖g‖ ≤ M →
        AllButFraction (fun a : Qubits (d * gridBits r ε M) =>
          |f (y + r • gridVec a) - g ⬝ᵥ (r • gridVec a) - c| ≤ ε * r / (8 * 42 * Real.pi)) →
        IsPhaseBox O (fun a => (2 : ℝ) ^ nEps r ε * f (y + r • gridVec a)) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Y : Fin t → Ω → Qubits (d * gridBits r ε M)),
          (∀ j, Measurable (Y j)) → ProbabilityTheory.iIndepFun Y P →
          (∀ (j : Fin t) (a : Qubits (d * gridBits r ε M)),
            P.real {ω | Y j ω = a} = outcomeProb d (gridBits r ε M) O a) →
          P.real {ω | ε < ‖jordanEstimate r M (fun j => Y j ω) - g‖} ≤ ρ

/-- **The cost of one run, from the program.** Algorithm 2 makes one query, a forward call of the
box. Its other instructions are elementary gates on at most two qubits: `d n` Hadamards, and for each
register `2n` phase gates and QFT's `n + n(n-1)/2 + ⌊n/2⌋` gates, in all at most `d(n² + 3n)`. This is
the exact-QFT count of this program, not Theorem 21's gate statement (issue JG-3). -/
def Cost : Prop :=
  ∀ d n : ℕ,
    (jordanProgram d n).queries = 1 ∧
    (jordanProgram d n).calls () Call.fwd = 1 ∧
    (∀ i ∈ jordanProgram d n, i.gate.isLeft = true → i.arity ≤ 2) ∧
    Circuit.count (fun _ s => s.isLeft) (jordanProgram d n) =
      d * n + d * (2 * n + (n + n * (n - 1) / 2 + n / 2)) ∧
    Circuit.count (fun _ s => s.isLeft) (jordanProgram d n) ≤ d * (n ^ 2 + 3 * n)

/-- The concrete median of `jordanEstimate` is a median in MEDIAN's sense. -/
def MedianValue : Prop :=
  ∀ (t : ℕ) (x : Fin t → ℝ), 0 < t → MEDIAN.IsMedian x (medianValue x)

/-- **Jor04 p. 1, the adder black box with kickback.** The output register starts as the inverse QFT
of `|1⟩`. For `b(x)` an integer on input `x`, the black box that adds `b(x)` modulo `2^{n_o}` to the
output register maps `(∑_x c_x|x⟩)|Ψ⟩` to `(∑_x c_x e^{2πi b(x)/2^{n_o}}|x⟩)|Ψ⟩` (KICKBACK's family
claim). -/
def JordanKickback : Prop :=
  ∀ (m no : ℕ) (b : Qubits m → ℕ) (c : Qubits m → ℂ),
    (∀ one : Qubits no, toNat one = 1 → ancillaState no = act (qftOp no)ᴴ (ket one)) ∧
    act (KICKBACK.condOp fun x => addOp no (b x)) (tensor (∑ x, c x • ket x) (ancillaState no)) =
      tensor (∑ x, (c x * Complex.exp (2 * Real.pi * Complex.I *
        (((b x : ℝ) / 2 ^ no : ℝ) : ℂ))) • ket x) (ancillaState no)

/-- The statement of item `JORDANGRAD`. -/
def Statement : Prop :=
  Grid ∧ Claim19 ∧ IdealProduct ∧ IdealReadout ∧ Closeness ∧ Perturbation ∧ Run ∧ Lemma20 ∧
    CoreLemma8 ∧ Params ∧ Theorem21 ∧ Cost ∧ MedianValue ∧ JordanKickback

end

end QCertBench.JORDANGRAD
