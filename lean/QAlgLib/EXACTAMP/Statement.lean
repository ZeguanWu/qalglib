import QAlgLib.CTMODEL.Statement
import QAlgLib.QSVT.Statement
import QAlgLib.FLAGGED.SingleQubitCliffordT

/-!
# EXACTAMP: exact amplitude amplification by singular value transformation (statement)

Item `EXACTAMP` (`items/EXACTAMP/ITEM.md`), library block `exactamp` (wave 12), family `USYN`, an
input of Yuan–Zhang–Zi Theorem I.1 (block `yzzusyn`). This file defines and states; it proves
nothing. Every definition below is part of the frozen statement.

## Source (read on rendered pages on 2026-12-08, restated here in our words)

P. Yuan, S. Zhang and W. Zi, arXiv:2608.17846v2 (registry key `arxiv:2608.17846`, library label
`YZZ26`), §V A (pp. 6–8), §V B (p. 8), Appendix A (p. 13). Their `[28]` is Gilyén, Su, Low and Wiebe
(`GSLW`, arXiv:1806.01838).

* **Lemma A.1**, p. 13, cited from GSLW. Let `Q ≥ 1` and let `p₀ ∈ ℝ[x]` have degree `Q`, parity
  `Q mod 2` and `|p₀| ≤ 1` on `[−1, 1]`. Then some `P ∈ ℂ[x]` of degree `Q` has `Re P = p₀` and
  (1) parity `Q mod 2`, (2) `|P| ≤ 1` on `[−1, 1]`, (3) `|P| ≥ 1` on `(−∞, −1] ∪ [1, ∞)`,
  (4) `P(ix)P*(ix) ≥ 1` for all real `x` if `Q` is even.
* **Lemma V.1**, p. 6 (restated as **Lemma A.2**, p. 13). For every `0 < c ≤ 1` there are an odd
  integer `Q = Θ(1/c)` and `P ∈ ℂ[x]` of degree `Q` with the four properties of Lemma A.1 and
  `P(c) = 1`. The proof gives `1/c ≤ Q ≤ π/(2c) + 2` (A3).
* **The sequence (72)**, p. 7, with `Π = JJ†` (70) and the product in increasing `j`:
  `U_Φ = e^{iφ₁(2Π−I)} Ŵ ∏_{j=1}^{(Q−1)/2} e^{iφ_{2j}(2Π−I)} Ŵ† e^{iφ_{2j+1}(2Π−I)} Ŵ`.
  The factors `e^{iφ_j(2Π−I)}` are the signal rotations. (71)–(74): if `J†ŴJ = cV` and `V` is
  unitary, then `U_Φ J = JV`.
* **Lemma V.2**, p. 7. Let `𝒲` be unitary, `J` an isometry, `A = J†𝒲J` (75), `V` unitary,
  `‖A − cV‖ ≤ δ`, `0 < c ≤ 1` and `δ < c/2` (76). Then there is a unitary `𝒜` that uses `Q = Θ(1/c)`
  calls in total, alternating between `𝒲` and `𝒲†`, and `O(Q)` signal rotations, such that
  `A_amp := J†𝒜J` (77) has `‖A_amp − V‖ = O(Q²δ)` (78). If `Q²δ = O(1)`, then
  `‖𝒜J − JV‖ = O(Q√δ)` (79). If `δ = 0`, then `𝒜` implements `V` exactly and all signal ancillas
  return to zero. The proof takes `P` from Lemma V.1 and for `𝒜` the sequence (72) with `𝒲` in place
  of `Ŵ`. It gives `‖A_amp − V‖ ≤ 3Q²δ` (89) and, with `e = ‖A_amp − V‖`,
  `‖𝒜J − JV‖ ≤ e + √(2e)` (94).
* **Lemma V.3**, p. 8, about an alternating sequence that contains `M` known signal rotations
  `e^{iφ₁(2Π−I)}, …, e^{iφ_M(2Π−I)}`: "They can be implemented total error at most `η`", with
  `O(M[a + log(M/η)])` `T` gates (96) and `O(a)` ancillas. The proof: `Π = |0^a⟩⟨0^a|`; by GSLW a
  signal rotation is two `O(a)`-qubit Toffoli gates and one `Rz` gate; the Toffoli gates are exact
  with `O(a)` `T` gates and ancillas; each `Rz` gate is approximated to error `η/M` with
  `O(log(M/η))` `T` gates by Lemma II.5; the `M` errors add up to `η`.

## How the statement reads it (each point is a reading choice in `ITEM.md`)

* **Constants.** Every `Θ` and `O` is the bound that the printed proof gives: (A3) for
  `Q = Θ(1/c)`, `3Q²δ` (89) for (78), and (94) for (79). For (79) itself, the condition `Q²δ = O(1)`
  is "for every `κ` with `Q²δ ≤ κ`", with the constant `3√κ + √6` that (89) and (94) give.
* **Order of choice in Lemma V.2.** `Q`, `P` and the angles `Φ` depend on `c` only. They are chosen
  before the spaces, `𝒲`, `J`, `V` and `δ`, as the printed proof does: `P` comes from Lemma V.1, and
  `Φ` from `P`.
* **`𝒜` is the sequence (72).** `ampWord Φ` is (72) as a list of letters, and the operator `𝒜` and
  the counts of calls and rotations come from that list.
* **Spaces.** In Lemma V.2, `J : H → K` is any isometry between finite-dimensional complex inner
  product spaces, with the operator norm. In Lemma V.3, as in §V, `K` is `n` data qubits and `a ≥ 1`
  signal ancillas (`a := r + 1 + a_work`, p. 6), and `J` is YZZ26's `J₀` (p. 2), `|x⟩ ↦ |x⟩|0^a⟩`.
* **What Lemma V.3 implements.** Each rotation angle `φ` gets a Clifford+T program `R φ` on the
  `n + a` qubits and `m` clean ancillas shared by all rotations. The alternating sequence with these
  programs in place of the rotations, and with the exact calls to `𝒲` and `𝒲†`, implements the
  alternating sequence to error `η` in the sense of YZZ26 Definition II.1 (item `CTMODEL`'s
  `ImplementsWithin`). The `T` gates counted are those of the rotations. The programs depend on the
  angles, which are known, and not on `𝒲`.
* **Range of `η`.** `0 < η < M`, where the proof can apply Lemma II.5 with error `η/M < 1`; `M ≥ 1`.
* **Lemma II.5 is flagged** "proof not found yet" (owner decision of 2026-12-07,
  `items/FLAGGED_RESULTS.md`): Lemma V.3 takes `FLAGGED.SingleQubitCliffordTApprox` as an explicit
  hypothesis. The other three claims do not use it.

(67)–(69) are about the unitary `W` of §IV (block `yzzusyn`): `c := 1/ρ`, then `c ≤ 1` because `W`
is unitary, and `Q = O(d)` because `ρ ≤ d`. They belong to `yzzusyn` and are not claims of this
item.

Auto-approved 2026-12-08 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.EXACTAMP

open Polynomial Matrix QAlgLib.CIRCUIT
open QAlgLib.CTMODEL (Program progOp tCount ImplementsWithin pad)
open QAlgLib.QSPCHAR (HasParity IsRePart)
open QAlgLib.QSPREAL (Achieves Requirements)
open QAlgLib.QSVT (phaseOp phaseAt)

noncomputable section

universe u

/-! ### The response polynomial (Lemmas A.1, A.2 = V.1) -/

/-- **YZZ26 Lemma A.1** (from GSLW), as printed: a real `p₀` of degree `Q ≥ 1` and parity `Q mod 2`
with `|p₀| ≤ 1` on `[−1, 1]` is the real part of some `P ∈ ℂ[x]` of degree `Q` with the four
properties (item `QSPREAL`'s `Requirements Q P`: degree exactly `Q`, parity, `|P| ≤ 1` on `[−1, 1]`,
`|P| ≥ 1` outside, and `P(ix)P*(ix) ≥ 1` on `ℝ` if `Q` is even). -/
def LemmaA1 : Prop :=
  ∀ (Q : ℕ), 1 ≤ Q → ∀ p₀ : ℝ[X], p₀.natDegree = Q → HasParity p₀ (Q : ℤ) →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p₀.eval x| ≤ 1) →
    ∃ P : ℂ[X], IsRePart p₀ P ∧ Requirements Q P

/-- `Q` and `P` are as in **YZZ26 Lemma V.1** for the point `c`: `Q` is odd, `1/c ≤ Q ≤ π/(2c) + 2`
(A3), `P` has degree `Q` and the four properties of Lemma A.1, and `P(c) = 1`. -/
def IsResponse (c : ℝ) (Q : ℕ) (P : ℂ[X]) : Prop :=
  Odd Q ∧ 1 / c ≤ (Q : ℝ) ∧ (Q : ℝ) ≤ Real.pi / (2 * c) + 2 ∧
    Requirements Q P ∧ P.eval (c : ℂ) = 1

/-- **YZZ26 Lemma V.1 = Lemma A.2**, with `Q = Θ(1/c)` as in (A3). -/
def LemmaV1 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 → ∃ (Q : ℕ) (P : ℂ[X]), IsResponse c Q P

/-! ### Alternating sequences -/

/-- A letter of a sequence: a call to `𝒲`, a call to `𝒲†`, or a signal rotation `e^{iφ(2Π−I)}`. -/
inductive Letter : Type
  /-- A call to `𝒲`. -/
  | W : Letter
  /-- A call to `𝒲†`. -/
  | Wdag : Letter
  /-- The signal rotation with angle `φ`. -/
  | rot (φ : ℝ) : Letter

/-- The letter is a call to `𝒲` or `𝒲†`. -/
def Letter.isCall : Letter → Bool
  | .W => true
  | .Wdag => true
  | .rot _ => false

/-- The angle of a signal rotation. -/
def Letter.angle? : Letter → Option ℝ
  | .rot φ => some φ
  | _ => none

/-- The calls of a sequence, in order. -/
def calls (w : List Letter) : List Letter :=
  w.filter Letter.isCall

/-- The angles of the signal rotations of a sequence, in order. -/
def angles (w : List Letter) : List ℝ :=
  w.filterMap Letter.angle?

/-- **An alternating sequence**: signal rotations alternate with calls, and the calls alternate
between `𝒲` and `𝒲†`. -/
def IsAlternating (w : List Letter) : Prop :=
  w.IsChain (fun x y => x.isCall ≠ y.isCall) ∧ (calls w).IsChain (· ≠ ·)

/-- The value of a letter: `𝒲`, its adjoint, or `rot φ` for the signal rotation with angle `φ`. -/
def Letter.val {A : Type*} [Star A] (W : A) (rot : ℝ → A) : Letter → A
  | .W => W
  | .Wdag => star W
  | .rot φ => rot φ

/-- The operator of a sequence: the product of its letters' values in the order written. -/
def seqOp {A : Type*} [Monoid A] [Star A] (W : A) (rot : ℝ → A) (w : List Letter) : A :=
  (w.map (Letter.val W rot)).prod

/-- **YZZ26 (72)** as a list of letters, in the order written:
`e^{iφ₁(2Π−I)} 𝒲 ∏_{j=1}^{(Q−1)/2} e^{iφ_{2j}(2Π−I)} 𝒲† e^{iφ_{2j+1}(2Π−I)} 𝒲`, where Lean's `i` is
`j − 1` and `phaseAt Φ j` is the source's `φ_j`. It depends on the angles only. -/
def ampWord {Q : ℕ} (Φ : Fin Q → ℝ) : List Letter :=
  [.rot (phaseAt Φ 1), .W] ++
    (List.range ((Q - 1) / 2)).flatMap fun i =>
      [.rot (phaseAt Φ (2 * (i + 1))), .Wdag, .rot (phaseAt Φ (2 * (i + 1) + 1)), .W]

/-! ### Lemma V.2 -/

section Amplify

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The amplified unitary `𝒜` of Lemma V.2: (72) with `𝒲` and `Π = JJ†`, the signal rotations being
item `QSVT`'s `phaseOp Π φ = e^{iφ(2Π−I)}`. -/
def ampOp {Q : ℕ} (W : K →L[ℂ] K) (J : H →L[ℂ] K) (Φ : Fin Q → ℝ) : K →L[ℂ] K :=
  seqOp W (phaseOp (J ∘L ContinuousLinearMap.adjoint J)) (ampWord Φ)

end Amplify

/-- **YZZ26 Lemma V.2.** For every `0 < c ≤ 1` there are `Q`, `P` as in Lemma V.1 and angles `Φ`
that achieve `P` (GSLW (14)) such that the sequence (72) is alternating, with `Q` calls and `Q`
signal rotations, and for every unitary `𝒲` on `K`, isometry `J : H → K`, unitary `V` on `H` and
`δ < c/2` with `‖J†𝒲J − cV‖ ≤ δ`, the operator `𝒜` of the same sequence satisfies:
* `𝒜` is unitary;
* (78), with the constant of (89): `‖J†𝒜J − V‖ ≤ 3Q²δ`;
* (94): `‖𝒜J − JV‖ ≤ e + √(2e)` with `e = ‖J†𝒜J − V‖`;
* (79): if `Q²δ ≤ κ`, then `‖𝒜J − JV‖ ≤ (3√κ + √6) Q√δ`;
* if `δ = 0`, then `𝒜J = JV`: `𝒜` implements `V` exactly and the signal ancillas return to zero. -/
def LemmaV2 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 →
    ∃ (Q : ℕ) (P : ℂ[X]) (Φ : Fin Q → ℝ), IsResponse c Q P ∧ Achieves Φ P ∧
      IsAlternating (ampWord Φ) ∧ (calls (ampWord Φ)).length = Q ∧
      (angles (ampWord Φ)).length = Q ∧
      ∀ (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
        (W : K →L[ℂ] K) (J : H →L[ℂ] K) (V : H →L[ℂ] H) (δ : ℝ),
        W ∈ unitary (K →L[ℂ] K) → ContinuousLinearMap.adjoint J ∘L J = 1 →
        V ∈ unitary (H →L[ℂ] H) →
        ‖ContinuousLinearMap.adjoint J ∘L W ∘L J - (c : ℂ) • V‖ ≤ δ → δ < c / 2 →
        ampOp W J Φ ∈ unitary (K →L[ℂ] K) ∧
        ‖ContinuousLinearMap.adjoint J ∘L ampOp W J Φ ∘L J - V‖ ≤ 3 * (Q : ℝ) ^ 2 * δ ∧
        ‖ampOp W J Φ ∘L J - J ∘L V‖ ≤
          ‖ContinuousLinearMap.adjoint J ∘L ampOp W J Φ ∘L J - V‖ +
            √(2 * ‖ContinuousLinearMap.adjoint J ∘L ampOp W J Φ ∘L J - V‖) ∧
        (∀ κ : ℝ, (Q : ℝ) ^ 2 * δ ≤ κ →
          ‖ampOp W J Φ ∘L J - J ∘L V‖ ≤ (3 * √κ + √6) * ((Q : ℝ) * √δ)) ∧
        (δ = 0 → ampOp W J Φ ∘L J = J ∘L V)

/-! ### Lemma V.3 -/

/-- **YZZ26 (95)**, the signal rotation `e^{iφ(2Π−I)}` on `n` data qubits and `a` signal ancillas,
with `Π = JJ†` the projector onto the states whose `a` signal ancillas are all zero (70), and
`J = EXACTUNIV.J n a : |x⟩ ↦ |x⟩|0^a⟩`. -/
def signalRot (n a : ℕ) (φ : ℝ) : Op (n + a) :=
  NormedSpace.exp
    (((φ : ℂ) * Complex.I) • ((2 : ℂ) • (EXACTUNIV.J n a * (EXACTUNIV.J n a)ᴴ) - 1))

/-- **YZZ26 Lemma V.3**, for an alternating sequence `w` with `M ≥ 1` signal rotations on `n` data
qubits and `a ≥ 1` signal ancillas, and `0 < η < M`. There are `m ≤ C a` clean ancillas and a
Clifford+T program `R φ` for each angle `φ`, depending on `w` and `η` and not on `𝒲`, such that
* the programs of the `M` rotations have at most `C · M(a + log₂(M/η))` `T` gates in total (96);
* for every unitary `𝒲` on the `n + a` qubits, the sequence `w` with `R φ` in place of each signal
  rotation, and `𝒲`, `𝒲†` acting on the `n + a` qubits, implements the sequence `w` to error `η`.
The constant `C` is chosen first. -/
def LemmaV3 : Prop :=
  ∃ C : ℝ, ∀ (n a M : ℕ) (w : List Letter) (η : ℝ), 1 ≤ a → 1 ≤ M →
    IsAlternating w → (angles w).length = M → 0 < η → η < M →
    ∃ (m : ℕ) (R : ℝ → Program ((n + a) + m)),
      (m : ℝ) ≤ C * a ∧
      ((((angles w).map fun φ => tCount (R φ)).sum : ℕ) : ℝ) ≤
        C * (M * (a + Real.logb 2 (M / η))) ∧
      ∀ W ∈ unitaryGroup (Qubits (n + a)) ℂ,
        ImplementsWithin
          (seqOp (pad (Nat.le_add_right (n + a) m) W) (fun φ => progOp (R φ)) w)
          (seqOp W (signalRot n a) w) η

/-! ### The statement -/

/-- **The statement of item `EXACTAMP`**: YZZ26 Lemma A.1, Lemma V.1 (= A.2), Lemma V.2, and Lemma
V.3 under the flagged hypothesis for Lemma II.5. -/
def Statement : Prop :=
  LemmaA1 ∧ LemmaV1 ∧ LemmaV2.{u} ∧ (FLAGGED.SingleQubitCliffordTApprox → LemmaV3)

end

end QAlgLib.EXACTAMP
