import QCertBench.MEDMEANS.Defs
import QCertBench.PAULI.Strings

/-!
# SHADOWS: classical shadows (HKP Theorem 1, Lemma 1, Propositions 2 and 3, Lemmas 3 and 4)

Item `SHADOWS` (`items/SHADOWS/ITEM.md`), library block `shadows`, the target of family SHADOWS. Source:
H.-Y. Huang, R. Kueng, J. Preskill, *Predicting many properties of a quantum system from very few
measurements*, arXiv:2002.08953v2 (`HKP`), Supplementary Information, checked against rendered pages
on 2026-11-10:

* p. 11, Definition 1 (measurement primitive), (S1)–(S5);
* pp. 11–12, Lemma 1 (S6) with the shadow norm (S7);
* p. 13, Theorem 1 (S13)–(S14);
* p. 25, Proposition 2 (S44) with its locality claim;
* p. 26, Lemma 3, Proposition 3 (S51) and Lemma 4 (S52).

Proposition 1 (random Clifford measurements) is not part of this statement: its proof rests on the
3-design property of the Clifford group (S34), which HKP cite to [47, 70, 72] and [33]. It is a scope
exclusion with a cited dependency outside the library (`ITEM.md`).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Measurement primitive** (Definition 1). A finite ensemble: unitaries `U i : Op n` for `i` in a
  finite type `ι`, drawn with probabilities `w i > 0` summing to `1` (`IsEnsemble`), and
  tomographically complete as HKP define it, quantified over density operators (`TomoComplete`).
* **Snapshot** (S1). The record of one measurement is the pair `(i, b)`: the unitary drawn and the
  outcome `b`. Its law `shotLaw U w ρ` gives `(i, b)` the probability `w i ⟨b|U_i ρ U_i†|b⟩`.
* **Channel** (S2). `chan U w X = ∑_i w_i ∑_b ⟨b|U_i X U_i†|b⟩ U_i†|b⟩⟨b|U_i` on all complex
  matrices; `chanInv U w = Function.invFun (chan U w)`, which is the inverse once `chan U w` is a
  bijection (claimed in `ShadowFacts`).
* **Classical shadow** (S3). `shadow U w i b = chanInv U w (U_i†|b⟩⟨b|U_i)`; the single-shot estimate
  is `est U w O (i, b) = Re tr(O shadow)`, real for Hermitian `O`.
* **Shadow norm** (S7). `shadowSq U w O` is the square `‖O‖²_shadow`: the supremum over density
  operators `σ` of `∑_i w_i ∑_b ⟨b|U_i σ U_i†|b⟩ (Re ⟨b|U_i chanInv(O) U_i†|b⟩)²`. For Hermitian `O`
  the entries are real and `Re` changes nothing; the source uses it only for Hermitian `O`.
* **Median of means** (S12). `NK` independent snapshots `ω (k, j)`, `k < K` the group and `j < N` the
  position, under the product law; group means are item MEDMEANS's `groupMean`, and a median is any
  `m` with item MEDIAN's `IsMedian`. Success means every median is within `ε` of `tr(O_i ρ)`, for
  every `i`.
* **Theorem 1's parameters.** `ε, δ ∈ (0, 1]` (the printed `K` and `N` are undefined at `0`); `N` and
  `K` are any naturals at least the printed values (rounded up), with `N > 0`; the `max` over `i` is a
  bound for every `i`; `log` is the natural logarithm.
* **Random Pauli basis** (Proposition 2). Each qubit is measured in the `Z`, `X` or `Y` basis with
  probability `1/3` each: `pauliU s = ⊗_j V_{s_j}` with `V_0 = I`, `V_1 = H`, `V_2 = H S†`, weights
  `3^{-n}`. A uniform single-qubit Clifford `U_j ∈ Cl(2)` gives the same snapshot law and channel; the
  24-element ensemble is the option not taken.
* **Locality.** "`O` acts nontrivially on `k` qubits" is `O = embed v Õ` (item CIRCUIT's `embed`) for
  any embedding `v : Fin k ↪ Fin n` and Hermitian `Õ` on `k` qubits; HKP's `Õ ⊗ I^{⊗(n−k)}` is the
  case of the first `k` wires.
* **Spectral norm.** `specNorm A = ‖Matrix.toEuclideanCLM A‖`, the operator norm on `ℂ^{2^n}`.
* **Lemma 4** uses `chanInv` of the Pauli ensemble where HKP write `(D⁻¹_{1/3})^{⊗k}`; they agree by
  Proposition 2's proof. `lemma4Coeff` is HKP's `f(p, q)`.

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SHADOWS

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI
  QCertBench.MEDIAN QCertBench.MEDMEANS
open scoped ComplexOrder

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]

/-! ## The measurement primitive and the classical shadow (HKP Supplementary §1 A–B) -/

/-- A finite ensemble of unitaries `U i`, drawn with probabilities `w i > 0` summing to `1`. -/
def IsEnsemble (U : ι → Op n) (w : ι → ℝ) : Prop :=
  (∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1

/-- **HKP Definition 1**, tomographic completeness: "for each `σ ≠ ρ` there exist `U ∈ 𝒰` and `b`
such that `⟨b|UσU†|b⟩ ≠ ⟨b|UρU†|b⟩`", for density operators `σ`, `ρ`. -/
def TomoComplete (U : ι → Op n) : Prop :=
  ∀ σ ρ : Op n, IsDensity σ → IsDensity ρ → σ ≠ ρ →
    ∃ i b, (U i * σ * (U i)ᴴ) b b ≠ (U i * ρ * (U i)ᴴ) b b

/-- **HKP Definition 1**, a measurement primitive: a tomographically complete finite ensemble. -/
def IsPrimitive (U : ι → Op n) (w : ι → ℝ) : Prop :=
  IsEnsemble U w ∧ TomoComplete U

/-- Born's rule (S1): `⟨b|U_i ρ U_i†|b⟩`. -/
def bornProb (U : ι → Op n) (ρ : Op n) (i : ι) (b : Qubits n) : ℝ :=
  ((U i * ρ * (U i)ᴴ) b b).re

/-- The snapshot `U_i†|b⟩⟨b|U_i`. -/
def snap (U : ι → Op n) (i : ι) (b : Qubits n) : Op n :=
  (U i)ᴴ * proj b * U i

/-- The measurement channel (S2): `M(X) = 𝔼_i ∑_b ⟨b|U_i X U_i†|b⟩ U_i†|b⟩⟨b|U_i`. -/
def chan (U : ι → Op n) (w : ι → ℝ) (X : Op n) : Op n :=
  ∑ i, ∑ b, ((w i : ℂ) * (U i * X * (U i)ᴴ) b b) • snap U i b

/-- `M⁻¹`: an inverse of `chan U w` (`Function.invFun`), the inverse when `chan U w` is bijective. -/
def chanInv (U : ι → Op n) (w : ι → ℝ) : Op n → Op n :=
  Function.invFun (chan U w)

/-- The classical shadow (S3): `ρ̂ = M⁻¹(U_i†|b⟩⟨b|U_i)`. -/
def shadow (U : ι → Op n) (w : ι → ℝ) (i : ι) (b : Qubits n) : Op n :=
  chanInv U w (snap U i b)

/-- The single-shot estimate (S5): `ô = tr(O ρ̂)` (its real part) for the snapshot `(i, b)`. -/
def est (U : ι → Op n) (w : ι → ℝ) (O : Op n) (p : ι × Qubits n) : ℝ :=
  (O * shadow U w p.1 p.2).trace.re

/-- The law of one snapshot `(i, b)`: probability `w i ⟨b|U_i ρ U_i†|b⟩` (S1). -/
def shotLaw [MeasurableSpace ι] (U : ι → Op n) (w : ι → ℝ) (ρ : Op n) : Measure (ι × Qubits n) :=
  ∑ p, ENNReal.ofReal (w p.1 * bornProb U ρ p.1 p.2) • Measure.dirac p

/-- The squared shadow norm (S7): the supremum over states `σ` of
`𝔼_i ∑_b ⟨b|U_i σ U_i†|b⟩ ⟨b|U_i M⁻¹(O) U_i†|b⟩²`. -/
def shadowSq (U : ι → Op n) (w : ι → ℝ) (O : Op n) : ℝ :=
  sSup ((fun σ => ∑ i, w i * ∑ b, bornProb U σ i b *
    ((U i * chanInv U w O * (U i)ᴴ) b b).re ^ 2) '' {σ | IsDensity σ})

/-- The traceless part `O − tr(O)/2^n I`. -/
def traceless (O : Op n) : Op n :=
  O - (O.trace / 2 ^ n) • 1

/-- The `NK` estimates `tr(O ρ̂_{(k, j)})` of the snapshots `ω (k, j)`. -/
def samples {K N : ℕ} (U : ι → Op n) (w : ι → ℝ) (O : Op n) :
    Fin K → Fin N → (Fin K × Fin N → ι × Qubits n) → ℝ :=
  fun k j ω => est U w O (ω (k, j))

/-! ## The random Pauli basis (HKP Supplementary §5 C) -/

/-- The one-qubit basis changes: `V 0 = I` (the `Z` basis), `V 1 = H` (the `X` basis),
`V 2 = H S†` (the `Y` basis), so that `V_t†|b⟩` runs over the eigenbasis of `Z`, `X`, `Y`. -/
def basisRot : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, hadamardMat, hadamardMat * !![1, 0; 0, -Complex.I]]

/-- The random Pauli basis primitive: `U_s = V_{s_0} ⊗ ⋯ ⊗ V_{s_{n−1}}`. -/
def pauliU (s : Fin n → Fin 3) : Op n :=
  prodOp fun j => basisRot (s j)

/-- Uniform weights `3^{-n}` on the `3^n` basis choices. -/
def pauliW (_ : Fin n → Fin 3) : ℝ :=
  (1 / 3) ^ n

/-- The number of non-identity factors `|p|` of a Pauli string. -/
def pauliWeight (p : PauliIndex n) : ℕ :=
  (Finset.univ.filter fun j => p j ≠ 0).card

/-- HKP Lemma 4's `f(p, q)`: `0` if some `p_j ≠ q_j` are both non-identity, otherwise `3^s` with `s`
the number of matching non-identity indices. -/
def lemma4Coeff (p q : PauliIndex n) : ℝ :=
  if ∃ j, p j ≠ q j ∧ p j ≠ 0 ∧ q j ≠ 0 then 0
  else 3 ^ (Finset.univ.filter fun j => p j = q j ∧ p j ≠ 0).card

/-- The spectral (operator) norm `‖A‖_∞` on `ℂ^{2^n}`. -/
def specNorm (A : Op n) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

end

/-! ## The claims -/

/-- **(S1)–(S3).** For a measurement primitive: the channel `M` is a bijection with inverse `chanInv`
("Tomographic completeness ensures that `M` … has a unique inverse `M⁻¹`"); the snapshot law is a
probability law (S1); classical shadows have unit trace; and they reproduce `ρ` in expectation,
`𝔼[ρ̂] = ρ`. -/
def ShadowFacts : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (U : ι → Op n) (w : ι → ℝ), IsPrimitive U w →
    Function.Bijective (chan U w) ∧
    (∀ X, chan U w (chanInv U w X) = X ∧ chanInv U w (chan U w X) = X) ∧
    (∀ i b, (shadow U w i b).trace = 1) ∧
    ∀ ρ, IsDensity ρ → IsProbabilityMeasure (shotLaw U w ρ) ∧
      ∑ i, ∑ b, ((w i * bornProb U ρ i b : ℝ) : ℂ) • shadow U w i b = ρ

/-- **(S5).** `𝔼[ô] = tr(Oρ)` for `ô = tr(Oρ̂)`, for every `O`. -/
def EstUnbiased : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (U : ι → Op n) (w : ι → ℝ) (ρ O : Op n), IsPrimitive U w → IsDensity ρ →
    ∫ p, (O * shadow U w p.1 p.2).trace ∂(shotLaw U w ρ) = (O * ρ).trace

/-- **HKP Lemma 1 (S6).** "Fix `O` and set `ô = tr(Oρ̂)` … Then
`Var[ô] ≤ ‖O − tr(O)/2^n I‖²_shadow`", for Hermitian `O`. -/
def Lemma1 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (U : ι → Op n) (w : ι → ℝ) (ρ O : Op n), IsPrimitive U w → IsDensity ρ → O.IsHermitian →
    variance (est U w O) (shotLaw U w ρ) ≤ shadowSq U w (traceless O)

/-- **HKP Theorem 1 (S13)–(S14).** "Fix a measurement primitive `𝒰`, a collection `O_1, …, O_M` of
`2^n × 2^n` Hermitian matrices and accuracy parameters `ε, δ ∈ [0, 1]`. Set `K = 2 log(2M/δ)` and
`N = 34/ε² max_i ‖O_i − tr(O_i)/2^n I‖²_shadow` … Then, a collection of `NK` independent classical
shadows allow for accurately predicting all features via median of means prediction (S12):
`|ô_i(N, K) − tr(O_iρ)| ≤ ε` for all `1 ≤ i ≤ M` with probability at least `1 − δ`." -/
def Theorem1 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (U : ι → Op n) (w : ι → ℝ) (M : ℕ) (O : Fin M → Op n) (ρ : Op n) (ε δ : ℝ) (N K : ℕ),
    IsPrimitive U w → (∀ i, (O i).IsHermitian) → IsDensity ρ →
    0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    0 < N → (∀ i, 34 / ε ^ 2 * shadowSq U w (traceless (O i)) ≤ N) →
    2 * Real.log (2 * M / δ) ≤ K →
    1 - δ ≤ (Measure.pi fun _ : Fin K × Fin N => shotLaw U w ρ).real
      {ω | ∀ i m, IsMedian (fun k => groupMean (samples U w (O i) k) ω) m →
        |m - (O i * ρ).trace.re| ≤ ε}

/-- **HKP Proposition 2**, the primitive: the random Pauli basis is a measurement primitive
(Definition 1). -/
def PauliPrimitive : Prop :=
  ∀ n : ℕ, IsPrimitive (pauliU (n := n)) pauliW

/-- **HKP Proposition 2 (S44).** "the associated classical shadow is
`ρ̂ = ⊗_j (3U_j†|b̂_j⟩⟨b̂_j|U_j − I)`". -/
def Prop2Shadow : Prop :=
  ∀ (n : ℕ) (s : Fin n → Fin 3) (b : Qubits n),
    shadow (pauliU (n := n)) pauliW s b =
      prodOp fun j => (3 : ℂ) • ((basisRot (s j))ᴴ * Matrix.single (b j) (b j) 1 * basisRot (s j)) - 1

/-- **HKP Proposition 2**, locality: "Suppose that `O` only acts nontrivially on `k`-qubits, e.g.
`O = Õ ⊗ I^{⊗(n−k)}` with `Õ ∈ ℍ_2^{⊗k}`. Then `‖O‖_shadow = ‖Õ‖_shadow`, where `‖Õ‖_shadow` is the
same norm, but for `k`-qubit systems." (stated for the squares, which are nonnegative). -/
def Prop2Local : Prop :=
  ∀ (n k : ℕ) (v : Fin k ↪ Fin n) (Ot : Op k), Ot.IsHermitian →
    shadowSq (pauliU (n := n)) pauliW (embed v Ot) = shadowSq (pauliU (n := k)) pauliW Ot

/-- **HKP Lemma 3.** "Let `O` be a single `k`-local Pauli observable … Then, `‖O‖²_shadow = 3^k`, for
any choice of the `k` qubits where nontrivial Pauli matrices act." -/
def Lemma3 : Prop :=
  ∀ (n : ℕ) (p : PauliIndex n),
    shadowSq (pauliU (n := n)) pauliW (pauliString p) = 3 ^ pauliWeight p

/-- **HKP Lemma 4 (S52).** For Pauli strings `P_p`, `P_q` and any state `σ`:
`𝔼_U ∑_b ⟨b|UσU†|b⟩⟨b|U M⁻¹(P_p)U†|b⟩⟨b|U M⁻¹(P_q)U†|b⟩ = f(p, q) tr(σ P_p P_q)`. -/
def Lemma4 : Prop :=
  ∀ (n : ℕ) (p q : PauliIndex n) (σ : Op n), IsDensity σ →
    ∑ s : Fin n → Fin 3, (pauliW s : ℂ) * ∑ b, (pauliU s * σ * (pauliU s)ᴴ) b b *
        (pauliU s * chanInv pauliU pauliW (pauliString p) * (pauliU s)ᴴ) b b *
        (pauliU s * chanInv pauliU pauliW (pauliString q) * (pauliU s)ᴴ) b b =
      (lemma4Coeff p q : ℂ) * (σ * pauliString p * pauliString q).trace

/-- **HKP Proposition 3 (S51).** "Let `O` be a `k`-local observable, e.g. `O = Õ ⊗ I^{⊗(n−k)}` with
`Õ ∈ ℍ_2^{⊗k}`. Then, `‖O‖²_shadow ≤ 4^k ‖O‖²_∞` … The same bound holds for the shadow norm of the
traceless part of `O`: `‖O − tr(O)/2^n I‖²_shadow ≤ 4^k ‖O‖²_∞`." -/
def Prop3 : Prop :=
  ∀ (n k : ℕ) (v : Fin k ↪ Fin n) (Ot : Op k), Ot.IsHermitian →
    shadowSq (pauliU (n := n)) pauliW (embed v Ot) ≤ 4 ^ k * specNorm (embed v Ot) ^ 2 ∧
    shadowSq (pauliU (n := n)) pauliW (traceless (embed v Ot)) ≤ 4 ^ k * specNorm (embed v Ot) ^ 2

/-- The statement of item `SHADOWS`. -/
def Statement : Prop :=
  ShadowFacts ∧ EstUnbiased ∧ Lemma1 ∧ Theorem1 ∧ PauliPrimitive ∧ Prop2Shadow ∧ Prop2Local ∧
    Lemma3 ∧ Lemma4 ∧ Prop3

end QCertBench.SHADOWS
