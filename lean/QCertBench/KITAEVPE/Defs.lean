import QCertBench.QPE.Defs
import QCertBench.KICKBACK.Statement

/-!
# KITAEVPE: Kitaev's phase estimation (definitions)

Item `KITAEVPE` (`items/KITAEVPE/ITEM.md`), library block `kitaevpe`, the second target of the QPE
family. This file only defines; it states and proves nothing. `QCertBench.KITAEVPE.Statement`
states the item's claims about these definitions. Every definition below is part of the frozen
statement.

## Source

A. Yu. Kitaev, *Quantum measurements and the Abelian stabilizer problem*,
arXiv:quant-ph/9511026v1 (the only version; library source `Kit`), §2.4.4 (Eq. (15), Lemma 7) and
§3 (Definition 5, "Important example" with Eqs. (16)–(17), Lemma 8, the paragraph before Lemma 9,
Lemma 9, Eq. (20), the paragraph before Lemma 10, Lemma 10), PDF pp. 13–17. Formulas checked
against rendered pages on 2026-11-09.

* (16)–(17): for `|ξ⟩ ∈ 𝓔(U, φ)`, i.e. `U|ξ⟩ = λ(φ)|ξ⟩` with `λ(φ) = exp(2πiφ)`, the operator
  `Ξ(U)[A, 1] = S[1] Λ(U)[1, A] S[1]`, `S = (1/√2)[[1, 1], [1, -1]]`, maps `|ξ, 0⟩` to `|ξ, η⟩`
  with `η = (½(1 + λ(φ)), ½(1 - λ(φ)))`, so `P(0) = ½(1 + cos 2πφ)` and `P(1) = ½(1 - cos 2πφ)`.
* Before Lemma 9: `Ξ(U)` applied `s` times "to the same register `A` and different additional bits
  `1, …, s`"; `y` is the number of 1's; `Prob[|y/s - P(φ, 1)| > δ] ≤ 2 exp(-c(δ) s)`. "If we
  substitute `iU` for `U` then `cos(2πφ)` will change to `-sin(2πφ)`. So we can measure both
  `cos(2πφ)` and `sin(2πφ)`; this information is enough to find `φ`."
* (20): `U^{[0,r]} |a, ξ⟩ = |a⟩ ⊗ U^a|ξ⟩`, `r = 2^l - 1`, `{0, …, 2^l - 1}` identified with
  `𝐁^l`. "By Lemma 7, the operators `Λ(U^{2^j})` (`j = 0, …, l - 1`) can be represented in terms of
  `U^{[0,r]}`. It takes `O(log(l/ε))` operation to localize each of the numbers `2^jφ (mod 1)` in
  one of the 8 intervals `[(s-1)/8, (s+1)/8]` (`s = 0, …, 7`) with error probability `≤ ε/l`. Using
  this information, one can find (by a polynomial algorithm) the value of `φ` with precision
  `(1/8) 2^{-(l-1)} = 2^{-l-2}` and error probability `≤ ε`."

## Model (each point is a reading choice listed in `ITEM.md`)

* **The device is an oracle box** (library issue QPE-2; AGENTS.md rule 3). Kitaev's basis is
  `𝒬 ∪ {U^{[0,r]}}`: one-qubit gates, the copy `τ`, the Toffoli `∧_τ`, and the gate `U^{[0,r]}`.
  The program may call one black box of AA's query model (`QCertBench.Query`), on `l + q` qubits
  (the `l` control wires first, the `q` wires of `U` last), forward only (`devAccess`): a basis
  gate is applied, never inverted or controlled. The statement assumes that the box performs
  `U^{[0,r]} = ∑_a |a⟩⟨a| ⊗ U^a` (`powerOp`, KICKBACK's `condOp`) for a universally quantified
  unitary `U`. The label `a` is read with CIRCUIT's `toNat`, first wire most significant, so the
  control wire `Fin.rev j` carries the weight `2^j`. Each call counts as one query.
* **Registers.** Wires `0, …, N - 1` are the result bits (Kitaev's "additional bits"), one per
  round, `N = 2 l s`; the next `l` wires are a work register for the device's control (Kitaev's
  auxiliary register `W` of Definition 4), which starts in `|0⟩`; the last `q` wires hold the
  eigenvector `|ξ⟩` (Kitaev's register `A`). One copy of `|ξ⟩` is used by every round, as in
  Kitaev.
* **Rounds.** Round `k < 2ls` measures the power `j = ⌊k/(2s)⌋` (`roundPow`) in the variant
  `v = ⌊k/s⌋ mod 2` (`roundVar`): `v = 0` is `Ξ(U^{2^j})`, `v = 1` is `Ξ(iU^{2^j})`. The rounds
  `k = (2j + v)s, …, (2j + v)s + s - 1` are the `s` repetitions. A round is: `S = H` on its result
  wire; the box, with the result wire on the control position `Fin.rev j` (weight `2^j`) and the
  other control positions on the work register, so that the box performs `Λ(U^{2^j})` on the
  result wire (Kitaev's Lemma 7 with `F(a) = 2^j a`, which needs no gate); for `v = 1`, the phase
  gate `diag(1, i)` on the result wire (`Λ(iU^{2^j}) = Λ(i)Λ(U^{2^j})`); `S = H` again.
* **Measurement and classical processing.** At the end the `N` result wires are measured
  (CIRCUIT's `measProj`). Kitaev counts the 1's inside the operation sequence; here the count and
  the rest of the classical processing are a function of the measured bits, outside the circuit
  (`ones`, `cosEst`, `sinEst`, `locate`, `reconcile`). Their running time is not stated (rule 5:
  Kitaev only says "by a polynomial algorithm").
* **Localization** (`locate`, `gridEst`): from the estimates `ĉ ≈ cos 2πβ` and `ŝ ≈ sin 2πβ` of
  `β = 2^jφ`, the grid point `t/G` (`t < G`) with the largest `ĉ cos(2πt/G) + ŝ sin(2πt/G)`, the
  estimate of `cos 2π(β - t/G)`; the first such `t` (`List.argmax`). With `G = 8`, `t` names
  Kitaev's interval `[(t-1)/8, (t+1)/8]`.
* **Reconciliation** (`pickHalf`, `reconcile`): Kitaev does not write it out (library issue
  QPE-3). Start from the estimate `σ_{l-1}` of `2^{l-1}φ`; for `j = l - 2, …, 0`, of the two
  halves `α/2` and `(α + 1)/2` of the current estimate `α` of `2^{j+1}φ` (mod 1), keep the one
  nearer to `σ_j` on the circle. Each step halves the error, which gives Kitaev's
  `(1/8) 2^{-(l-1)}`.
* **Precision** is the distance on the circle `ℝ/ℤ` (QPE's `circDist`), since `φ` is "a real
  number (mod 1)".
* **Repetitions** (`reps`): `s = ⌈K log(4l/ε)⌉` for a constant `K` that the statement chooses
  first (`O(log(l/ε))` repetitions per localization).
-/

namespace QCertBench.KITAEVPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT QCertBench.QPE

noncomputable section

/-! ## The device -/

/-- Kitaev's controlled-power operator `U^{[0,r]}`, `r = 2^l - 1` (Kit Eq. (20)):
`|a, ξ⟩ ↦ |a⟩ ⊗ U^a|ξ⟩`, KICKBACK's conditional operator `∑_a |a⟩⟨a| ⊗ U^a` with the label `a` read
by `toNat`. -/
def powerOp (l q : ℕ) (U : Op q) : Op (l + q) :=
  KICKBACK.condOp (fun a : Qubits l => U ^ toNat a)

/-- The device acts on `l + q` qubits: the `l` control qubits and the `q` qubits of `U`. -/
abbrev devSize (l q : ℕ) : Unit → ℕ :=
  fun _ => l + q

/-- The access to the device: it may be called forward only (no inverse, no controlled version). -/
def devAccess : Unit → Access :=
  fun _ => ⟨false, false⟩

/-- Programs on `n` qubits that may call the device. -/
abbrev KProgram (l q n : ℕ) : Type :=
  Program Unit (devSize l q) devAccess n

/-! ## Rounds -/

/-- The power measured by round `k` when each measurement is repeated `s` times:
`j = ⌊k / (2s)⌋`. -/
def roundPow (s k : ℕ) : ℕ :=
  k / (2 * s)

/-- The variant of round `k`: `0` measures `cos 2π2^jφ` (`Ξ(U^{2^j})`), `1` measures
`-sin 2π2^jφ` (`Ξ(iU^{2^j})`): `⌊k / s⌋ mod 2`. -/
def roundVar (s k : ℕ) : ℕ :=
  k / s % 2

/-- The power of round `k < 2ls`, as a control position count `j < l`. -/
def roundPowFin (l s : ℕ) (k : Fin (2 * l * s)) : Fin l :=
  ⟨roundPow s k, by
    unfold roundPow
    apply Nat.div_lt_of_lt_mul
    calc (k : ℕ) < 2 * l * s := k.isLt
      _ = 2 * s * l := by ring⟩

/-- The wires of the device in round `k` (power `j`), in a register of `N` result wires, then the
`l` work wires, then the `q` wires of `U`: the control position `Fin.rev j` (weight `2^j`) is the
result wire `k`; every other control position `i` is the work wire `i`; the `q` positions of `U`
are the last `q` wires. -/
def devWires (l q N : ℕ) (k : Fin N) (j : Fin l) : Fin (l + q) ↪ Fin (N + (l + q)) :=
  ⟨fun p => if p = Fin.castAdd q (Fin.rev j) then Fin.castAdd (l + q) k else Fin.natAdd N p, by
    intro a b h
    dsimp only at h
    split_ifs at h with ha hb hb
    · exact ha.trans hb.symm
    · have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have hk := k.isLt
      omega
    · have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have hk := k.isLt
      omega
    · exact (Fin.natAdd_inj N).1 h⟩

/-- Round `k`: `S = H` on the result wire `k`; the device on `devWires` (it performs `Λ(U^{2^j})`
on the result wire); for variant `1` the phase gate `diag(1, i)` on the result wire (so that the
round performs `Λ(iU^{2^j})`); `S = H` on the result wire. -/
def roundProgram (l q s : ℕ) (k : Fin (2 * l * s)) : KProgram l q (2 * l * s + (l + q)) :=
  [⟨Sum.inl Gate.H, wire1 (Fin.castAdd (l + q) k)⟩,
    ⟨Sum.inr ⟨(), BoxSym.fwd⟩, devWires l q (2 * l * s) k (roundPowFin l s k)⟩] ++
  (if roundVar s k = 1 then
    [⟨Sum.inl (Gate.phase (Real.pi / 2)), wire1 (Fin.castAdd (l + q) k)⟩] else []) ++
  [⟨Sum.inl Gate.H, wire1 (Fin.castAdd (l + q) k)⟩]

/-- Kitaev's program: the rounds `k = 0, 1, …, 2ls - 1` in this order. The `2ls` result wires are
then measured (`measProj (Fin.castAddEmb (l + q))`). -/
def kitaevProgram (l q s : ℕ) : KProgram l q (2 * l * s + (l + q)) :=
  (List.finRange (2 * l * s)).flatMap (roundProgram l q s)

/-- The setting of Lemma 10: `U` is a unitary on `q` qubits, the device performs `U^{[0,r]}`, and
`U|ξ⟩ = exp(2πiφ)|ξ⟩`. -/
def Setup (l q : ℕ) (U : Op q) (W : Unit → Op (l + q)) (ξ : State q) (φ : ℝ) : Prop :=
  U ∈ Matrix.unitaryGroup (Qubits q) ℂ ∧ W () = powerOp l q U ∧
    act U ξ = Complex.exp (2 * Real.pi * Complex.I * φ) • ξ

/-- The setting of Lemma 9: the device performs `Λ(U)` (CIRCUIT's `controlled U`), on `1 + q`
qubits. -/
def Setup9 (q : ℕ) (U : Op q) (W : Unit → Op (1 + q)) (ξ : State q) (φ : ℝ) : Prop :=
  U ∈ Matrix.unitaryGroup (Qubits q) ℂ ∧ W () = controlled U ∧
    act U ξ = Complex.exp (2 * Real.pi * Complex.I * φ) • ξ

/-- The probability of the outcome `z` when the `2ls` result wires are measured after the program
has run on `|0⟩^{⊗2ls}|0⟩^{⊗l}|ξ⟩` with the device `W` (CIRCUIT's Born rule). -/
def outcomeProb (l q s : ℕ) (W : Unit → Op (l + q)) (ξ : State q) (z : Qubits (2 * l * s)) : ℝ :=
  prob (measProj (Fin.castAddEmb (l + q)))
    ((kitaevProgram l q s).run W (tensor (ket 0) (tensor (ket 0) ξ))) z

/-- The phase that round `k` reads: `2^j φ + v/4`, where `v/4` is the phase gate's quarter turn. -/
def roundPhase (s k : ℕ) (φ : ℝ) : ℝ :=
  2 ^ roundPow s k * φ + (roundVar s k : ℝ) / 4

/-- The state `η` that round `k` leaves on its result wire (Kit (16)–(17) for `U^{2^j}` or
`iU^{2^j}`): `(½(1 + μ), ½(1 - μ))` with `μ = exp(2πi(2^jφ + v/4))`. -/
def roundAmp (s : ℕ) (φ : ℝ) {N : ℕ} (k : Fin N) : Fin 2 → ℂ :=
  ![(1 + Complex.exp (2 * Real.pi * Complex.I * roundPhase s k φ)) / 2,
    (1 - Complex.exp (2 * Real.pi * Complex.I * roundPhase s k φ)) / 2]

/-! ## Classical processing of the measured bits -/

/-- The number of rounds of power `j` and variant `v` whose result bit is `1` (Kitaev's `y`). -/
def ones (s : ℕ) {N : ℕ} (z : Qubits N) (j v : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin N => roundPow s k = j ∧ roundVar s k = v ∧ z k = 1).card

/-- The frequency `y/s` of 1's among the `s` rounds of power `j` and variant `v`. -/
def freq (s : ℕ) {N : ℕ} (z : Qubits N) (j v : ℕ) : ℝ :=
  (ones s z j v : ℝ) / s

/-- The estimate `1 - 2y/s` of `cos 2π2^jφ`, since `P(1) = ½(1 - cos 2π2^jφ)` in variant `0`. -/
def cosEst (s : ℕ) {N : ℕ} (z : Qubits N) (j : ℕ) : ℝ :=
  1 - 2 * freq s z j 0

/-- The estimate `2y/s - 1` of `sin 2π2^jφ`, since `P(1) = ½(1 + sin 2π2^jφ)` in variant `1`. -/
def sinEst (s : ℕ) {N : ℕ} (z : Qubits N) (j : ℕ) : ℝ :=
  2 * freq s z j 1 - 1

/-- The score of the grid point `t/G` for the estimates `c ≈ cos 2πβ` and `d ≈ sin 2πβ`:
`c cos(2πt/G) + d sin(2πt/G)`, an estimate of `cos 2π(β - t/G)`. -/
def score (G : ℕ) (c d : ℝ) (t : ℕ) : ℝ :=
  c * Real.cos (2 * Real.pi * (t : ℝ) / (G : ℝ)) + d * Real.sin (2 * Real.pi * (t : ℝ) / (G : ℝ))

/-- The grid point `t < G` with the largest score (the first one, `List.argmax`); `0` if `G = 0`. -/
def locate (G : ℕ) (c d : ℝ) : ℕ :=
  ((List.range G).argmax (score G c d)).getD 0

/-- The localization of `2^jφ` on the grid of `G` points: `t/G` with `t = locate G ĉ ŝ`. For
`G = 8` it names Kitaev's interval `[(t-1)/8, (t+1)/8]`. -/
def gridEst (G s : ℕ) {N : ℕ} (z : Qubits N) (j : ℕ) : ℝ :=
  (locate G (cosEst s z j) (sinEst s z j) : ℝ) / G

/-- The grid size for precision `δ` in Lemma 9: `⌈1/δ⌉`, so that `1/G ≤ δ`. -/
def grid (δ : ℝ) : ℕ :=
  ⌈1 / δ⌉₊

/-- One reconciliation step: of the two halves `α/2` and `(α + 1)/2` of an estimate `α` of `2β`
(mod 1), the one nearer to the estimate `σ` of `β` on the circle (the first on a tie). -/
def pickHalf (α σ : ℝ) : ℝ :=
  if circDist (α / 2 - σ) ≤ circDist ((α + 1) / 2 - σ) then α / 2 else (α + 1) / 2

/-- The reconciliation of the estimates `σ_j` of `2^jφ`, `j < l`: start from `σ_{l-1}` and apply
`pickHalf` with `σ_{l-2}, …, σ_0`. -/
def reconcile (l : ℕ) (σ : ℕ → ℝ) : ℝ :=
  (List.range (l - 1)).foldr (fun j α => pickHalf α (σ j)) (σ (l - 1))

/-- The output of Kitaev's procedure (Lemma 10): the reconciliation of the eight-interval
localizations of `2^jφ`, `j < l`. -/
def kitaevEstimate (l s : ℕ) (z : Qubits (2 * l * s)) : ℝ :=
  reconcile l (gridEst 8 s z)

/-- The number of repetitions of each measurement: `⌈K log(4l/ε)⌉`. -/
def reps (K : ℝ) (l : ℕ) (ε : ℝ) : ℕ :=
  ⌈K * Real.log (4 * l / ε)⌉₊

end

end QCertBench.KITAEVPE
