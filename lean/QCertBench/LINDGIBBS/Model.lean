import QCertBench.QFT.Defs

/-!
# LINDGIBBS: the block-encoding circuit of a Lindbladian Gibbs sampler (model)

Item `LINDGIBBS` (`items/LINDGIBBS/ITEM.md`), library block `lindgibbs` (family METROPOLIS). This
file only defines; `QCertBench.LINDGIBBS.Statement` states the claims. Both files are frozen.

## Source

C.-F. Chen, M. J. Kastoryano, F. G. S. L. Brandão, A. Gilyén, *Quantum thermal state preparation*,
arXiv:2303.18224**v2** (library source `CKBG23`):
* Definition I.2 (p. 10): a matrix `U` is a block-encoding of the Lindblad operators `{L_j}_{j∈J}`
  of the purely irreversible Lindbladian `𝓛[ρ] = ∑_j L_j ρ L_j† − ½L_j†L_jρ − ½ρL_j†L_j` if
  `(⟨0^b| ⊗ I) U (|0^c⟩ ⊗ I) = ∑_j |j⟩ ⊗ L_j`.
* Lemma I.2 (p. 12): in the setting of Theorem I.3, a unitary block-encoding `U` for the discretized
  Lindblad operators (1.17) uses one query each to `Prep`, `W`, `V_jump`, `QFT`, `Õ(σ_t)`
  controlled Hamiltonian-simulation time and `n + 1 + ⌈log₂|A|⌉ + ⌈log₂ N⌉` qubits.
* §III B 1 (pp. 23–26): the grids (p. 23), the components (pp. 11, 24–25), the operator Fourier
  transform (p. 25), the circuit (3.9) and Figure 4, Lemma III.1 (3.10) with its proof (p. 26).
* App. A, (A1) (p. 36): `Â_f(ω̄) := (1/√N) ∑_{t̄∈S_{t₀}} e^{−iω̄t̄} f(t̄) A(t̄)`, `A(t) := e^{iHt}Ae^{−iHt}`.

## Conventions (each is a reading choice in `ITEM.md`)

* **Grids** (p. 23). `ω₀t₀ = 2π/N`, `S^{⌈N⌋} = {−⌈(N−1)/2⌉, …, −1, 0, 1, …, ⌊(N−1)/2⌋}`,
  `S_{ω₀} = ω₀·S^{⌈N⌋}`, `S_{t₀} = t₀·S^{⌈N⌋}`. The frequency (or time) register has the labels
  `Fin N`; the label `k` stands for the signed integer `sgn N k` (`k` if `k ≤ ⌊(N−1)/2⌋`, else
  `k − N`). For `N = 2ⁿ` this is p. 23's signed binary representation (two's complement). The
  parameters are `N ≥ 1` and `t₀`; `ω₀ := 2π/(N t₀)`.
* **Registers.** All registers are finite types. The full register is
  `((Fin 2 × B) × (Fin N × J)) × X`: the Boltzmann-weight qubit and `V_jump`'s block-encoding
  ancilla `B` (the `|0^b⟩` part, projected on `0`), the frequency register and the jump register `J`
  (the label part `|ω̄⟩ ⊗ |a⟩`), and the system `X`. This is p. 23's register list
  `|0⟩ ⊗ |ω̄⟩ ⊗ |0^b⟩ ⊗ |a⟩ ⊗ system`, regrouped into Definition I.2's form. The jump operators
  are indexed by the basis of the jump register `J`, with `0 : J` the `|0^{c−b}⟩` input; a smaller
  set `A` of jumps is the family extended by zero operators.
* **Matrix exponential.** `evolve H r = e^{−irH}` is `NormedSpace.exp (r • −(i • H))`, the form
  of item DUHAMEL's `evol`; `A(t) = e^{iHt}Ae^{−iHt} = evolve H (−t) * A * evolve H t`.
* **Components** (pp. 11, 24–25), each a matrix on its own registers:
  - `Prep_f` on the frequency register, with `Prep_f|0̄⟩ = |f⟩ = ∑_{t̄} f(t̄)|t̄⟩` (`IsPrep`);
  - the controlled evolutions `∑_{t̄} |t̄⟩⟨t̄| ⊗ e^{±it̄H}` on the frequency register and the system
    (`ctrlEvolve`), exact primitives costed by time;
  - `V_jump` on `(B × J) × X`, a unitary with (3.7) (`IsJumpEncoding`);
  - `QFT_N : |t̄⟩ ↦ (1/√N) ∑_{ω̄} e^{−iω̄t̄}|ω̄⟩` on the frequency register (`qftN`);
  - `W = ∑_{ω̄} Y_{1−γ(ω̄)} ⊗ |ω̄⟩⟨ω̄|` on the Boltzmann qubit and the frequency register, with
    `Y_{1−γ} = [[√γ, −√(1−γ)], [√(1−γ), √γ]]` (p. 11) (`wGate`).
  Each acts on the full register as `M ⊗ I` after reordering the registers (`lift`).
* **The circuit** is a list of instructions (`Gate`), run first to last (`run`). `circuit` is
  Figure 4: `Prep_f`, `e^{−it̄H}`, `V_jump`, `e^{it̄H}`, `QFT_N`, `W`. Its unitary `circuitU` is
  (3.9)'s `U`, and its counts (`uses`, `evolveCount`, `simTime`) come from the same list.
* **Hamiltonian-simulation time.** A controlled evolution `∑_{t̄} |t̄⟩⟨t̄| ⊗ e^{±it̄H}` costs the
  largest `|t̄|` on the grid (`maxTime`); the circuit's time is the sum over its controlled
  evolutions (p. 12: "the accumulated time for the (controlled) unitaries `e^{iHt̄}`").
-/

namespace QCertBench.LINDGIBBS

open Matrix
open scoped Kronecker

noncomputable section

/-! ## The grids (p. 23) -/

/-- The signed integer of the label `k : Fin N`: `k` if `k ≤ ⌊(N−1)/2⌋`, else `k − N`. The values
are `S^{⌈N⌋} = {−⌈(N−1)/2⌉, …, ⌊(N−1)/2⌋}`. -/
def sgn (N : ℕ) (k : Fin N) : ℤ :=
  if (k : ℕ) ≤ (N - 1) / 2 then (k : ℤ) else (k : ℤ) - N

/-- `ω₀ = 2π/(N t₀)`, so that `ω₀t₀ = 2π/N`. -/
def omega0 (N : ℕ) (t₀ : ℝ) : ℝ :=
  2 * Real.pi / (N * t₀)

/-- The time label `t̄ = t₀ · sgn k ∈ S_{t₀}`. -/
def tbar (N : ℕ) (t₀ : ℝ) (k : Fin N) : ℝ :=
  t₀ * (sgn N k : ℝ)

/-- The frequency label `ω̄ = ω₀ · sgn k ∈ S_{ω₀}`. -/
def wbar (N : ℕ) (t₀ : ℝ) (k : Fin N) : ℝ :=
  omega0 N t₀ * (sgn N k : ℝ)

/-! ## Evolution and the operator Fourier transform (p. 25, (A1)) -/

section Fourier

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `evolve H r = e^{−irH}` (item DUHAMEL's `evol`). -/
def evolve (H : Matrix X X ℂ) (r : ℝ) : Matrix X X ℂ :=
  NormedSpace.exp (r • -(Complex.I • H))

/-- The Heisenberg evolution `A(t) = e^{iHt} A e^{−iHt}`. -/
def heis (H A : Matrix X X ℂ) (t : ℝ) : Matrix X X ℂ :=
  evolve H (-t) * A * evolve H t

/-- **(A1)**, the discrete operator Fourier transform weighted by `f`:
`Â_f(ω̄) = (1/√N) ∑_{t̄∈S_{t₀}} e^{−iω̄t̄} f(t̄) A(t̄)`, at the frequency label `k`. -/
def oft (N : ℕ) (t₀ : ℝ) (H : Matrix X X ℂ) (f : Fin N → ℂ) (A : Matrix X X ℂ) (k : Fin N) :
    Matrix X X ℂ :=
  ((Real.sqrt N : ℝ) : ℂ)⁻¹ •
    ∑ t : Fin N, (Complex.exp (-(Complex.I * ((wbar N t₀ k * tbar N t₀ t : ℝ) : ℂ))) * f t) •
      heis H A (tbar N t₀ t)

end Fourier

/-! ## Definition I.2 and the Lindbladians -/

section Lindblad

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Definition I.2.** `U` on `(B × L) × X` is a block-encoding of the Lindblad operators
`{L_j}_{j∈L}`: `(⟨0^b| ⊗ I) U (|0^c⟩ ⊗ I) = ∑_j |j⟩ ⊗ L_j`, where `|0^c⟩ = |0_B, 0_L⟩` and `⟨0^b|`
projects the register `B` on `0`. Entrywise: `U ((0, j), x) ((0, 0), y) = L_j x y`. `U` need not be
unitary (footnote 14). -/
def IsLindEncoding {B L : Type*} [Zero B] [Zero L]
    (U : Matrix ((B × L) × X) ((B × L) × X) ℂ) (Lj : L → Matrix X X ℂ) : Prop :=
  ∀ j x y, U ((0, j), x) ((0, 0), y) = Lj j x y

/-- Definition I.2's purely irreversible Lindbladian of the Lindblad operators `{L_j}`:
`𝓛[ρ] = ∑_j L_j ρ L_j† − ½L_j†L_jρ − ½ρL_j†L_j`. -/
def lindblad {L : Type*} [Fintype L] (Lj : L → Matrix X X ℂ) (ρ : Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ j, (Lj j * ρ * (Lj j)ᴴ - (1 / 2 : ℂ) • ((Lj j)ᴴ * Lj j * ρ + ρ * ((Lj j)ᴴ * Lj j)))

/-- **(3.1)**, the discretized Lindbladian Gibbs sampler (recap on p. 23):
`𝓛_β = ∑_{a, ω̄} γ(ω̄) (Â^a(ω̄)[·]Â^a(ω̄)† − ½{Â^a(ω̄)†Â^a(ω̄), ·})`, with `Â^a = Â_f^a` of (A1). -/
def lindblad31 {J : Type*} [Fintype J] (N : ℕ) (t₀ : ℝ) (H : Matrix X X ℂ) (f : Fin N → ℂ)
    (γ : Fin N → ℝ) (A : J → Matrix X X ℂ) (ρ : Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ a : J, ∑ k : Fin N, ((γ k : ℝ) : ℂ) •
    (oft N t₀ H f (A a) k * ρ * (oft N t₀ H f (A a) k)ᴴ -
      (1 / 2 : ℂ) • ((oft N t₀ H f (A a) k)ᴴ * oft N t₀ H f (A a) k * ρ +
        ρ * ((oft N t₀ H f (A a) k)ᴴ * oft N t₀ H f (A a) k)))

end Lindblad

/-! ## The components (pp. 11, 24–25) -/

section Components

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `Prep_f`: a unitary on the frequency register with `Prep_f|0̄⟩ = |f⟩ = ∑_{t̄} f(t̄)|t̄⟩`. -/
def IsPrep {N : ℕ} [NeZero N] (f : Fin N → ℂ) (P : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  P ∈ unitaryGroup (Fin N) ℂ ∧ ∀ k, P k 0 = f k

/-- **(3.7)**: `V_jump` is a unitary block-encoding of the jump operators,
`(⟨0^b| ⊗ I_a ⊗ I_sys) V_jump (|0^c⟩ ⊗ I_sys) = ∑_a |a⟩ ⊗ A^a`. -/
def IsJumpEncoding {B J : Type*} [Fintype B] [DecidableEq B] [Zero B] [Fintype J] [DecidableEq J]
    [Zero J] (A : J → Matrix X X ℂ) (V : Matrix ((B × J) × X) ((B × J) × X) ℂ) : Prop :=
  V ∈ unitaryGroup ((B × J) × X) ℂ ∧ IsLindEncoding V A

/-- The controlled Hamiltonian simulation `∑_{t̄∈S_{t₀}} |t̄⟩⟨t̄| ⊗ e^{±it̄H}`: `e^{it̄H}` if `plus`,
`e^{−it̄H}` otherwise. -/
def ctrlEvolve (N : ℕ) (t₀ : ℝ) (H : Matrix X X ℂ) (plus : Bool) :
    Matrix (Fin N × X) (Fin N × X) ℂ :=
  Matrix.of fun r c =>
    if r.1 = c.1 then
      evolve H (if plus then -tbar N t₀ r.1 else tbar N t₀ r.1) r.2 c.2
    else 0

/-- `QFT_N : |t̄⟩ ↦ (1/√N) ∑_{ω̄∈S_{ω₀}} e^{−iω̄t̄}|ω̄⟩` (p. 24): entry `(ω̄, t̄)` is
`(1/√N) e^{−iω̄t̄}`. -/
def qftN (N : ℕ) (t₀ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    ((Real.sqrt N : ℝ) : ℂ)⁻¹ * Complex.exp (-(Complex.I * ((wbar N t₀ j * tbar N t₀ k : ℝ) : ℂ)))

/-- `Y_{1−γ} = [[√γ, −√(1−γ)], [√(1−γ), √γ]]` (p. 11), so `⟨0|Y_{1−γ}|0⟩ = √γ`. -/
def yRot (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt g : ℝ) : ℂ), -((Real.sqrt (1 - g) : ℝ) : ℂ);
     ((Real.sqrt (1 - g) : ℝ) : ℂ), ((Real.sqrt g : ℝ) : ℂ)]

/-- `W = ∑_{ω̄∈S_{ω₀}} Y_{1−γ(ω̄)} ⊗ |ω̄⟩⟨ω̄|` on the Boltzmann qubit and the frequency register
(pp. 11, 25). -/
def wGate {N : ℕ} (γ : Fin N → ℝ) : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ :=
  Matrix.of fun r c => if r.2 = c.2 then yRot (γ r.2) r.1 c.1 else 0

end Components

/-! ## Registers and the circuit (3.9), Figure 4 -/

section Circuit

variable (N : ℕ) (B J X : Type*)

/-- The full register `((Boltzmann qubit × B) × (frequency × J)) × system`. -/
abbrev Reg : Type _ := ((Fin 2 × B) × (Fin N × J)) × X

variable {N B J X}

/-- A matrix `M` on the factor `F` acting on `S ≃ F × R` as `M ⊗ I_R`. -/
def lift {S F R : Type*} [Fintype F] [DecidableEq R] (e : S ≃ F × R) (M : Matrix F F ℂ) :
    Matrix S S ℂ :=
  (M ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e

/-- The frequency register split off. -/
def eFreq : Reg N B J X ≃ Fin N × (((Fin 2 × B) × J) × X) where
  toFun r := (r.1.2.1, ((r.1.1, r.1.2.2), r.2))
  invFun s := ((s.2.1.1, (s.1, s.2.1.2)), s.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The frequency register and the system split off. -/
def eEvolve : Reg N B J X ≃ (Fin N × X) × ((Fin 2 × B) × J) where
  toFun r := ((r.1.2.1, r.2), (r.1.1, r.1.2.2))
  invFun s := ((s.2.1, (s.1.1, s.2.2)), s.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `V_jump`'s registers `(B × J) × X` split off. -/
def eJump : Reg N B J X ≃ ((B × J) × X) × (Fin 2 × Fin N) where
  toFun r := (((r.1.1.2, r.1.2.2), r.2), (r.1.1.1, r.1.2.1))
  invFun s := (((s.2.1, s.1.1.1), (s.2.2, s.1.1.2)), s.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Boltzmann qubit and the frequency register split off. -/
def eFilter : Reg N B J X ≃ (Fin 2 × Fin N) × ((B × J) × X) where
  toFun r := ((r.1.1.1, r.1.2.1), ((r.1.1.2, r.1.2.2), r.2))
  invFun s := (((s.1.1, s.2.1.1), (s.1.2, s.2.1.2)), s.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The instructions of the circuit: `Prep_f`, a controlled evolution (`e^{it̄H}` if `plus`),
`V_jump`, `QFT_N` and `W`. -/
inductive Gate where
  | prep
  | evolve (plus : Bool)
  | jump
  | qft
  | filter
  deriving DecidableEq

variable [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]

/-- The action of one instruction on the full register. -/
def sem (t₀ : ℝ) (H : Matrix X X ℂ) (γ : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix ((B × J) × X) ((B × J) × X) ℂ) : Gate → Matrix (Reg N B J X) (Reg N B J X) ℂ
  | .prep => lift eFreq P
  | .evolve plus => lift eEvolve (ctrlEvolve N t₀ H plus)
  | .jump => lift eJump V
  | .qft => lift eFreq (qftN N t₀)
  | .filter => lift eFilter (wGate γ)

/-- A list of instructions run first to last: `run [g₁, …, g_m] = sem g_m ⋯ sem g₁`. -/
def run (t₀ : ℝ) (H : Matrix X X ℂ) (γ : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix ((B × J) × X) ((B × J) × X) ℂ) : List Gate → Matrix (Reg N B J X) (Reg N B J X) ℂ
  | [] => 1
  | g :: p => run t₀ H γ P V p * sem t₀ H γ P V g

/-- **Figure 4**: `Prep_f`, `e^{−it̄H}`, `V_jump`, `e^{it̄H}`, `QFT_N`, `W`. -/
def circuit : List Gate :=
  [.prep, .evolve false, .jump, .evolve true, .qft, .filter]

/-- **(3.9)**: the unitary `U` of the circuit. -/
def circuitU (t₀ : ℝ) (H : Matrix X X ℂ) (γ : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix ((B × J) × X) ((B × J) × X) ℂ) : Matrix (Reg N B J X) (Reg N B J X) ℂ :=
  run t₀ H γ P V circuit

end Circuit

/-! ## Counts -/

/-- The number of uses of the instruction `g` in `p`. -/
def uses (p : List Gate) (g : Gate) : ℕ :=
  p.count g

/-- Whether an instruction is a controlled evolution. -/
def Gate.isEvolve : Gate → Bool
  | .evolve _ => true
  | _ => false

/-- The number of controlled evolutions in `p`. -/
def evolveCount (p : List Gate) : ℕ :=
  p.countP Gate.isEvolve

/-- The time of one controlled evolution `∑_{t̄} |t̄⟩⟨t̄| ⊗ e^{±it̄H}`: the largest `|t̄|`. -/
def maxTime (N : ℕ) [NeZero N] (t₀ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin N => |tbar N t₀ k|

/-- The (controlled) Hamiltonian-simulation time of `p`: the sum over its controlled evolutions. -/
def simTime (N : ℕ) [NeZero N] (t₀ : ℝ) (p : List Gate) : ℝ :=
  (evolveCount p : ℝ) * maxTime N t₀

end

end QCertBench.LINDGIBBS
