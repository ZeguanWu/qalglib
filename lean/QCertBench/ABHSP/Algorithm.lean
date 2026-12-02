import QCertBench.ABHSP.Defs
import QCertBench.DFT.Basic

/-!
# ABHSP: Lomont's algorithm (definitions)

Item `ABHSP` (`items/ABHSP/ITEM.md`). This file builds the algorithm of Lomont's Theorem 3.13 from
`QCertBench.ABHSP.Defs`. It is part of the frozen statement. Its only proofs are the well-formedness
facts the definitions need: `F_G ⊗ I` is unitary (so a run is an `ADVPOS` program), `d ≠ 0` (so
`ZMod d` is finite), and the post-processing is a probability kernel. They carry no claim of the
item.

## Source

Lomont, arXiv:quant-ph/0411037v1, §3.5.2, pp. 22–23 (rendered pages checked 2026-11-09):

1. "Apply the quantum Fourier transform to the first register of the zero state on two registers"
   (footnote 19: "Usually the inverse transform is applied here, but this has the same effect for
   the `|0⟩` state").
2. "Apply the coset separating function `f`".
3. "Apply the Fourier transform `F_G` to the first register".
4. "Measure the first register, obtaining a random element (uniformly distributed) of `H^⊥`."

Then (p. 23): "Run the algorithm `T = t₁ + ⌈log |G|⌉` times, giving elements `g¹, …, g^T ∈ H^⊥`. …
We want to sample solutions to the system of equations 70 randomly and uniformly, to get
`S = t₂ + ⌈log |G|⌉` samples of `H`, which would generate `H` with probability `p₂ ≥ 1 − 1/2^{t₂}`.
… Choosing `t₁ = t₂ = ⌈log |G|⌉ + 1` gives a probability of success at least `1 − 1/|G|`."

## Model (reading choices in `ITEM.md`)

* **One run** (`run`) is an `ADVPOS` program on the labels `G × Y × Unit`: the start label `(0, 0)`,
  `U₀ = F_G ⊗ I`, one query, `U₁ = F_G ⊗ I`. The query is `ADVPOS`'s `xorQuery Unit f`,
  `|g, y⟩ ↦ |g, y + f(g)⟩` (Lomont's `U_f`), supplied when the program is run, never built in. The
  register `Y` is any finite additive group into which the finite set `X` is encoded (bit strings
  with `⊕` are one case). The trivial third register `Unit` is the workspace `Z` of `xorQuery`.
* **Runs** report the first register `w.1` of the measured label (step 4).
* **`log`** is `log₂`, and `⌈log₂ |G|⌉` is `Nat.clog 2 |G|` (`logG`): Lomont's Appendix D sets
  `r = ⌈log |G|⌉` "giving `|G| ≤ 2^r`".
* **The classical step** outputs the set of `S` independent uniform samples of the solutions of (70)
  (`hspPost`): the output distribution of Lomont's Smith-normal-form route (the claim
  `SmithSampling` proves that the route has this distribution); how the samples are computed is not
  modeled, and no time is claimed.
* **`hspAlg N Y t₁ t₂`** has Lomont's free parameters `t₁, t₂`; `lomontAlg N Y` is the choice
  `t₁ = t₂ = ⌈log₂ |G|⌉ + 1` of Theorem 3.13.
-/

namespace QCertBench.ABHSP

open Matrix Finset QCertBench.DFT QCertBench.ADVPOS
open scoped Kronecker

noncomputable section

variable {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]

/-! ## `F_G` is unitary -/

omit [∀ j, NeZero (N j)] in
lemma card_grp : Fintype.card (Grp N) = ∏ j, N j := by
  simp [Grp, Fintype.card_pi]

lemma conjTranspose_fourier_mul_fourier : (fourier N)ᴴ * fourier N = 1 := by
  ext h h'
  rw [mul_apply, one_apply]
  have hscale : ∀ g : Grp N, star (fourier N g h) * fourier N g h' =
      (scale (Fintype.card (Grp N)) * scale (Fintype.card (Grp N))) *
        ∏ j, (star (root (N j) ^ ((g j : ℕ) * (h j : ℕ))) * root (N j) ^ ((g j : ℕ) * (h' j : ℕ))) := by
    intro g
    simp only [fourier, of_apply, chi, star_mul', star_prod, Finset.prod_mul_distrib]
    rw [← scale, star_scale]
    ring
  simp_rw [conjTranspose_apply, hscale, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun j (x : Fin (N j)) =>
      star (root (N j) ^ ((x : ℕ) * (h j : ℕ))) * root (N j) ^ ((x : ℕ) * (h' j : ℕ)))]
  simp_rw [sum_star_root_pow_mul_root_pow, scale_mul_scale]
  by_cases hh : h = h'
  · subst hh
    simp only [↓reduceIte]
    rw [← Nat.cast_prod, ← card_grp]
    have : (Fintype.card (Grp N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact inv_mul_cancel₀ this
  · simp only [hh, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hh
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]

lemma fourier_mem_unitaryGroup : fourier N ∈ unitaryGroup (Grp N) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact conjTranspose_fourier_mul_fourier N

/-! ## One run -/

/-- `F_G ⊗ I`: the Fourier transform on the first register of the labels `G × Y × Unit`. -/
def fourierFirst (Y : Type*) [Fintype Y] [DecidableEq Y] :
    Matrix (Grp N × Y × Unit) (Grp N × Y × Unit) ℂ :=
  fourier N ⊗ₖ (1 : Matrix (Y × Unit) (Y × Unit) ℂ)

lemma fourierFirst_mem_unitaryGroup (Y : Type*) [Fintype Y] [DecidableEq Y] :
    fourierFirst N Y ∈ unitaryGroup (Grp N × Y × Unit) ℂ :=
  kronecker_mem_unitary (fourier_mem_unitaryGroup N) (one_mem _)

/-- **Lomont §3.5.2, steps (1)–(3)**: one run, `|0⟩|0⟩ ↦ (F_G ⊗ I) U_f (F_G ⊗ I) |0⟩|0⟩`, as an
`ADVPOS` program with one query. Step (4), the measurement, is the `read` of `hspAlg`. -/
def run (Y : Type*) [AddCommGroup Y] [Fintype Y] [DecidableEq Y] : Algorithm (Grp N × Y × Unit) where
  zero := (0, 0, ())
  first := ⟨fourierFirst N Y, fourierFirst_mem_unitaryGroup N Y⟩
  rest := [⟨fourierFirst N Y, fourierFirst_mem_unitaryGroup N Y⟩]

/-! ## The classical step -/

/-- `⌈log₂ |G|⌉`. -/
def logG : ℕ :=
  Nat.clog 2 (Fintype.card (Grp N))

lemma zero_mem_sol {T : ℕ} (ω : Fin T → Grp N) : (0 : Grp N) ∈ sol N ω := by
  simp [sol]

/-- The classical step: the probability that the set of `S` independent uniform samples of the
solutions of (70) is `F`. -/
def hspPost (S : ℕ) {T : ℕ} (ω : Fin T → Grp N) (F : Finset (Grp N)) : ℝ :=
  (#{s ∈ Fintype.piFinset (fun _ : Fin S => sol N ω) | Finset.univ.image s = F} : ℝ) /
    (#(sol N ω) : ℝ) ^ S

lemma hspPost_nonneg (S : ℕ) {T : ℕ} (ω : Fin T → Grp N) (F : Finset (Grp N)) :
    0 ≤ hspPost N S ω F := by
  unfold hspPost
  positivity

lemma hspPost_sum (S : ℕ) {T : ℕ} (ω : Fin T → Grp N) : ∑ F, hspPost N S ω F = 1 := by
  have hpos : (0 : ℝ) < (#(sol N ω) : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨0, zero_mem_sol N ω⟩
  simp only [hspPost, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (pow_ne_zero _ hpos.ne'), ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
    Fintype.card_piFinset_const]
  push_cast
  rfl

/-! ## The algorithm -/

/-- **Lomont §3.5.2, p. 23**, with the free parameters `t₁, t₂`: `T = t₁ + ⌈log₂ |G|⌉` runs, each
reporting the measured first register; then the set of `S = t₂ + ⌈log₂ |G|⌉` independent uniform
samples of the solutions of (70) for the `T` readings. -/
def hspAlg (Y : Type*) [AddCommGroup Y] [Fintype Y] [DecidableEq Y] (t₁ t₂ : ℕ) :
    SamplingAlg (Grp N × Y × Unit) (Grp N) (Finset (Grp N)) where
  prog := run N Y
  read := fun w => w.1
  runs := t₁ + logG N
  post := fun ω => hspPost N (t₂ + logG N) ω
  post_nonneg := fun ω F => hspPost_nonneg N _ ω F
  post_sum := fun ω => hspPost_sum N _ ω

/-- **Lomont Theorem 3.13**'s algorithm: `t₁ = t₂ = ⌈log₂ |G|⌉ + 1`. -/
def lomontAlg (Y : Type*) [AddCommGroup Y] [Fintype Y] [DecidableEq Y] :
    SamplingAlg (Grp N × Y × Unit) (Grp N) (Finset (Grp N)) :=
  hspAlg N Y (logG N + 1) (logG N + 1)

/-- **Lomont Theorem 3.13**, the success event: the output `S` is a subset of `H` that generates
`H`. -/
def Generates (H : AddSubgroup (Grp N)) : Set (Finset (Grp N)) :=
  {S | (S : Set (Grp N)) ⊆ H ∧ AddSubgroup.closure (S : Set (Grp N)) = H}

/-! ## Lomont's matrix `A` of (70) over `ℤ_d` -/

instance lcmN_neZero : NeZero (lcmN N) :=
  ⟨by
    rw [lcmN, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨l, -, hl⟩
    exact NeZero.ne (N l) hl⟩

/-- **Lomont §3.5.2, p. 23**: the system (70) "in matrix form `AX ≡ 0 (mod d)`", with entries
`A_{jl} = α_l g^j_l` in `ℤ_d`. -/
def sysMatrix {T : ℕ} (ω : Fin T → Grp N) : Matrix (Fin T) (Fin k) (ZMod (lcmN N)) :=
  Matrix.of fun j l => ((alpha N l * (ω j l : ℕ) : ℕ) : ZMod (lcmN N))

/-- An unknown `X ∈ ℤ_d^k` of (70) as an element of `G`: `X_l mod N_l` in each coordinate. -/
def reduce (X : Fin k → ZMod (lcmN N)) : Grp N :=
  fun l => ⟨(X l).val % N l, Nat.mod_lt _ (NeZero.pos (N l))⟩

end

end QCertBench.ABHSP
