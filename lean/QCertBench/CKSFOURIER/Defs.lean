import QCertBench.QLSFROMAPPROX.Statement
import QCertBench.FOURIER1X.Statement
import QCertBench.QPE.Defs

/-!
# CKSFOURIER: definitions (frozen)

Item `CKSFOURIER` (`items/CKSFOURIER/ITEM.md`), library block `cksfourier` (family CKS). Source: A. M. Childs,
R. Kothari, R. D. Somma, *Quantum algorithm for systems of linear equations with exponentially improved dependence on
precision*, arXiv:1511.02306**v2** (`CKS`), Theorem 3 (p. 4), its proof (§3.1, p. 12; (52), p. 15) and Lemma 8 (p. 8).

## The Fourier terms of `h` (CKS (18), (29), (52))

Item FOURIER1X's `h(x) = (i/√(2π)) Σ_{j<J} Δ_y Σ_{k=−K}^{K} Δ_z z_k e^{−z_k²/2} e^{−ixy_jz_k}` (its `hFun`) is a linear
combination `Σ_i α_i T_i(x)` with, for each pair `(j, k)` with `0 ≤ j < J` and `k ≠ 0`,
* `α_i = Δ_yΔ_z|z_k|e^{−z_k²/2}/√(2π) > 0` (`lcuCoeff`; CKS (29));
* `T_i(x) = i·sgn(k)·e^{−ixt_i}` with the evolution time `t_i = y_jz_k` (`lcuTerm`, `simTime`; CKS (52):
  `U = i Σ_{j,k} |j,k⟩⟨j,k| ⊗ sgn(k)e^{−iAy_jz_k}`).

The term with `k = 0` is zero (`z_0 = 0`) and is left out, so every `α_i > 0` (Corollary 10's hypothesis). The
`J · 2K` pairs are numbered `i = 0, …, J·2K − 1` (`nTerms`): `j = ⌊i/2K⌋` (`termJ`) and, with `r = i mod 2K`,
`k = r − K` for `r < K` and `k = r − K + 1` for `r ≥ K` (`termK`), so `k` runs over `−K, …, −1, 1, …, K`.

## Lemma 8's circuit (CKS p. 8)

`binaryCircuit n s Y` is the product over `j < n` of `c-Y^{2^j}` on the system register, controlled by the qubit of
the `n`-qubit index register that carries `2^j` in the binary encoding of item CIRCUIT's `toNat` (item QPE's
`devWires`; CIRCUIT's `controlled` and `embed`).
-/

namespace QCertBench.CKSFOURIER

open QCertBench.CIRCUIT QCertBench.FOURIER1X

noncomputable section

/-- The number of terms, `J · 2K`: pairs `(j, k)` with `0 ≤ j < J` and `k ∈ {−K, …, −1, 1, …, K}`. -/
def nTerms (J K : ℕ) : ℕ := J * (2 * K)

/-- The `j` of term `i`: `⌊i/2K⌋`. -/
def termJ (K i : ℕ) : ℕ := i / (2 * K)

/-- The `k` of term `i`: with `r = i mod 2K`, `k = r − K` for `r < K` and `k = r − K + 1` for `r ≥ K`. -/
def termK (K i : ℕ) : ℤ :=
  if i % (2 * K) < K then ((i % (2 * K) : ℕ) : ℤ) - K else ((i % (2 * K) : ℕ) : ℤ) - K + 1

/-- The evolution time of term `i`: `t_i = y_jz_k` (FOURIER1X's grids `y_j = jΔ_y`, `z_k = kΔ_z`). -/
def simTime (K : ℕ) (Δy Δz : ℝ) (i : ℕ) : ℝ :=
  gridY Δy (termJ K i) * gridZ Δz (termK K i)

/-- The coefficient of term `i` (CKS (29)): `α_i = Δ_yΔ_z|z_k|e^{−z_k²/2}/√(2π)`. -/
def lcuCoeff (K : ℕ) (Δy Δz : ℝ) (i : ℕ) : ℝ :=
  Δy * Δz * |gridZ Δz (termK K i)| * Real.exp (-(gridZ Δz (termK K i)) ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- The function of term `i` (CKS (52)): `T_i(x) = i·sgn(k)·e^{−ixt_i}`. -/
def lcuTerm (K : ℕ) (Δy Δz : ℝ) (i : ℕ) (x : ℝ) : ℂ :=
  Complex.I * ((termK K i).sign : ℂ) * Complex.exp (-Complex.I * ((x * simTime K Δy Δz i : ℝ) : ℂ))

/-- **`c-Y^{2^j}`** (CKS Lemma 8's proof): `Y^{2^j}` on the system register, controlled by the qubit of the index
register that carries `2^j` (item QPE's `devWires`: control wire `n − 1 − j`, target wires the last `s`). -/
def ctrlPow (n s : ℕ) (Y : Op s) (j : Fin n) : Op (n + s) :=
  embed (QPE.devWires n s j) (controlled (Y ^ 2 ^ (j : ℕ)))

/-- **Lemma 8's circuit**: the product of `c-Y^{2^j}` over `j < n`. -/
def binaryCircuit (n s : ℕ) (Y : Op s) : Op (n + s) :=
  ((List.finRange n).map (ctrlPow n s Y)).prod

end

end QCertBench.CKSFOURIER
