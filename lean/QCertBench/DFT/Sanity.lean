import QCertBench.DFT.Statement
import QCertBench.DFT.Basic

/-!
# DFT: sanity checks of the definitions

`QCertBench.DFT.Statement` has no hypotheses, so there is nothing that could be vacuous. These
checks are about the definitions `root` and `dft` and the sign and scaling convention (library
issue QI1):

* `root N` is a primitive `N`-th root of unity for `N ≥ 1`, as de Wolf §4.1 says of `ω_N`.
* `F₁ = (1)`.
* **QI1 against Mathlib.** Mathlib's `ZMod.dft` is `𝓕 Φ k = ∑_j e^{-2πi jk/N} Φ j`: minus sign, no
  normalization. Read on the labels `0, …, N-1`, it is `√N · F_N^†`, so it is not `F_N`.
* **QI1 against CIRCUIT.** CIRCUIT's `R_s = diag(1, e^{2πi/2^s})` (de Wolf §4.5) has the phase
  `ω_{2^s}` of this item's `root (2^s)`, the same `+` sign.
-/

namespace QCertBench.DFT

open Matrix

noncomputable section

/-- de Wolf §4.1: "`ω_N = e^{2πi/N}` be an `N`-th primitive root of unity". -/
example (N : ℕ) (hN : N ≠ 0) : IsPrimitiveRoot (root N) N :=
  isPrimitiveRoot_root hN

/-- `F₁ = (1)`. -/
example : dft 1 = 1 := by
  ext j k
  fin_cases j; fin_cases k
  simp [dft_apply, scale]

/-- QI1: Mathlib's `ZMod.dft` is `√N · F_N^†`, not `F_N`, when `Φ : ZMod N → ℂ` is read on the
labels `0, …, N-1`. -/
theorem zmod_dft_eq (N : ℕ) [NeZero N] (Φ : ZMod N → ℂ) (k : Fin N) :
    ZMod.dft Φ ((k : ℕ) : ZMod N) =
      ((Real.sqrt N : ℝ) : ℂ) * ((dft N)ᴴ *ᵥ fun j : Fin N => Φ ((j : ℕ) : ZMod N)) k := by
  have hs : ((Real.sqrt N : ℝ) : ℂ) * scale N = 1 := by
    rw [scale, mul_inv_cancel₀]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos N)))
  have hbij : Function.Bijective (fun j : Fin N => ((j : ℕ) : ZMod N)) := by
    refine ⟨fun a b h => Fin.ext ?_, fun x => ⟨⟨x.val, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩⟩
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using this
  rw [ZMod.dft_apply,
    ← hbij.sum_comp (fun x => ZMod.stdAddChar (-(x * ((k : ℕ) : ZMod N))) • Φ x)]
  simp only [mulVec, dotProduct, conjTranspose_dft_apply, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, hs, one_mul]
  congr 1
  have hjk : (-(((j : ℕ) : ZMod N) * ((k : ℕ) : ZMod N))) =
      ((-(((k : ℕ) : ℤ) * ((j : ℕ) : ℤ)) : ℤ) : ZMod N) := by
    push_cast
    ring
  rw [hjk, ZMod.stdAddChar_coe, root, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- QI1: CIRCUIT's `R_s` gate (`phase (2π/2^s)`) has the phase `ω_{2^s} = root (2^s)`. -/
theorem phase_R_eq_root (s : ℕ) :
    Complex.exp (((2 * Real.pi / 2 ^ s : ℝ) : ℂ) * Complex.I) = root (2 ^ s) := by
  rw [root]
  congr 1
  push_cast
  ring

end

end QCertBench.DFT
