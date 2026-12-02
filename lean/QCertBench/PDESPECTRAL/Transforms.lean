import QCertBench.PDESPECTRAL.Statement
import QCertBench.DFT.Basic

/-!
# PDESPECTRAL: the transforms of §4.1

* `eq415`: `F^s_n = S_n F_n R_n` (4.15), entry by entry: the exponents agree,
  `(k − m)(l − h) = −m(l − h) + kl − kh` with `m = ⌊n/2⌋`, `h = (n+1)/2`.
* `qsftUnitary`: `F_n` is unitary (item DFT), and so are the diagonal phases `S_n`, `R_n`.
* `eq425`: `P_n = F_n T_n F_n⁻¹` (4.25): `T_n = diag(ω^{nk})` with `ω = e^{2πi/(n+1)}`, so
  `(F_n T_n F_n^†)_{lm} = (1/(n+1)) ∑_k ω^{−mk} ω^{(l+n)k}`, which is `1` if `m ≡ l − 1` and `0`
  otherwise (DFT's orthogonality of the roots of unity).
* `eq419`, `eq426`: the `d`-dimensional transforms are tensor powers, since `√(a^d) = (√a)^d`.
-/

namespace QCertBench.PDESPECTRAL

open Matrix Complex Finset

noncomputable section

/-- `ω_N^m = exp(2πim/N)`. -/
lemma root_pow_eq_exp (N m : ℕ) :
    DFT.root N ^ m = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / N) := by
  rw [DFT.root, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- `exp(tI)` has modulus one: `star (exp(tI)) * exp(tI) = 1`. -/
lemma star_exp_mul_exp (t : ℝ) :
    star (Complex.exp (t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

/-- A diagonal matrix whose entries are `exp(tI)` is unitary. -/
lemma diagonal_exp_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℝ) :
    diagonal (fun i => Complex.exp (t i * Complex.I)) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext i
  exact star_exp_mul_exp (t i)

theorem eq415 : Eq415 := by
  intro n
  ext l k
  have hN : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [rPhase, sPhase, mul_diagonal, diagonal_mul, DFT.dft_apply, root_pow_eq_exp]
  simp only [qsft, of_apply, DFT.scale]
  push_cast
  rw [show ∀ (a b c s : ℂ), Complex.exp a * (s * Complex.exp b) * Complex.exp c =
      s * Complex.exp (a + b + c) from fun a b c s => by
    rw [Complex.exp_add, Complex.exp_add]; ring]
  congr 2
  field_simp
  ring

theorem qsftUnitary : QSFTUnitary := by
  intro n
  rw [eq415 n]
  refine mul_mem (mul_mem ?_ (DFT.dft_mem_unitaryGroup (n + 1))) ?_
  · have hS : sPhase n = diagonal fun l : Fin (n + 1) => Complex.exp
        (((-(2 * Real.pi * ((n / 2 : ℕ) : ℝ) * (((l : ℕ) : ℝ) - ((n : ℝ) + 1) / 2) /
          ((n : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) := by
      unfold sPhase
      congr 1
      funext l
      congr 1
      push_cast
      ring
    rw [hS]
    exact diagonal_exp_mem_unitaryGroup _
  · have hR : rPhase n = diagonal fun k : Fin (n + 1) => Complex.exp
        (((-(2 * Real.pi * ((k : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) / ((n : ℝ) + 1)) : ℝ) : ℂ) *
          Complex.I) := by
      unfold rPhase
      congr 1
      funext k
      congr 1
      push_cast
      ring
    rw [hR]
    exact diagonal_exp_mem_unitaryGroup _

/-- `√(a^d) = (√a)^d` for `a ≥ 0`. -/
lemma sqrt_pow' {a : ℝ} (ha : 0 ≤ a) (d : ℕ) : Real.sqrt (a ^ d) = Real.sqrt a ^ d := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg a) d), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt ha]

theorem eq419 : Eq419 := by
  intro n d
  ext l k
  simp only [qsftMulti, tensorPow, qsft, of_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    sqrt_pow' (by positivity) d]
  push_cast
  rw [inv_pow]

theorem eq426 : Eq426 := by
  intro n d
  ext l k
  simp only [qctMulti, tensorPow, qct, of_apply]
  rw [sqrt_pow' (by positivity) d]
  push_cast
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- `T_n` has the entries `ω^{nk}`, `ω = e^{2πi/(n+1)}`. -/
lemma tPhase_entry (n : ℕ) (k : Fin (n + 1)) :
    Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / ((n : ℂ) + 1))) =
      DFT.root (n + 1) ^ (n * (k : ℕ)) := by
  have h1 : DFT.root (n + 1) ^ (n * (k : ℕ)) * DFT.root (n + 1) ^ (k : ℕ) = 1 := by
    rw [← pow_add, show n * (k : ℕ) + k = (n + 1) * k by ring, pow_mul, DFT.root_pow_self,
      one_pow]
  have h2 : Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / ((n : ℂ) + 1))) *
      DFT.root (n + 1) ^ (k : ℕ) = 1 := by
    rw [root_pow_eq_exp, ← Complex.exp_add]
    push_cast
    rw [neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (pow_ne_zero _ (DFT.root_ne_zero _)) (h2.trans h1.symm)

/-- `ω_N^a = ω_N^{a mod N}`. -/
lemma root_pow_mod (N a : ℕ) : DFT.root N ^ a = DFT.root N ^ (a % N) := by
  conv_lhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, DFT.root_pow_self, one_pow, one_mul]

/-- The index `l − 1 mod (n+1)` is `l + n`; `m = l + n` exactly when `l = m + 1`. -/
lemma shift_iff (n : ℕ) (l m : Fin (n + 1)) :
    l = m + 1 ↔ (m : ℕ) = ((l : ℕ) + n) % (n + 1) := by
  have hl := l.isLt
  have hm := m.isLt
  have h1 : ((l : ℕ) + n) % (n + 1) = if (l : ℕ) = 0 then n else (l : ℕ) - 1 := by
    split_ifs with h
    · rw [h, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have h2 : ((m + 1 : Fin (n + 1)) : ℕ) = if (m : ℕ) = n then 0 else (m : ℕ) + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [Fin.ext_iff, h1, h2]
  split_ifs <;> omega

theorem eq425 : Eq425 := by
  intro n
  rw [DFT.inv_dft]
  ext l m
  have hN : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  set l' : Fin (n + 1) := ⟨((l : ℕ) + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hl'
  -- `(F T F^†)_{lm} = scale² ∑_k star(ω^{km}) ω^{k l'}`
  have key : (DFT.dft (n + 1) * tPhase n * (DFT.dft (n + 1))ᴴ) l m =
      DFT.scale (n + 1) * DFT.scale (n + 1) *
        ∑ k : Fin (n + 1), star (DFT.root (n + 1) ^ ((k : ℕ) * (m : ℕ))) *
          DFT.root (n + 1) ^ ((k : ℕ) * (l' : ℕ)) := by
    rw [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tPhase, mul_diagonal, conjTranspose_apply, DFT.dft_apply, DFT.dft_apply, star_mul',
      DFT.star_scale, tPhase_entry]
    have : DFT.root (n + 1) ^ ((l : ℕ) * (k : ℕ)) * DFT.root (n + 1) ^ (n * (k : ℕ)) =
        DFT.root (n + 1) ^ ((k : ℕ) * (l' : ℕ)) := by
      rw [← pow_add, root_pow_mod, hl']
      rw [root_pow_mod (n + 1) ((k : ℕ) * (((l : ℕ) + n) % (n + 1)))]
      congr 1
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show (l : ℕ) * k + n * k = k * (l + n) by ring]
    rw [← this, mul_comm (m : ℕ) (k : ℕ)]
    ring
  rw [key, DFT.sum_star_root_pow_mul_root_pow, DFT.scale_mul_scale]
  simp only [cyc, of_apply]
  have hiff : l = m + 1 ↔ m = l' := by
    rw [shift_iff, Fin.ext_iff]
  by_cases h : l = m + 1
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h), inv_mul_cancel₀ hN]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (hiff.2 e)), mul_zero]

end

end QCertBench.PDESPECTRAL
