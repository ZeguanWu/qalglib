import QCertBench.DLOG.Statement
import QCertBench.QFT.Basic
import QCertBench.CIRCUIT.Main
import QCertBench.LCUEXACT.Basic

/-!
# DLOG: the state (6.3) and the probabilities (6.4)

* `amp63`: the amplitude of `|c, d, y⟩` in (6.3) is `(1/((p−1)q)) ∑_{a,b : g^a x^{−b} = y} e^{2πi(ac+bd)/q}`;
* `gxPow_eq_iff`: `g^a x^{−b} ≡ g^j` iff `a − rb ≡ j (mod p − 1)`;
* `eq64 : Eq64`.
-/

namespace QCertBench.DLOG

open Matrix QCertBench.CIRCUIT QCertBench.QFT Complex Finset
open scoped Kronecker

noncomputable section

/-! ## Labels -/

lemma toNat_lab' (n v : ℕ) : toNat (lab n v) = v % 2 ^ n := by
  rw [← labelEquiv_apply, lab, Equiv.apply_symm_apply]

lemma toNat_lab_of_lt {n v : ℕ} (hv : v < 2 ^ n) : toNat (lab n v) = v := by
  rw [toNat_lab', Nat.mod_eq_of_lt hv]

lemma lab_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : lab n a = lab n b ↔ a = b := by
  constructor
  · intro h
    have := congrArg toNat h
    rwa [toNat_lab_of_lt ha, toNat_lab_of_lt hb] at this
  · rintro rfl
    rfl

/-! ## Measuring every wire -/

lemma eval_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → State n) (z : Qubits n) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  have h := map_sum (EuclideanSpace.proj (𝕜 := ℂ) z) f s
  simpa using h

lemma measAll_apply {n : ℕ} (φ : State n) (z : Qubits n) : measAll n z φ = φ z • ket z := by
  ext x
  rw [measAll, measProj_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  have hx : x ∘ (Function.Embedding.refl (Fin n)) = x := rfl
  rw [hx]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

lemma prob_measAll {n : ℕ} (φ : State n) (z : Qubits n) : prob (measAll n) φ z = ‖φ z‖ ^ 2 := by
  rw [prob, measAll_apply, norm_smul, norm_ket, mul_one]

/-! ## The Fourier transforms -/

lemma act_fourier2_ket {m k : ℕ} (a b : Qubits m) (y : Qubits k) :
    act (fourier2 m k) (ket (Fin.append (Fin.append a b) y)) =
      tensor (tensor (act (qftOp m) (ket a)) (act (qftOp m) (ket b))) (ket y) := by
  rw [← tensor_ket, ← tensor_ket, fourier2, act_reindex_kronecker, act_reindex_kronecker, act_one,
    ContinuousLinearMap.one_apply]

lemma act_qftOp_ket_apply {m : ℕ} (a c : Qubits m) :
    act (qftOp m) (ket a) c =
      ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * DFT.root (2 ^ m) ^ (toNat c * toNat a) := by
  rw [act_qftOp_ket, eval_sum, Finset.sum_eq_single c]
  · simp [ket_apply]
  · intro j _ hj
    simp [ket_apply, Ne.symm hj]
  · simp

lemma root_pow_eq (m c a : ℕ) :
    DFT.root (2 ^ m) ^ (c * a) = ephase (2 ^ m) ((a : ℝ) * c) := by
  rw [DFT.root, ← Complex.exp_nat_mul, ephase]
  congr 1
  push_cast
  ring

lemma sqrt_inv_sq (m : ℕ) :
    ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ = (((2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

/-- **The amplitude of `|c, d, y⟩` in (6.3).** -/
theorem amp63 (p g x m k c d y : ℕ) (hpm : p ≤ 2 ^ m) (hc : c < 2 ^ m) (hd : d < 2 ^ m) :
    state63 p g x m k (lab3 m k c d y) =
      ((((p - 1 : ℕ) : ℝ) * 2 ^ m : ℝ) : ℂ)⁻¹ *
        ∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1),
          if lab k (gxPow p g x a b) = lab k y then
            ephase (2 ^ m) ((a : ℝ) * c + (b : ℝ) * d) else 0 := by
  rw [state63, state61, map_smul, map_sum, PiLp.smul_apply, eval_sum, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_sum, eval_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha' : a < 2 ^ m := by
    have := Finset.mem_range.1 ha
    omega
  have hb' : b < 2 ^ m := by
    have := Finset.mem_range.1 hb
    omega
  simp only [lab3]
  rw [act_fourier2_ket, LCUEXACT.tensor_append, LCUEXACT.tensor_append, act_qftOp_ket_apply,
    act_qftOp_ket_apply, toNat_lab_of_lt hc, toNat_lab_of_lt hd, toNat_lab_of_lt ha',
    toNat_lab_of_lt hb', ket_apply, root_pow_eq, root_pow_eq]
  have he : ephase (2 ^ m) ((a : ℝ) * c) * ephase (2 ^ m) ((b : ℝ) * d) =
      ephase (2 ^ m) ((a : ℝ) * c + (b : ℝ) * d) := by
    rw [ephase, ephase, ephase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e3 : ((((p - 1 : ℕ) : ℝ) * 2 ^ m : ℝ) : ℂ)⁻¹ =
      (((p - 1 : ℕ) : ℂ))⁻¹ * ((((2 ^ m : ℕ) : ℝ) : ℂ))⁻¹ := by
    push_cast
    rw [mul_inv]
  by_cases hh : lab k (gxPow p g x a b) = lab k y
  · rw [if_pos hh.symm, if_pos hh, ← he, e3, ← sqrt_inv_sq]
    ring
  · rw [if_neg (fun e => hh e.symm), if_neg hh]
    simp

/-! ## The condition `g^a x^{−b} ≡ g^j` -/

lemma setting_prime {p g x r m k : ℕ} (h : Setting p g x r m k) : p.Prime :=
  h.1

lemma setting_three {p g x r m k : ℕ} (h : Setting p g x r m k) : 3 ≤ p := by
  obtain ⟨hp, -, -, -, h1, h2, -⟩ := h
  by_contra hlt
  have hp2 : p = 2 := by
    have := hp.two_le
    omega
  subst hp2
  have hm1 : 2 < 2 ^ m := h1
  have hm2 : 2 ^ m < 4 := by simpa using h2
  have : m < 2 := by
    by_contra hm
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases m <;> simp at hm1 hm2

lemma gen_ne_zero {p g x r m k : ℕ} (h : Setting p g x r m k) : (g : ZMod p) ≠ 0 := by
  intro h0
  have hord := h.2.1
  rw [h0] at hord
  have h3 := setting_three h
  haveI : Fact p.Prime := ⟨h.1⟩
  have : orderOf (0 : ZMod p) = 0 := orderOf_eq_zero_iff'.2 fun n hn => by
    rw [zero_pow hn.ne']
    exact zero_ne_one
  omega

/-- `g^a x^{−b} ≡ g^j (mod p)` iff `a − rb ≡ j (mod p − 1)`. -/
theorem gxPow_eq_iff {p g x r m k : ℕ} (h : Setting p g x r m k) (a b j : ℕ) :
    gxPow p g x a b = ((g : ZMod p) ^ j).val ↔
      ((a : ZMod (p - 1)) - (r : ZMod (p - 1)) * b = j) := by
  haveI : Fact p.Prime := ⟨h.1⟩
  have hg := gen_ne_zero h
  set u : (ZMod p)ˣ := Units.mk0 _ hg with hu
  have hord : orderOf u = p - 1 := by
    rw [← orderOf_units, hu, Units.val_mk0]
    exact h.2.1
  have hx : (x : ZMod p) = ((u ^ r : (ZMod p)ˣ) : ZMod p) := by
    rw [h.2.2.2.1, Units.val_pow_eq_pow_val, hu, Units.val_mk0]
  rw [gxPow, ZMod.val_injective p |>.eq_iff, hx]
  have hl : ((g : ZMod p) ^ a * (((u ^ r : (ZMod p)ˣ) : ZMod p))⁻¹ ^ b) =
      ((u ^ ((a : ℤ) - r * b) : (ZMod p)ˣ) : ZMod p) := by
    simp only [_root_.zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val, zpow_natCast, _root_.zpow_mul,
      Units.val_pow_eq_pow_val, hu, Units.val_mk0, inv_pow]
  have hr :
 (g : ZMod p) ^ j = ((u ^ (j : ℤ) : (ZMod p)ˣ) : ZMod p) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hu, Units.val_mk0]
  rw [hl, hr, Units.val_inj, zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]

/-! ## (6.4) -/

theorem eq64 : Eq64 := by
  intro p g x r m k h c d j hc hd hj
  have hpm : p ≤ 2 ^ m := h.2.2.2.2.1.le
  rw [probOut, prob_measAll, amp63 p g x m k c d _ hpm hc hd]
  congr 3
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hk := h.2.2.2.2.2.2
  haveI : Fact p.Prime := ⟨h.1⟩
  have hy1 : gxPow p g x a b < 2 ^ k := lt_of_lt_of_le (ZMod.val_lt _) hk
  have hy2 : ((g : ZMod p) ^ j).val < 2 ^ k := lt_of_lt_of_le (ZMod.val_lt _) hk
  simp only [lab_inj hy1 hy2, gxPow_eq_iff h]

end

end QCertBench.DLOG
