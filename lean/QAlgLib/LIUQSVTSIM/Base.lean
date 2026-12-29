import QAlgLib.LIUQSVTSIM.Statement
import QAlgLib.LIUQSVTSIM.Wires
import QAlgLib.QEVT.Theorem56
import QAlgLib.BLOCKENC.Main
import QAlgLib.QSVTGIBBS.Spectral

/-!
# LIUQSVTSIM: a block-encoding of `e^{itA}/2`

GSLW (arXiv:1806.01838v1), proof of Theorem 58: the polynomials for `cos` and `sin` are combined "using
the same method as Theorem 56". That circuit is item `QEVT`'s, on the wires `c`, `b`, the `a` ancillas
of `U` and the system: Hadamards on `c` and `b`, the core, Hadamards. Its core applies the even
polynomial (with `U†`) when `c = 0` and the odd one (with `U`) when `c = 1`. For a complex combination
"one needs to add a (controlled) phase `e^{iπ/2}`" (GSLW p. 49): here the phase gate `S` on `c`.

* `baseOp`: the operator of this circuit. `block_base`: its block is `¼ ∑_{c,b} i^c ⟨0|W_{c,b}|0⟩`.
* `exists_base`: for an exact block-encoding of a Hermitian `A` the block is
  `½(P_c(A/α) + i P_s(A/α))`.
* `norm_evolution_sub_le`: if `P_c` and `P_s` are within `ε` of `cos(αtx)` and `sin(αtx)` on `[−1, 1]`,
  then `P_c(A/α) + i P_s(A/α)` is within `2ε` of `e^{itA}` (the eigenvalues of `A/α` lie in `[−1, 1]`).
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix Polynomial QAlgLib.CIRCUIT QAlgLib.QSVT QAlgLib.QEVT
open QAlgLib.BLOCKENC (IsBlockEncoding)
open QAlgLib.QSPCHAR (HasParity IsEvenPoly IsOddPoly)
open QAlgLib.QSVTGIBBS (exists_eigen fn fn_add fn_smul aeval_eq_fn norm_fn_le abs_eigen_le)
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {a n : ℕ}

/-! ### The circuit's operator and its block -/

/-- The phase gate `S = diag(1, i)`, the print's `e^{iπ/2}` on `c = 1`. -/
def sMat : Op 1 :=
  (Gate.phase (Real.pi / 2)).mat

theorem act_sMat_ket (c : Fin 2) : act sMat (ket ![c]) = Complex.I ^ (c : ℕ) • ket ![c] := by
  have h : sMat = op1 !![1, 0; 0, Complex.I] := by
    show op1 (phaseMat (Real.pi / 2)) = _
    rw [phaseMat]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  rw [h, act_op1_ket]
  fin_cases c <;> simp

/-- The operator of the circuit of Theorem 56 with the extra phase: Hadamards, `S` on `c`, the core,
Hadamards (in time order). -/
def baseOp (U : Op (a + n)) (φN : ℝ) (L : List (ℝ × ℝ)) : Op (1 + (1 + (a + n))) :=
  Circuit.eval (QEVT.Sym.mat U) hads * Circuit.eval (QEVT.Sym.mat U) (core φN L) *
    embed (wC a n) sMat * Circuit.eval (QEVT.Sym.mat U) hads

theorem act_sMat_st (c b : Fin 2) (v : State (a + n)) :
    act (embed (wC a n) sMat) (st c b v) = Complex.I ^ (c : ℕ) • st c b v := by
  rw [st, act_wC, act_sMat_ket, tensor_smul_left]

/-- **The entries of the block**, as inner products (compare `QEVT.inner_full`). -/
theorem inner_base (U : Op (a + n)) (φN : ℝ) (L : List (ℝ × ℝ)) (u v : State (a + n)) :
    ⟪st 0 0 u, act (baseOp U φN L) (st 0 0 v)⟫_ℂ =
      (1 / 4 : ℂ) * ∑ c : Fin 2, ∑ b : Fin 2, Complex.I ^ (c : ℕ) * ⟪u, W U φN L c b v⟫_ℂ := by
  have h2 := inv_sqrt_two_mul_self
  have hin : act (Circuit.eval (QEVT.Sym.mat U) hads) (st 0 0 v) =
      (1 / 2 : ℂ) • ∑ c : Fin 2, ∑ b : Fin 2, st c b v := by
    rw [st, act_hads]
    exact tensor_plus_plus v
  rw [baseOp, act_mul, act_mul, act_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hin]
  simp only [map_smul, map_sum, act_sMat_st, act_core]
  simp only [st, act_hads, inner_smul_right, inner_sum, QUBITIZATION.inner_tensor, inner_H_ket,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show (1 / 4 : ℂ) = (1 / 2) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) by
    rw [h2]; norm_num]
  ring

/-- The system's wires: the last `n` of `c`, `b`, ancillas, system. -/
def sysW (a n : ℕ) : Fin n ↪ Fin (1 + (1 + (a + n))) :=
  (Fin.natAddEmb a).trans (wR a n)

theorem fill_sysW (y : Qubits n) :
    fill (sysW a n) y = Fin.append ![0] (Fin.append ![0] (Fin.append (0 : Qubits a) y)) := by
  symm
  refine (eq_fill_iff _ _ _).2 ⟨fun j hj => ?_, funext fun i => ?_⟩
  · refine Fin.addCases (fun i _ => ?_) (fun i hi => ?_) j hj
    · rw [Fin.append_left, Fin.fin_one_eq_zero i]
      rfl
    · refine Fin.addCases (fun i _ => ?_) (fun i hi => ?_) i hi
      · rw [Fin.append_right, Fin.append_left, Fin.fin_one_eq_zero i]
        rfl
      · refine Fin.addCases (fun i _ => ?_) (fun i hi => absurd rfl (hi i)) i hi
        rw [Fin.append_right, Fin.append_right, Fin.append_left]
        rfl
  · show Fin.append ![0] (Fin.append ![0] (Fin.append (0 : Qubits a) y))
      (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd a i))) = y i
    rw [Fin.append_right, Fin.append_right, Fin.append_right]

/-- **The block**: `¼ ∑_c i^c ∑_b ⟨0|W_{c,b}|0⟩`. -/
theorem block_base (U : Op (a + n)) (φN : ℝ) (L : List (ℝ × ℝ)) :
    (Jd (sysW a n))ᴴ * baseOp U φN L * Jd (sysW a n) =
      (1 / 4 : ℂ) • ∑ c : Fin 2, Complex.I ^ (c : ℕ) • ∑ b : Fin 2, compress (W U φN L c b) := by
  ext y y'
  rw [mul_Jd_apply, conjTranspose_Jd_mul_apply, ← inner_ket_act (baseOp U φN L), fill_sysW, fill_sysW,
    ket_lab, ket_lab, inner_base]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, compress, of_apply, Finset.mul_sum]

/-! ### The block for two given polynomials -/

/-- **A block-encoding of `½(P_c + i P_s)(A/α)`** (GSLW, proofs of Theorems 56 and 58). The phases
depend on the two polynomials only. -/
theorem exists_base (a n : ℕ) {k : ℕ} (hk : 1 ≤ k) {Pc Ps : ℝ[X]} (hcd : Pc.natDegree ≤ 2 * k)
    (hsd : Ps.natDegree ≤ 2 * k + 1) (hce : IsEvenPoly Pc) (hso : IsOddPoly Ps)
    (hcb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pc.eval x| ≤ 1)
    (hsb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Ps.eval x| ≤ 1) :
    ∃ (φN : ℝ) (L : List (ℝ × ℝ)), L.length = 2 * k ∧
      ∀ (α : ℝ) (A : Op n) (U : Op (a + n)), IsBlockEncoding α a 0 A U → A.IsHermitian →
        (Jd (sysW a n))ᴴ * baseOp U φN L * Jd (sysW a n) =
          (1 / 2 : ℂ) • (aeval ((α : ℂ)⁻¹ • A) Pc + Complex.I • aeval ((α : ℂ)⁻¹ • A) Ps) := by
  have hsp : HasParity Ps ((2 * k + 1 : ℕ) : ℤ) :=
    Or.inr ⟨by exact_mod_cast odd_two_mul_add_one k, hso⟩
  have hcp : HasParity Pc ((2 * k : ℕ) : ℤ) := Or.inl ⟨by exact_mod_cast even_two_mul k, hce⟩
  obtain ⟨Qs, hres, -, Φs, hAs⟩ := QSPREAL.corollary10_of_le (2 * k + 1) (by omega) Ps
    (natDegree_le_iff_degree_le.mp hsd) hsp hsb
  obtain ⟨Qc, hrec, -, Φc, hAc⟩ := QSPREAL.corollary10_of_le (2 * k) (by omega) Pc
    (natDegree_le_iff_degree_le.mp hcd) hcp hcb
  have hne : List.ofFn Φs ≠ [] := by simp
  have hlen : (List.ofFn Φs).length = 2 * k + 1 := by simp
  have hsnd : (List.zip (List.ofFn Φc) (List.ofFn Φs).dropLast).map Prod.snd =
      (List.ofFn Φs).dropLast := List.map_snd_zip (by simp [List.length_dropLast])
  have hfst : (List.zip (List.ofFn Φc) (List.ofFn Φs).dropLast).map Prod.fst = List.ofFn Φc :=
    List.map_fst_zip (by simp [List.length_dropLast])
  refine ⟨(List.ofFn Φs).getLast hne, List.zip (List.ofFn Φc) (List.ofFn Φs).dropLast,
    by simp [List.length_zip, List.length_dropLast], ?_⟩
  intro α A U hBE hH
  have hAα : ‖A‖ ≤ α := by
    have := BLOCKENC.statement.1 n a α 0 A U hBE
    rwa [add_zero] at this
  have hBE' : IsBlockEncoding α a 0 A Uᴴ := by
    have := BEPROD.isBlockEncoding_conjTranspose hBE
    rwa [hH.eq] at this
  have hbs := branch hBE hH hAα hres hAs hsp
  have hbc := branch hBE' hH hAα hrec hAc hcp
  rw [zero_div, Real.sqrt_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hbs hbc
  rw [block_base, Fin.sum_univ_two, sum_compress_W_zero U Φc _ _ hfst,
    sum_compress_W_one U Φs _ hsnd, hbs, hbc, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul]
  module

/-! ### The distance to `e^{itA}` -/

theorem fn_sub {s : ℕ} {u : OrthonormalBasis (Qubits s) ℂ (State s)} (f g : Qubits s → ℂ) :
    fn u f - fn u g = fn u (f - g) := by
  rw [sub_eq_add_neg f, ← neg_one_smul ℂ g, fn_add, fn_smul, neg_one_smul, ← sub_eq_add_neg]

/-- `P(A/α)` for a real polynomial, in an eigenbasis of `A`. -/
theorem aeval_smul_eq_fn {s : ℕ} {u : OrthonormalBasis (Qubits s) ℂ (State s)} {A : Op s}
    {E : Qubits s → ℝ} (hE : ∀ i, act A (u i) = (E i : ℂ) • u i) (α : ℝ) (P : ℝ[X]) :
    aeval ((α : ℂ)⁻¹ • A) P = fn u fun i => ((P.eval (α⁻¹ * E i) : ℝ) : ℂ) := by
  have hE' : ∀ i, act ((α : ℂ)⁻¹ • A) (u i) = ((α⁻¹ * E i : ℝ) : ℂ) • u i := by
    intro i
    have h1 : act ((α : ℂ)⁻¹ • A) (u i) = (α : ℂ)⁻¹ • act A (u i) := by
      rw [act_smul]
      rfl
    rw [h1, hE, smul_smul]
    push_cast
    rfl
  rw [← aeval_map_algebraMap ℂ, aeval_eq_fn hE']
  congr 1
  funext i
  rw [eval_map_algebraMap, show (((α⁻¹ * E i : ℝ) : ℂ)) = algebraMap ℝ ℂ (α⁻¹ * E i) from rfl,
    aeval_algebraMap_apply_eq_algebraMap_eval]
  rfl

/-- **The polynomials at `A/α` against `e^{itA}`.** -/
theorem norm_evolution_sub_le {α t : ℝ} (hα : 0 < α) {A : Op n} (hA : A.IsHermitian) (hAα : ‖A‖ ≤ α)
    {Pc Ps : ℝ[X]} {ε : ℝ} (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |Real.cos (α * t * x) - Pc.eval x| ≤ ε ∧ |Real.sin (α * t * x) - Ps.eval x| ≤ ε) :
    ‖evolution A t -
      (aeval ((α : ℂ)⁻¹ • A) Pc + Complex.I • aeval ((α : ℂ)⁻¹ • A) Ps)‖ ≤ 2 * ε := by
  obtain ⟨u, E, hE⟩ := exists_eigen hA
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hb 0 (by simp)).1
  have h1 : evolution A t = fn u fun i => Complex.exp ((t : ℂ) * Complex.I * E i) :=
    PWGIBBS.exp_smul_conj hE _
  rw [h1, aeval_smul_eq_fn hE, aeval_smul_eq_fn hE, ← fn_smul, ← fn_add, fn_sub]
  refine norm_fn_le _ (by positivity) fun i => ?_
  have hx : α⁻¹ * E i ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos (inv_pos.mpr hα), inv_mul_le_iff₀ hα, mul_one]
    exact (abs_eigen_le hE i).trans hAα
  obtain ⟨b1, b2⟩ := hb _ hx
  have hy : α * t * (α⁻¹ * E i) = t * E i := by
    field_simp
  rw [hy] at b1 b2
  have e : Complex.exp ((t : ℂ) * Complex.I * E i) =
      ((Real.cos (t * E i) : ℝ) : ℂ) + Complex.I * ((Real.sin (t * E i) : ℝ) : ℂ) := by
    rw [show (t : ℂ) * Complex.I * E i = ((t * E i : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm Complex.I]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, show ((Real.cos (t * E i) : ℝ) : ℂ) + Complex.I * ((Real.sin (t * E i) : ℝ) : ℂ) -
      (((Pc.eval (α⁻¹ * E i) : ℝ) : ℂ) + Complex.I * ((Ps.eval (α⁻¹ * E i) : ℝ) : ℂ)) =
      ((Real.cos (t * E i) - Pc.eval (α⁻¹ * E i) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (t * E i) - Ps.eval (α⁻¹ * E i) : ℝ) : ℂ) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith

end

end QAlgLib.LIUQSVTSIM
