import QCertBench.SHADOWS.Local

/-!
# SHADOWS: Proposition 3 (HKP Supplementary pp. 26–27)

For `Õ = ∑_q α_q P_q` on `k` qubits with real `α`, HKP's proof (S53)–(S57):
* Lemma 4 gives the functional at `τ` as `∑_{p,q} α_pα_q f(p, q) Re tr(τP_pP_q)`;
* (S54)–(S55): `f(p, q) = 3^{−k} ∑_{s ∈ {X,Y,Z}^k} [p ▷ s][q ▷ s] 3^{|p|}3^{|q|}` (one qubit at a time,
  `domW`), so the functional is `3^{−k} ∑_s ∑_{p,q} a_{s,p} a_{s,q} Re tr(τP_pP_q)` with
  `a_{s,q} = [q ▷ s] 3^{|q|} α_q`;
* `|tr(τW)| ≤ 1` for a state `τ` and a unitary `W` (HKP: "`‖P_q‖_∞ = 1`"), so each `s` contributes
  at most `(∑_q |a_{s,q}|)²`;
* (S56): Cauchy–Schwarz with `∑_{q ▷ s} 3^{|q|} = 4^k`; (S57): each `q` is dominated by `3^{k−|q|}`
  strings `s`; so the functional is at most `4^k ∑_q α_q²`;
* `∑_q α_q² = 2^{−k} tr(Õ²) = 2^{−n} tr(O²) ≤ ‖O‖²_∞` for `O = embed v Õ` (HKP: "`‖Õ‖²₂ ≤ 2^k‖Õ‖²_∞`").
* The traceless part drops `α_I` ("this transition is a contraction in Hilbert–Schmidt norm") and
  respects locality, `O_0 = embed v Õ_0`.
-/

namespace QCertBench.SHADOWS

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI
open scoped ComplexOrder InnerProductSpace

noncomputable section

/-! ## Unitaries, states and the spectral norm -/

lemma act_mul_apply {m : ℕ} (A B : Op m) (φ : State m) : act (A * B) φ = act A (act B φ) := by
  rw [act_mul]; rfl

lemma norm_act_of_unitary {m : ℕ} {W : Op m} (hW : W ∈ unitaryGroup (Qubits m) ℂ) (φ : State m) :
    ‖act W φ‖ = ‖φ‖ := by
  have hWW : Wᴴ * W = 1 := unitary_conj_mul hW
  have h : ⟪act W φ, act W φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_act,
      ← act_mul_apply, hWW, act_one, one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- `|tr(τW)| ≤ 1` for a state `τ` and a unitary `W`. -/
lemma norm_trace_mul_unitary_le {m : ℕ} {τ W : Op m} (hτ : IsDensity τ)
    (hW : W ∈ unitaryGroup (Qubits m) ℂ) : ‖(τ * W).trace‖ ≤ 1 := by
  obtain ⟨hnn, hsum, heq⟩ := hτ.eq_sum_ketbra
  set e := hτ.1.isHermitian.eigenvectorBasis
  set lam := hτ.1.isHermitian.eigenvalues
  rw [heq, Matrix.sum_mul, Matrix.trace_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hsum.le)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hnn j), Matrix.trace_mul_comm, ← inner_act_eq_trace]
  have h1 : ‖e j‖ = 1 := e.orthonormal.1 j
  calc lam j * ‖⟪e j, act W (e j)⟫_ℂ‖ ≤ lam j * (‖e j‖ * ‖act W (e j)‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hnn j)
    _ = lam j := by rw [norm_act_of_unitary hW, h1, mul_one, mul_one]

/-- `tr(O²) ≤ 2^m ‖O‖²_∞` for Hermitian `O`. -/
lemma trace_sq_le {m : ℕ} {O : Op m} (hO : O.IsHermitian) :
    (O * O).trace.re ≤ 2 ^ m * specNorm O ^ 2 := by
  have hcol : ∀ x : Qubits m, ∑ y, ‖O y x‖ ^ 2 ≤ specNorm O ^ 2 := by
    intro x
    have h := (act O).le_opNorm (ket x)
    rw [norm_ket, mul_one] at h
    have h2 : ‖act O (ket x)‖ ^ 2 = ∑ y, ‖O y x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, act_ket]
    rw [← h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have htr : (O * O).trace.re = ∑ x, ∑ y, ‖O y x‖ ^ 2 := by
    simp only [Matrix.trace, diag_apply, mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← hO.apply x y, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [htr]
  calc ∑ x, ∑ y, ‖O y x‖ ^ 2 ≤ ∑ _x : Qubits m, specNorm O ^ 2 :=
        Finset.sum_le_sum fun x _ => hcol x
    _ = 2 ^ m * specNorm O ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp

/-! ## Domination (S54)–(S57), one qubit at a time -/

/-- `3^{[a ≠ I]}`. -/
def wt1 (a : Fin 4) : ℝ :=
  if a = 0 then 1 else 3

/-- `[a ▷ t]`: `a` is `I` or the Pauli of the basis `t` (`X`, `Y`, `Z` as `1, 2, 3`). -/
def dom1 (a : Fin 4) (t : Fin 3) : ℝ :=
  if a = 0 ∨ (a : ℕ) = (t : ℕ) + 1 then 1 else 0

/-- `[q ▷ s] 3^{|q|}`. -/
def domW {m : ℕ} (q : PauliIndex m) (s : Fin m → Fin 3) : ℝ :=
  ∏ j, (dom1 (q j) (s j) * wt1 (q j))

lemma f1_eq_sum (a b : Fin 4) :
    f1 a b = 1 / 3 * ∑ t, (dom1 a t * wt1 a) * (dom1 b t * wt1 b) := by
  fin_cases a <;> fin_cases b <;> simp [f1, dom1, wt1, Fin.sum_univ_three]

lemma sum_dom1_a (t : Fin 3) : ∑ a, dom1 a t * wt1 a = 4 := by
  fin_cases t <;> simp [dom1, wt1, Fin.sum_univ_four] <;> norm_num

lemma sum_dom1_t (a : Fin 4) : ∑ t, dom1 a t * wt1 a = 3 := by
  fin_cases a <;> simp [dom1, wt1, Fin.sum_univ_three]

lemma domW_nonneg {m : ℕ} (q : PauliIndex m) (s : Fin m → Fin 3) : 0 ≤ domW q s :=
  Finset.prod_nonneg fun j _ => mul_nonneg (by unfold dom1; split_ifs <;> norm_num)
    (by unfold wt1; split_ifs <;> norm_num)

/-- (S54): `f(p, q) = 3^{−m} ∑_s [p ▷ s][q ▷ s] 3^{|p|} 3^{|q|}`. -/
lemma lemma4Coeff_eq_sum {m : ℕ} (p q : PauliIndex m) :
    lemma4Coeff p q = (1 / 3) ^ m * ∑ s, domW p s * domW q s := by
  rw [← prod_f1]
  simp only [f1_eq_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.prod_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [domW, domW, ← Finset.prod_mul_distrib]

/-- (S55): `∑_{q ▷ s} 3^{|q|} = 4^m`. -/
lemma sum_domW_q {m : ℕ} (s : Fin m → Fin 3) : ∑ q : PauliIndex m, domW q s = 4 ^ m := by
  unfold domW
  rw [← Fintype.prod_sum (fun j a => dom1 a (s j) * wt1 a)]
  simp [sum_dom1_a]

/-- (S57): `3^{|q|} · #{s : q ▷ s} = 3^m`. -/
lemma sum_domW_s {m : ℕ} (q : PauliIndex m) : ∑ s : Fin m → Fin 3, domW q s = 3 ^ m := by
  unfold domW
  rw [← Fintype.prod_sum (fun j t => dom1 (q j) t * wt1 (q j))]
  simp [sum_dom1_t]

/-! ## The bound -/

/-- **(S53)–(S57)**: the functional of `∑_q β_q P_q` is at most `4^m ∑_q β_q²`. -/
lemma snFun_le_core {m : ℕ} (β : PauliIndex m → ℝ) {τ : Op m} (hτ : IsDensity τ) :
    snFun pauliU pauliW (∑ r, ((β r : ℝ) : ℂ) • pauliString r) τ ≤ 4 ^ m * ∑ r, β r ^ 2 := by
  have hH : (∑ r, ((β r : ℝ) : ℂ) • pauliString (id r)).IsHermitian := isHermitian_real_sum β id
  have h := snFun_expand (fun r => ((β r : ℝ) : ℂ)) id hH hτ
  simp only [id] at h
  rw [h]
  set t : PauliIndex m → PauliIndex m → ℝ :=
    fun r r' => (τ * (pauliString r * pauliString r')).trace.re with ht_def
  have ht : ∀ r r', |t r r'| ≤ 1 := fun r r' =>
    (Complex.abs_re_le_norm _).trans (norm_trace_mul_unitary_le hτ
      (mul_mem (pauliString_mem_unitaryGroup r) (pauliString_mem_unitaryGroup r')))
  have hexp : (τ * ∑ r, ∑ r', (((β r : ℝ) : ℂ) * ((β r' : ℝ) : ℂ) * (lemma4Coeff r r' : ℂ)) •
      (pauliString r * pauliString r')).trace.re =
      ∑ r, ∑ r', β r * β r' * lemma4Coeff r r' * t r r' := by
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [hexp]
  have hA : ∑ r, ∑ r', β r * β r' * lemma4Coeff r r' * t r r' =
      (1 / 3) ^ m * ∑ s, ∑ r, ∑ r', (domW r s * β r) * (domW r' s * β r') * t r r' := by
    have h1 : ∀ r r', β r * β r' * lemma4Coeff r r' * t r r' =
        ∑ s, (1 / 3) ^ m * ((domW r s * β r) * (domW r' s * β r') * t r r') := by
      intro r r'
      rw [lemma4Coeff_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [h1]
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    calc ∑ r, ∑ r', ∑ s, (1 / 3 : ℝ) ^ m * ((domW r s * β r) * (domW r' s * β r') * t r r')
        = ∑ r, ∑ s, ∑ r', (1 / 3 : ℝ) ^ m * ((domW r s * β r) * (domW r' s * β r') * t r r') :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hB : ∀ a : PauliIndex m → ℝ, ∑ r, ∑ r', a r * a r' * t r r' ≤ (∑ r, |a r|) ^ 2 := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_
    calc a r * a r' * t r r' ≤ |a r * a r' * t r r'| := le_abs_self _
      _ = |a r| * |a r'| * |t r r'| := by rw [abs_mul, abs_mul]
      _ ≤ |a r| * |a r'| * 1 := mul_le_mul_of_nonneg_left (ht r r') (by positivity)
      _ = |a r| * |a r'| := mul_one _
  have hC : ∀ s, (∑ r, |domW r s * β r|) ^ 2 ≤ 4 ^ m * ∑ r, domW r s * β r ^ 2 := by
    intro s
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => Real.sqrt (domW r s))
      (fun r => Real.sqrt (domW r s) * |β r|)
    have e1 : ∀ r, Real.sqrt (domW r s) * (Real.sqrt (domW r s) * |β r|) = |domW r s * β r| := by
      intro r
      rw [← mul_assoc, Real.mul_self_sqrt (domW_nonneg r s), abs_mul,
        abs_of_nonneg (domW_nonneg r s)]
    have e2 : ∀ r, Real.sqrt (domW r s) ^ 2 = domW r s := fun r => Real.sq_sqrt (domW_nonneg r s)
    have e3 : ∀ r, (Real.sqrt (domW r s) * |β r|) ^ 2 = domW r s * β r ^ 2 := by
      intro r
      rw [mul_pow, Real.sq_sqrt (domW_nonneg r s), sq_abs]
    simp only [e1, e2, e3, sum_domW_q] at hcs
    exact hcs
  rw [hA]
  set S := ∑ r, β r ^ 2 with hS
  calc (1 / 3 : ℝ) ^ m * ∑ s, ∑ r, ∑ r', (domW r s * β r) * (domW r' s * β r') * t r r'
        ≤ (1 / 3) ^ m * ∑ s, (∑ r, |domW r s * β r|) ^ 2 := by
          gcongr with s
          exact hB fun r => domW r s * β r
      _ ≤ (1 / 3) ^ m * ∑ s, 4 ^ m * ∑ r, domW r s * β r ^ 2 := by
          gcongr with s
          exact hC s
      _ = 4 ^ m * S := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have h3 : ∀ r, ∑ s, domW r s * β r ^ 2 = 3 ^ m * β r ^ 2 := fun r => by
            rw [← Finset.sum_mul, sum_domW_s]
          simp only [h3, ← Finset.mul_sum]
          have h13 : (1 / 3 : ℝ) ^ m * 3 ^ m = 1 := by
            rw [← mul_pow]; norm_num
          calc (1 / 3 : ℝ) ^ m * (4 ^ m * (3 ^ m * S)) = ((1 / 3) ^ m * 3 ^ m) * (4 ^ m * S) := by
                ring
            _ = 4 ^ m * S := by rw [h13, one_mul]

/-! ## Assembly -/

lemma shadowSq_le_of {m : ℕ} {O : Op m} {B : ℝ}
    (h : ∀ τ, IsDensity τ → snFun pauliU pauliW O τ ≤ B) : shadowSq pauliU pauliW O ≤ B := by
  rw [shadowSq_eq]
  exact csSup_le ⟨_, ⟨_, isDensity_ket0, rfl⟩⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact h τ hτ)

/-- Parseval: `∑_r c_r² = tr(X²)/2^m`. -/
lemma sum_pcoef_sq {m : ℕ} {X : Op m} (hX : X.IsHermitian) :
    ∑ r, pcoef X r ^ 2 = (X * X).trace.re / 2 ^ m := by
  have hXe := pauli_expansion_real hX
  have htr : (X * X).trace = ((∑ r, pcoef X r ^ 2 * 2 ^ m : ℝ) : ℂ) := by
    conv_lhs => rw [hXe]
    rw [Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, pauliString_trace_mul,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [htr, Complex.ofReal_re, ← Finset.sum_mul]
  field_simp

lemma traceless_expansion {m : ℕ} {X : Op m} (hX : X.IsHermitian) :
    traceless X = ∑ r, (((if r = 0 then 0 else pcoef X r : ℝ)) : ℂ) • pauliString r := by
  have hXe := pauli_expansion_real hX
  have hP0 : pauliString (0 : PauliIndex m) = 1 := pauliString_zero'
  have htr : X.trace / 2 ^ m = ((pcoef X 0 : ℝ) : ℂ) := by
    conv_lhs => rw [hXe]
    simp only [Matrix.trace_sum, Matrix.trace_smul, trace_pauliString, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  have hsplit : ∀ r : PauliIndex m, (((if r = 0 then 0 else pcoef X r : ℝ)) : ℂ) • pauliString r =
      ((pcoef X r : ℝ) : ℂ) • pauliString r -
        (if r = 0 then ((pcoef X r : ℝ) : ℂ) • pauliString r else 0) := by
    intro r
    split_ifs <;> simp
  rw [traceless, htr, Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_sub_distrib, ← hXe,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hP0]

lemma traceless_embed {n k : ℕ} (v : Fin k ↪ Fin n) (X : Op k) :
    traceless (embed v X) = embed v (traceless X) := by
  rw [traceless, traceless, embed_sub, embed_smul, embed_one, trace_embed]
  congr 2
  field_simp

/-- **HKP Proposition 3.** -/
theorem prop3 : Prop3 := by
  intro n k v X hX
  have hOh : (embed v X).IsHermitian := embed_isHermitian v hX
  have hpars : ∑ r, pcoef X r ^ 2 ≤ specNorm (embed v X) ^ 2 := by
    rw [sum_pcoef_sq hX]
    have h1 : (embed v X * embed v X).trace.re = 2 ^ n / 2 ^ k * (X * X).trace.re := by
      rw [← embed_mul, trace_embed,
        show ((2 : ℂ) ^ n / 2 ^ k) = (((2 : ℝ) ^ n / 2 ^ k : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
    have h2 := trace_sq_le hOh
    rw [h1] at h2
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have h3 : 2 ^ n * ((X * X).trace.re / 2 ^ k) ≤ 2 ^ n * specNorm (embed v X) ^ 2 := by
      calc 2 ^ n * ((X * X).trace.re / 2 ^ k) = 2 ^ n / 2 ^ k * (X * X).trace.re := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_left h3 hpos
  have hXb : shadowSq pauliU pauliW X ≤ 4 ^ k * ∑ r, pcoef X r ^ 2 := by
    apply shadowSq_le_of
    intro τ hτ
    have h := snFun_le_core (pcoef X) hτ
    rwa [← pauli_expansion_real hX] at h
  have hTb : shadowSq pauliU pauliW (traceless X) ≤ 4 ^ k * ∑ r, pcoef X r ^ 2 := by
    apply shadowSq_le_of
    intro τ hτ
    have h := snFun_le_core (fun r => if r = 0 then 0 else pcoef X r) hτ
    rw [← traceless_expansion hX] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity))
    split_ifs <;> simp [sq_nonneg]
  have hTh : (traceless X).IsHermitian := by
    rw [traceless_expansion hX]
    exact isHermitian_real_sum (fun r => if r = 0 then 0 else pcoef X r) (fun r => r)
  refine ⟨?_, ?_⟩
  · rw [prop2Local n k v X hX]
    calc shadowSq pauliU pauliW X ≤ 4 ^ k * ∑ r, pcoef X r ^ 2 := hXb
      _ ≤ 4 ^ k * specNorm (embed v X) ^ 2 := by gcongr
  · rw [traceless_embed, prop2Local n k v (traceless X) hTh]
    calc shadowSq pauliU pauliW (traceless X) ≤ 4 ^ k * ∑ r, pcoef X r ^ 2 := hTb
      _ ≤ 4 ^ k * specNorm (embed v X) ^ 2 := by gcongr

end

end QCertBench.SHADOWS
