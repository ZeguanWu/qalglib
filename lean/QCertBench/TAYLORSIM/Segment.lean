import QCertBench.TAYLORSIM.Select
import QCertBench.TAYLORSIM.Series
import QCertBench.TAYLORSIM.Channel
import QCertBench.DYSONSIM.Final

/-!
# TAYLORSIM: one segment, BCCKS15 (8)–(9), (12)–(16), (21)

* the state `B|0⟩` (`vB`): on the rotation qubit `√((1+c)/2)|0⟩ + √((1−c)/2)|1⟩`, on the unary register
  `s^{−1/2} ∑_{k≤K} √(x^k/k!) |1^k 0^{K−k}⟩` (`x = (∑α)τ`), on each label register `∑_ℓ √(α_ℓ/∑α) |ℓ⟩` (21);
* `block_wOp`: `W = (B† ⊗ I) select(V) (B ⊗ I)` has the block `(c/s) ∑_{k≤K} (−iHτ)^k/k!` (11), the factor `c`
  being the compensation of p. 3 (`c = 1` for a full segment, `c = s/2` for the last one; issue TAYLOR-2);
* `segProg`: `A = −W R W† R W` (12) as a program, with `2K` controlled `select(H)` and `K` controlled
  `select(H)†` calls (`calls_segProg`);
* `seg_error`: one segment, with the ancillas discarded, is within `28δ` of `e^{−iHτ}` on every pure state
  (item ROAA's Eq. (16)), when the truncation tail and `|s/c − 2|` are at most `δ`.
-/

namespace QCertBench.TAYLORSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.DENSITY QCertBench.TRACEDIST
open QCertBench.DYSONSIM (Realizable)
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

/-! ## The weights -/

section Weights

variable {L : ℕ}

/-- The unary label of `k`: `1^k 0^{K−k}`. -/
def unary (K k : ℕ) : Fin K → Fin 2 :=
  fun i => if (i : ℕ) < k then 1 else 0

/-- `x^k/k!`. -/
def coef (x : ℝ) (k : ℕ) : ℝ :=
  x ^ k / k !

/-- `s = ∑_{k≤K} x^k/k!`. -/
def sTrunc (x : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), coef x k

lemma coef_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ coef x k := by
  unfold coef
  positivity

lemma one_le_sTrunc {x : ℝ} (hx : 0 ≤ x) (K : ℕ) : 1 ≤ sTrunc x K := by
  have h := Finset.single_le_sum (fun k _ => coef_nonneg hx k) (Finset.mem_range.2 (Nat.succ_pos K))
  have h0 : coef x 0 = 1 := by simp [coef]
  rw [h0] at h
  exact h

lemma sTrunc_le_exp {x : ℝ} (hx : 0 ≤ x) (K : ℕ) : sTrunc x K ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx (K + 1)

lemma sTrunc_eq_exp_sub (x : ℝ) (K : ℕ) : sTrunc x K = Real.exp x - DYSONTRUNC.expTail (K + 1) x := by
  rw [DYSONTRUNC.expTail]
  simp [sTrunc, coef]

/-- The rotation qubit's weights, `(1 ± c)/2`. -/
def pR (c : ℝ) (r : Fin 2) : ℝ :=
  if r = 0 then (1 + c) / 2 else (1 - c) / 2

/-- The unary register's weights. -/
def pU (x : ℝ) (K : ℕ) (u : Fin K → Fin 2) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), if u = unary K k then coef x k / sTrunc x K else 0

/-- A label register's weights, `α_ℓ/∑α` on the labels `ℓ < L`. -/
def pL {d : ℕ} (α : Fin L → ℝ) (ℓ : Qubits d) : ℝ :=
  if h : toNat ℓ < L then α ⟨toNat ℓ, h⟩ / ∑ i, α i else 0

/-- The weight of an index label. -/
def prob (α : Fin L → ℝ) (x c : ℝ) (K d : ℕ) (z : Qubits (anc K d)) : ℝ :=
  pR c (rb z) * pU x K (ub z) * ∏ i, pL α (lb z i)

/-- **The state `B|0⟩`**, BCCKS15 (8), (21), with the rotation qubit. -/
def vB (α : Fin L → ℝ) (x c : ℝ) (K d : ℕ) : State (anc K d) :=
  WithLp.toLp 2 fun z => ((Real.sqrt (prob α x c K d z) : ℝ) : ℂ)

lemma pR_nonneg {c : ℝ} (hc : |c| ≤ 1) (r : Fin 2) : 0 ≤ pR c r := by
  have := abs_le.1 hc
  unfold pR
  split_ifs <;> linarith

lemma sum_pR (c : ℝ) : ∑ r, pR c r = 1 := by
  simp [pR, Fin.sum_univ_two]
  ring

lemma pU_nonneg {x : ℝ} (hx : 0 ≤ x) (K : ℕ) (u : Fin K → Fin 2) : 0 ≤ pU x K u := by
  have hs := one_le_sTrunc hx K
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact div_nonneg (coef_nonneg hx k) (by linarith)
  · rfl

/-- `∑_u pU(u) F(u) = ∑_{k≤K} (x^k/k!/s) F(1^k0^{K−k})`. -/
lemma sum_pU_smul {M : Type*} [AddCommMonoid M] [Module ℂ M] (x : ℝ) (K : ℕ) (F : (Fin K → Fin 2) → M) :
    ∑ u, ((pU x K u : ℝ) : ℂ) • F u =
      ∑ k ∈ Finset.range (K + 1), ((coef x k / sTrunc x K : ℝ) : ℂ) • F (unary K k) := by
  simp only [pU, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ u : Fin K → Fin 2, (((if u = unary K k then coef x k / sTrunc x K else 0 : ℝ)) : ℂ) • F u =
      if u = unary K k then ((coef x k / sTrunc x K : ℝ) : ℂ) • F u else 0 := by
    intro u
    split_ifs <;> simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma sum_pU {x : ℝ} (hx : 0 ≤ x) (K : ℕ) : ∑ u, pU x K u = 1 := by
  have hs : 0 < sTrunc x K := by linarith [one_le_sTrunc hx K]
  simp only [pU]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_div]
  exact div_self hs.ne'

lemma pL_nonneg {d : ℕ} {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) (ℓ : Qubits d) : 0 ≤ pL α ℓ := by
  unfold pL
  split_ifs
  · exact div_nonneg (hα _).le (Finset.sum_nonneg fun i _ => (hα i).le)
  · rfl

lemma sum_pL {d : ℕ} {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) (hL : 0 < L) (hd : L ≤ 2 ^ d) :
    ∑ ℓ : Qubits d, pL α ℓ = 1 := by
  have hA : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  simp only [pL]
  rw [LCUEXACT.sum_labels hd (fun i => α i / ∑ j, α j), ← Finset.sum_div, div_self hA.ne']

lemma prob_nonneg {d : ℕ} {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) {x c : ℝ} (hx : 0 ≤ x) (hc : |c| ≤ 1)
    (K : ℕ) (z : Qubits (anc K d)) : 0 ≤ prob α x c K d z :=
  mul_nonneg (mul_nonneg (pR_nonneg hc _) (pU_nonneg hx K _))
    (Finset.prod_nonneg fun i _ => pL_nonneg hα _)

lemma sum_prod_eq_pow {β : Type*} [Fintype β] (w : β → ℝ) (K : ℕ) :
    ∑ ℓ : Fin K → β, ∏ i, w (ℓ i) = (∑ b, w b) ^ K := by
  rw [pow_sum_ofFn]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [List.prod_ofFn]

lemma sum_prob {d : ℕ} {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) (hL : 0 < L) (hd : L ≤ 2 ^ d) {x c : ℝ}
    (hx : 0 ≤ x) (K : ℕ) : ∑ z : Qubits (anc K d), prob α x c K d z = 1 := by
  rw [sum_labels]
  simp only [prob, rb_mk, ub_mk, lb_mk]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_prod_eq_pow, sum_pL hα hL hd, one_pow, mul_one, sum_pU hx, mul_one, sum_pR]

lemma norm_vB_apply_sq {d : ℕ} {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) {x c : ℝ} (hx : 0 ≤ x) (hc : |c| ≤ 1)
    (K : ℕ) (z : Qubits (anc K d)) : ‖vB α x c K d z‖ ^ 2 = prob α x c K d z := by
  simp only [vB, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (prob_nonneg hα hx hc K z)

lemma norm_vB {d : ℕ} {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) (hL : 0 < L) (hd : L ≤ 2 ^ d) {x c : ℝ}
    (hx : 0 ≤ x) (hc : |c| ≤ 1) (K : ℕ) : ‖vB α x c K d‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [norm_vB_apply_sq hα hx hc]
  exact sum_prob hα hL hd hx K

lemma vB_real {d : ℕ} (α : Fin L → ℝ) (x c : ℝ) (K : ℕ) (z : Qubits (anc K d)) :
    ∃ r : ℝ, 0 ≤ r ∧ vB α x c K d z = r :=
  ⟨_, Real.sqrt_nonneg _, rfl⟩

lemma valid_of_vB_ne {d : ℕ} {α : Fin L → ℝ} {x c : ℝ} {K : ℕ} {z : Qubits (anc K d)}
    (h : vB α x c K d z ≠ 0) : Valid L z := by
  intro i
  by_contra hi
  apply h
  have : prob α x c K d z = 0 := by
    rw [prob, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pL, hi]), mul_zero]
  simp [vB, this]

end Weights

/-! ## Ordered products of independent sums -/

lemma sum_ofFn_prod {n : ℕ} {β : Type*} [Fintype β] (w : β → ℂ) :
    ∀ {K : ℕ} (M : Fin K → β → Op n),
      ∑ ℓ : Fin K → β, (∏ i, w (ℓ i)) • (List.ofFn fun i => M i (ℓ i)).prod =
        (List.ofFn fun i => ∑ b, w b • M i b).prod
  | 0, M => by simp
  | K + 1, M => by
    rw [← (Fin.consEquiv fun _ : Fin (K + 1) => β).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons]
    rw [← sum_ofFn_prod w (fun i => M i.succ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma ofFn_unary {R : Type*} [Monoid R] (M : Fin 2 → R) (h0 : M 0 = 1) :
    ∀ {K k : ℕ}, k ≤ K → (List.ofFn fun i : Fin K => M (unary K k i)).prod = M 1 ^ k
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    simp
  | K + 1, k, hk => by
    rw [List.ofFn_succ', List.prod_concat]
    by_cases hkK : k ≤ K
    · have h1 : (fun i : Fin K => M (unary (K + 1) k (Fin.castSucc i))) = fun i => M (unary K k i) := by
        funext i
        simp [unary]
      rw [h1, ofFn_unary M h0 hkK]
      simp [unary, Nat.not_lt.2 hkK, h0]
    · obtain rfl : k = K + 1 := by omega
      have h1 : (fun i : Fin K => M (unary (K + 1) (K + 1) (Fin.castSucc i))) =
          fun i => M (unary K K i) := by
        funext i
        simp [unary, i.isLt, Nat.lt_succ_of_lt i.isLt]
      rw [h1, ofFn_unary M h0 le_rfl, pow_succ]
      simp [unary]

/-! ## The block of `W` -/

section Block

variable {n L K : ℕ}

lemma pc_zero : pc 0 = 1 := by simp [pc, phaseMat]

lemma pc_one : pc 1 = -Complex.I := by
  simp only [pc, phaseMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
  have : ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

lemma sgn_zero : sgn 0 = 1 := by simp [sgn, phaseMat]

lemma sgn_one : sgn 1 = -1 := by
  simp only [sgn, phaseMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
  exact Complex.exp_pi_mul_I

lemma sum_pR_sgn (c : ℝ) : ∑ r, ((pR c r : ℝ) : ℂ) * sgn r = (c : ℂ) := by
  rw [Fin.sum_univ_two, sgn_zero, sgn_one]
  simp [pR]
  push_cast
  ring

/-- The average of one step over a label register. -/
def stepAvg {d : ℕ} (α : Fin L → ℝ) (Hs : Fin L → Op n) (c : Fin 2) : Op n :=
  ∑ ℓ : Qubits d, ((pL α ℓ : ℝ) : ℂ) • stepOp Hs c ℓ

lemma stepAvg_zero {d : ℕ} {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) (hL : 0 < L) (hd : L ≤ 2 ^ d)
    (Hs : Fin L → Op n) : stepAvg (d := d) α Hs 0 = 1 := by
  simp only [stepAvg, stepOp, Fin.val_zero, pow_zero, Matrix.one_mul, pc_zero, one_smul, ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, sum_pL hα hL hd, Complex.ofReal_one, one_smul]

lemma stepAvg_one {d : ℕ} (α : Fin L → ℝ) (hd : L ≤ 2 ^ d) (Hs : Fin L → Op n) :
    stepAvg (d := d) α Hs 1 = (-Complex.I / ((∑ i, α i : ℝ) : ℂ)) • ham α Hs := by
  have h : ∀ ℓ : Qubits d, ((pL α ℓ : ℝ) : ℂ) • stepOp Hs 1 ℓ =
      if h : toNat ℓ < L then ((-Complex.I / ((∑ i, α i : ℝ) : ℂ)) * (α ⟨toNat ℓ, h⟩ : ℂ)) • Hs ⟨toNat ℓ, h⟩
      else 0 := by
    intro ℓ
    simp only [stepOp, Fin.val_one, pow_one, pc_one, Matrix.mul_smul, Matrix.mul_one, pL, hsel]
    split_ifs with hℓ
    · rw [smul_smul]
      congr 1
      push_cast
      ring
    · simp
  simp only [stepAvg, h]
  rw [LCUEXACT.sum_labels hd (fun i => ((-Complex.I / ((∑ j, α j : ℝ) : ℂ)) * (α i : ℂ)) • Hs i), ham,
    Finset.smul_sum]
  simp only [smul_smul]

lemma inner_label_sum {d : ℕ} (α : Fin L → ℝ) (Hs : Fin L → Op n) (u : Fin K → Fin 2) :
    ∑ ℓ : Fin K → Qubits d, ((∏ i, pL α (ℓ i) : ℝ) : ℂ) • (List.ofFn fun i => stepOp Hs (u i) (ℓ i)).prod =
      (List.ofFn fun i => stepAvg (d := d) α Hs (u i)).prod := by
  simp only [stepAvg]
  rw [← sum_ofFn_prod (fun ℓ : Qubits d => ((pL α ℓ : ℝ) : ℂ)) (fun i ℓ => stepOp Hs (u i) ℓ)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Complex.ofReal_prod]

/-- The scalar identity `c (Aτ)^k/k!/s · (−i/A)^k = (c/s)(−iτ)^k/k!`. -/
lemma scalar_eq {c s A τ : ℂ} (hA : A ≠ 0) (k : ℕ) :
    c * ((A * τ) ^ k / (k ! : ℂ) / s * ((-Complex.I) / A) ^ k) =
      c / s * ((k ! : ℂ)⁻¹ * (-(Complex.I * τ)) ^ k) := by
  have hP : A ^ k / A ^ k = 1 := div_self (pow_ne_zero _ hA)
  calc c * ((A * τ) ^ k / (k ! : ℂ) / s * ((-Complex.I) / A) ^ k)
      = c * (τ ^ k / (k ! : ℂ) / s * (-Complex.I) ^ k) * (A ^ k / A ^ k) := by
        rw [mul_pow, div_pow]
        ring
    _ = c / s * ((k ! : ℂ)⁻¹ * (-(Complex.I * τ)) ^ k) := by
        rw [hP, mul_one, ← neg_mul, mul_pow]
        ring

/-- **BCCKS15 (11)** with the rotation qubit: the block of `W` is `(c/s) Ũ`. -/
theorem block_wOp {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) (hL : 0 < L) {τ c : ℝ} (hτ : 0 ≤ τ)
    (hc : |c| ≤ 1) {Hs : Fin L → Op n} {O : Op (Nat.clog 2 L + n)} (hO : IsSelectH Hs O)
    {B : Op (anc K (Nat.clog 2 L))} (hB : act B (ket 0) = vB α ((∑ i, α i) * τ) c K (Nat.clog 2 L)) :
    BLOCKENC.block (LCUEXACT.lcuOp B (Program.eval (boxes O) (selProg K (Nat.clog 2 L) n))) =
      ((c / sTrunc ((∑ i, α i) * τ) K : ℝ) : ℂ) • taylor (ham α Hs) τ K := by
  set A := ∑ i, α i with hAdef
  have hA : 0 < A := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hd : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by norm_num) L
  have hx : 0 ≤ A * τ := mul_nonneg hA.le hτ
  have hs : 0 < sTrunc (A * τ) K := by linarith [one_le_sTrunc hx K]
  rw [block_lcuOp_blockDiag (blockDiag_selProg hO) B (fun z hz => valid_of_vB_ne (by rwa [hB] at hz)), hB]
  simp only [norm_vB_apply_sq hα hx hc]
  rw [sum_labels]
  simp only [prob, rb_mk, ub_mk, lb_mk]
  -- regroup each term
  have hterm : ∀ (r : Fin 2) (u : Fin K → Fin 2) (ℓ : Fin K → Qubits (Nat.clog 2 L)),
      ((pR c r * pU (A * τ) K u * ∏ i, pL α (ℓ i) : ℝ) : ℂ) •
          ((List.ofFn fun i => stepOp Hs (u i) (ℓ i)).prod * (sgn r • (1 : Op n))) =
        (((pR c r : ℝ) : ℂ) * sgn r) • (((pU (A * τ) K u : ℝ) : ℂ) •
          (((∏ i, pL α (ℓ i) : ℝ) : ℂ) • (List.ofFn fun i => stepOp Hs (u i) (ℓ i)).prod)) := by
    intro r u ℓ
    rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  simp only [hterm, ← Finset.smul_sum, inner_label_sum, ← Finset.sum_smul, sum_pR_sgn]
  rw [sum_pU_smul]
  have hu : ∀ k ∈ Finset.range (K + 1),
      (List.ofFn fun i => stepAvg (d := Nat.clog 2 L) α Hs (unary K k i)).prod =
        stepAvg (d := Nat.clog 2 L) α Hs 1 ^ k := fun k hk =>
    ofFn_unary _ (stepAvg_zero hα hL hd Hs) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [Finset.sum_congr rfl fun k hk => by rw [hu k hk], taylor, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stepAvg_one α hd Hs, ← hAdef, smul_pow, smul_pow]
  simp only [smul_smul]
  congr 1
  have hA' : ((A : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  simp only [coef, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact scalar_eq hA' k

end Block

/-! ## The program of one segment -/

section Program

variable {d n : ℕ}

/-- The symbol of the inverse call. -/
def boxAdj {k : ℕ} {acc : Access} (hi : acc.inverse = true) : {j : ℕ} → BoxSym k acc j → BoxSym k acc j
  | _, .fwd => .inv hi
  | _, .inv _ => .fwd
  | _, .ctrl hc => .ctrlInv hi hc
  | _, .ctrlInv _ hc => .ctrl hc

/-- The symbol of the inverse, for gates and for calls. -/
def symAdj (d n : ℕ) : ∀ k, QSym Box (size d n) access k → QSym Box (size d n) access k
  | _, .inl g => .inl g.adjoint
  | _, .inr ⟨i, b⟩ => .inr ⟨i, boxAdj (acc := access i) rfl b⟩

/-- `C ↦ C†` on calls. -/
def flipCall : Call → Call
  | .fwd => .inv
  | .inv => .fwd
  | .ctrl => .ctrlInv
  | .ctrlInv => .ctrl

lemma interp_symAdj (O : Op (d + n)) (k : ℕ) (g : QSym Box (size d n) access k) :
    interp (boxes O) k (symAdj d n k g) = (interp (boxes O) k g)ᴴ := by
  rcases g with g | ⟨i, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).2
  · cases b with
    | fwd => rfl
    | inv _ => exact (conjTranspose_conjTranspose _).symm
    | ctrl _ => exact (controlled_conjTranspose _).symm
    | ctrlInv _ _ =>
      show controlled _ = (controlled _)ᴴ
      rw [controlled_conjTranspose, conjTranspose_conjTranspose]

/-- **The inverse program**: the reversed list of the inverse symbols. -/
def dagger {N : ℕ} (P : Prog d n N) : Prog d n N :=
  Circuit.inverse (symAdj d n) P

lemma eval_dagger {N : ℕ} (O : Op (d + n)) (P : Prog d n N) :
    Program.eval (boxes O) (dagger P) = (Program.eval (boxes O) P)ᴴ :=
  Circuit.eval_inverse _ _ (interp_symAdj O) P

lemma calls_dagger {N : ℕ} (P : Prog d n N) (c : Call) :
    Program.calls Box.selH c (dagger P) = Program.calls Box.selH (flipCall c) P := by
  simp only [Program.calls, Circuit.count, dagger, Circuit.inverse, List.countP_reverse, List.countP_map]
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨i, b⟩
  · rfl
  · cases i
    cases b <;> cases c <;> rfl

lemma queries_dagger {N : ℕ} (P : Prog d n N) : Program.queries (dagger P) = Program.queries P := by
  simp only [Program.queries, Circuit.count, dagger, Circuit.inverse, List.countP_reverse, List.countP_map]
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨i, b⟩ <;> rfl

/-- The operator of a program is unitary when `select(H)` is. -/
lemma eval_mem_unitaryGroup {N : ℕ} {O : Op (d + n)} (hO : O ∈ unitaryGroup (Qubits (d + n)) ℂ)
    (P : Prog d n N) : Program.eval (boxes O) P ∈ unitaryGroup (Qubits N) ℂ := by
  have hOh : Oᴴ ∈ unitaryGroup (Qubits (d + n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    show Oᴴ * star Oᴴ = 1
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hO
  refine Circuit.eval_mem_unitaryGroup _ (fun k g => ?_) P
  rcases g with g | ⟨i, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · cases b with
    | fwd => exact hO
    | inv _ => exact hOh
    | ctrl _ => exact controlled_mem_unitaryGroup hO
    | ctrlInv _ _ => exact controlled_mem_unitaryGroup hOh

variable {K : ℕ}

lemma anc_pos : 0 < anc K d + n := by
  unfold anc
  omega

/-- **`W = (B† ⊗ I) select(V) (B ⊗ I)`**, BCCKS15 (9), as a program. -/
def wProg {B : Op (anc K d)} (hB : Realizable B) : Prog d n (anc K d + n) :=
  Program.ofCircuit (hB.embed (Fin.castAddEmb n)).circ ++ selProg K d n ++
    Program.ofCircuit (hB.conjTranspose.embed (Fin.castAddEmb n)).circ

lemma eval_wProg {B : Op (anc K d)} (hB : Realizable B) (O : Op (d + n)) :
    Program.eval (boxes O) (wProg (n := n) hB) =
      LCUEXACT.lcuOp B (Program.eval (boxes O) (selProg K d n)) := by
  rw [wProg, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_ofCircuit,
    AA.Program.eval_ofCircuit, Realizable.gop_circ, Realizable.gop_circ, LCUEXACT.lcuOp, Matrix.mul_assoc]

/-- **`A = −W R W† R W`**, BCCKS15 (12), as a program. -/
def segProg {B : Op (anc K d)} (hB : Realizable B) : Prog d n (anc K d + n) :=
  wProg hB ++ Program.ofCircuit (DYSONSIM.realizable_reflP (anc K d) n anc_pos).circ ++
    dagger (wProg hB) ++ Program.ofCircuit (DYSONSIM.realizable_reflP (anc K d) n anc_pos).circ ++
    wProg hB ++ Program.ofCircuit (DYSONSIM.realizable_neg_one (n := anc K d + n) anc_pos).circ

lemma eval_segProg {B : Op (anc K d)} (hB : Realizable B) (O : Op (d + n)) :
    Program.eval (boxes O) (segProg (n := n) hB) = ROAA.ampA (Program.eval (boxes O) (wProg (n := n) hB)) := by
  rw [segProg]
  simp only [AA.Program.eval_append, AA.Program.eval_ofCircuit, Realizable.gop_circ, eval_dagger]
  rw [ROAA.ampA]
  simp only [neg_mul, one_mul, Matrix.mul_assoc]

lemma calls_wProg {B : Op (anc K d)} (hB : Realizable B) (c : Call) :
    Program.calls Box.selH c (wProg (n := n) hB) = if c = .ctrl then K else 0 := by
  rw [wProg, UNCOMPUTE.calls_append, UNCOMPUTE.calls_append, UNCOMPUTE.calls_ofCircuit,
    UNCOMPUTE.calls_ofCircuit, calls_selProg]
  simp

lemma queries_wProg {B : Op (anc K d)} (hB : Realizable B) :
    Program.queries (wProg (n := n) hB) = K := by
  rw [wProg, UNCOMPUTE.queries_append, UNCOMPUTE.queries_append, UNCOMPUTE.queries_ofCircuit,
    UNCOMPUTE.queries_ofCircuit, queries_selProg]
  simp

/-- **The calls of one segment**: `2K` controlled `select(H)`, `K` controlled `select(H)†` (BCCKS15 p. 3: two
instances of `select(V)` and one of `select(V)†`). -/
theorem calls_segProg {B : Op (anc K d)} (hB : Realizable B) (i : Box) (c : Call) :
    Program.calls i c (segProg (n := n) hB) = segCalls K i c := by
  cases i
  rw [segProg]
  simp only [UNCOMPUTE.calls_append, UNCOMPUTE.calls_ofCircuit, calls_dagger, calls_wProg]
  cases c <;> simp [segCalls, flipCall] <;> omega

theorem queries_segProg {B : Op (anc K d)} (hB : Realizable B) :
    Program.queries (segProg (n := n) hB) = 3 * K := by
  rw [segProg]
  simp only [UNCOMPUTE.queries_append, UNCOMPUTE.queries_ofCircuit, queries_dagger, queries_wProg]
  omega

end Program

/-! ## One segment's error -/

/-- **One segment**: if the truncation tail and `|s/c − 2|` are at most `δ`, then for every unit `ξ` the
segment with the ancillas discarded is within `28δ` of `e^{−iHτ}|ξ⟩⟨ξ|e^{iHτ}` (item ROAA's Eq. (16)). -/
theorem seg_error {n L K : ℕ} {α : Fin L → ℝ} (hα : ∀ i, 0 < α i) (hL : 0 < L) {τ c δ : ℝ} (hτ : 0 ≤ τ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (htail : DYSONTRUNC.expTail (K + 1) ((∑ i, α i) * τ) ≤ δ)
    (hσ : |sTrunc ((∑ i, α i) * τ) K / c - 2| ≤ δ)
    {B : Op (anc K (Nat.clog 2 L))} (hBr : Realizable B)
    (hB : act B (ket 0) = vB α ((∑ i, α i) * τ) c K (Nat.clog 2 L))
    {Hs : Fin L → Op n} {O : Op (Nat.clog 2 L + n)} (hH : ∀ i, Hs i ∈ unitaryGroup (Qubits n) ℂ)
    (hherm : (ham α Hs).IsHermitian) (hO : IsSelectH Hs O) (ξ : State n) (hξ : ‖ξ‖ = 1) :
    traceDist (segChannel (Program.eval (boxes O) (segProg (n := n) hBr)) (ketbra ξ))
      (ketbra (act (evol (ham α Hs) τ) ξ)) ≤ 28 * δ := by
  set A := ∑ i, α i with hAdef
  have hA : 0 < A := Finset.sum_pos (fun i _ => hα i) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hx : 0 ≤ A * τ := mul_nonneg hA.le hτ
  have hs : 0 < sTrunc (A * τ) K := by linarith [one_le_sTrunc hx K]
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc1⟩
  set W := Program.eval (boxes O) (wProg (n := n) hBr) with hW
  have hWu : W ∈ unitaryGroup (Qubits (anc K (Nat.clog 2 L) + n)) ℂ := eval_mem_unitaryGroup hO.1 _
  have hblock : BLOCKENC.block W = ((sTrunc (A * τ) K / c : ℝ) : ℂ)⁻¹ • taylor (ham α Hs) τ K := by
    rw [hW, eval_wProg, block_wOp hα hL hτ hc hO hB]
    congr 1
    push_cast
    rw [inv_div]
  have hsetup : ROAA.Setup W (taylor (ham α Hs) τ K) (sTrunc (A * τ) K / c) :=
    ⟨hWu, div_pos hs hc0, hblock⟩
  have hU := evol_mem_unitaryGroup hherm τ
  have hdist : ‖taylor (ham α Hs) τ K - evol (ham α Hs) τ‖ ≤ δ :=
    (norm_taylor_sub_evol (fun i => (hα i).le) hH hτ K).trans htail
  have h16 := (ROAA.eq16 _ _ W _ _ _ δ hsetup hU hdist hσ ξ hξ).2.2
  rw [eval_segProg, segChannel_ketbra]
  exact h16

end

end QCertBench.TAYLORSIM
