import QCertBench.TAYLORSIM.Statement
import QCertBench.DYSONTRUNC.Tail
import QCertBench.TROTTER.ExpPath
import QCertBench.HYBRID.Basic

/-!
# TAYLORSIM: the truncated series, BCCKS15 (3), (5), (6), (17), (20), (21)

* `pow_sum_ofFn`, `ham_pow`: `(∑_ℓ α_ℓ H_ℓ)^k = ∑_{ℓ₁…ℓ_k} α_{ℓ₁}⋯α_{ℓ_k} H_{ℓ₁}⋯H_{ℓ_k}`, in this order;
* `expansion`: the claim `Expansion`;
* `norm_evol_sub_taylor`: `‖e^{−iHτ} − ∑_{k≤K}(−iHτ)^k/k!‖ ≤ ∑_{k>K} ‖τH‖^k/k!` (the edge to `matexp`);
* `evol_mem_unitaryGroup`, `evol_add`, `evol_zero`: `e^{−iHt}` for Hermitian `H`.
-/

namespace QCertBench.TAYLORSIM

open Matrix QCertBench.CIRCUIT Finset
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

/-! ## Powers of a sum, in order -/

/-- `(∑_i x_i)^k = ∑_{f : Fin k → ι} x_{f 0} ⋯ x_{f (k−1)}`, in any semiring. -/
lemma pow_sum_ofFn {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] (x : ι → R) (k : ℕ) :
    (∑ i, x i) ^ k = ∑ f : Fin k → ι, (List.ofFn fun j => x (f j)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum, ← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

/-- Scalars come out of an ordered product. -/
lemma ofFn_prod_smul {n : ℕ} {ι : Type*} (a : ι → ℂ) (X : ι → Op n) :
    ∀ {k : ℕ} (f : Fin k → ι),
      (List.ofFn fun j => a (f j) • X (f j)).prod = (∏ j, a (f j)) • (List.ofFn fun j => X (f j)).prod
  | 0, _ => by simp
  | k + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, ofFn_prod_smul a X (fun j => f j.succ), List.ofFn_succ,
      List.prod_cons, Fin.prod_univ_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

variable {n L : ℕ}

/-- **BCCKS15 (5)**: `H^k = ∑_{ℓ₁,…,ℓ_k} α_{ℓ₁}⋯α_{ℓ_k} H_{ℓ₁}⋯H_{ℓ_k}`. -/
lemma ham_pow (α : Fin L → ℝ) (Hs : Fin L → Op n) (k : ℕ) :
    ham α Hs ^ k =
      ∑ ℓ : Fin k → Fin L, (((∏ i, α (ℓ i) : ℝ)) : ℂ) • (List.ofFn fun i => Hs (ℓ i)).prod := by
  rw [ham, pow_sum_ofFn]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [ofFn_prod_smul (fun i => (α i : ℂ)) Hs ℓ]
  push_cast
  rfl

/-- `(∑α_ℓ)^k = ∑_{ℓ₁,…,ℓ_k} α_{ℓ₁}⋯α_{ℓ_k}`. -/
lemma sum_pow_eq (α : Fin L → ℝ) (k : ℕ) :
    (∑ i, α i) ^ k = ∑ ℓ : Fin k → Fin L, ∏ i, α (ℓ i) := by
  rw [pow_sum_ofFn]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [List.prod_ofFn]

/-- **BCCKS15 (5), (6), (17)**: `∑_{k≤K}(−iHτ)^k/k! = ∑_{j∈J̃} β_j V_j`. -/
theorem taylor_eq (α : Fin L → ℝ) (Hs : Fin L → Op n) (τ : ℝ) (K : ℕ) :
    taylor (ham α Hs) τ K =
      ∑ k ∈ Finset.range (K + 1), ∑ ℓ : Fin k → Fin L, (beta α τ k ℓ : ℂ) • vOp Hs k ℓ := by
  unfold taylor
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, ham_pow, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [smul_smul, smul_smul, vOp, smul_smul, beta]
  congr 1
  have h : (-(Complex.I * (τ : ℂ))) ^ k = (-Complex.I) ^ k * (τ : ℂ) ^ k := by
    rw [← mul_pow, neg_mul]
  rw [h]
  push_cast
  ring

/-- **BCCKS15 (21)**: `s = ∑_{j∈J̃} β_j = ∑_{k≤K} ((∑α)τ)^k/k!`. -/
lemma sum_beta_k (α : Fin L → ℝ) (τ : ℝ) (k : ℕ) :
    ∑ ℓ : Fin k → Fin L, beta α τ k ℓ = ((∑ i, α i) * τ) ^ k / k ! := by
  simp only [beta]
  rw [← Finset.mul_sum, ← sum_pow_eq, mul_pow]
  ring

theorem sum_beta (α : Fin L → ℝ) (τ : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ ℓ : Fin k → Fin L, beta α τ k ℓ =
      ∑ k ∈ Finset.range (K + 1), ((∑ i, α i) * τ) ^ k / k ! :=
  Finset.sum_congr rfl fun k _ => sum_beta_k α τ k

/-- A scalar of modulus one keeps a unitary unitary. -/
lemma smul_mem_unitaryGroup {m : ℕ} {c : ℂ} (hc : star c * c = 1) {U : Op m}
    (hU : U ∈ unitaryGroup (Qubits m) ℂ) : c • U ∈ unitaryGroup (Qubits m) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul, hc, one_smul]

/-- **BCCKS15 (6)**: each `V_j` is unitary. -/
theorem vOp_mem_unitaryGroup {Hs : Fin L → Op n} (hH : ∀ i, Hs i ∈ unitaryGroup (Qubits n) ℂ)
    (k : ℕ) (ℓ : Fin k → Fin L) : vOp Hs k ℓ ∈ unitaryGroup (Qubits n) ℂ := by
  refine smul_mem_unitaryGroup ?_ (Submonoid.list_prod_mem _ fun U hU => ?_)
  · rw [star_pow, ← mul_pow]
    simp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hU
    exact hH _

/-- **The claim `Expansion`.** -/
theorem expansion : Expansion := by
  intro n L K α Hs τ
  refine ⟨taylor_eq α Hs τ K, sum_beta α τ K, fun hα hτ k ℓ => ?_, fun hH k ℓ =>
    vOp_mem_unitaryGroup hH k ℓ, fun h2 => ?_⟩
  · simp only [beta]
    have : 0 < ∏ i, α (ℓ i) := Finset.prod_pos fun i _ => hα _
    positivity
  · have h := DYSONTRUNC.hasSum_exp_real (Real.log 2)
    rw [Real.exp_log (by norm_num)] at h
    refine h.congr_fun fun k => ?_
    rw [sum_beta_k, h2]

/-! ## The tail of the exponential series (the edge to `matexp`) -/

/-- `‖−iτH‖ = |τ|‖H‖`. -/
lemma norm_gen (H : Op n) (τ : ℝ) : ‖(-(Complex.I * (τ : ℂ))) • H‖ = |τ| * ‖H‖ := by
  rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- `∑_{k≥n} y^k/k!` grows with `y ≥ 0`. -/
lemma expTail_mono (m : ℕ) {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') :
    DYSONTRUNC.expTail m y ≤ DYSONTRUNC.expTail m y' :=
  hasSum_le (fun k => div_le_div_of_nonneg_right (pow_le_pow_left₀ hy hyy _) (by positivity))
    (DYSONTRUNC.hasSum_expTail m y) (DYSONTRUNC.hasSum_expTail m y')

/-- **BCCKS15 (3), the truncation error**: `‖e^{−iHτ} − ∑_{k≤K}(−iHτ)^k/k!‖ ≤ ∑_{k>K} ‖−iτH‖^k/k!`. -/
theorem norm_evol_sub_taylor (H : Op n) (τ : ℝ) (K : ℕ) :
    ‖evol H τ - taylor H τ K‖ ≤ DYSONTRUNC.expTail (K + 1) ‖(-(Complex.I * (τ : ℂ))) • H‖ := by
  set X : Op n := (-(Complex.I * (τ : ℂ))) • H with hX
  have h1 : HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹) • X ^ k) (evol H τ) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have h2 := (hasSum_nat_add_iff' (K + 1)).2 h1
  refine h2.norm_le_of_bounded (DYSONTRUNC.hasSum_expTail (K + 1) ‖X‖) fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (TROTTER.norm_pow_le_pow_norm X _) (by positivity)

/-- `‖∑_ℓ α_ℓ H_ℓ‖ ≤ ∑_ℓ α_ℓ` for `α_ℓ ≥ 0` and unitary `H_ℓ`. -/
lemma norm_ham_le {α : Fin L → ℝ} {Hs : Fin L → Op n} (hα : ∀ i, 0 ≤ α i)
    (hH : ∀ i, Hs i ∈ unitaryGroup (Qubits n) ℂ) : ‖ham α Hs‖ ≤ ∑ i, α i := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hα i)]
  exact mul_le_of_le_one_right (hα i) (HYBRID.norm_le_one_of_mem_unitaryGroup (hH i))

/-- **The truncation error of one segment**: `‖Ũ − U_r‖ ≤ ∑_{k>K} ((∑α)τ)^k/k!` for `τ ≥ 0`. -/
theorem norm_taylor_sub_evol {α : Fin L → ℝ} {Hs : Fin L → Op n} (hα : ∀ i, 0 ≤ α i)
    (hH : ∀ i, Hs i ∈ unitaryGroup (Qubits n) ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (K : ℕ) :
    ‖taylor (ham α Hs) τ K - evol (ham α Hs) τ‖ ≤ DYSONTRUNC.expTail (K + 1) ((∑ i, α i) * τ) := by
  rw [norm_sub_rev]
  refine (norm_evol_sub_taylor _ τ K).trans (expTail_mono _ (norm_nonneg _) ?_)
  rw [norm_gen, abs_of_nonneg hτ, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_ham_le hα hH) hτ

/-! ## The evolution -/

/-- `e^{−iHt}` is unitary for Hermitian `H`. -/
theorem evol_mem_unitaryGroup {H : Op n} (hH : H.IsHermitian) (t : ℝ) :
    evol H t ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, evol, ← Matrix.exp_conjTranspose,
    conjTranspose_smul, hH.eq]
  have h : star (-(Complex.I * (t : ℂ))) • H = -((-(Complex.I * (t : ℂ))) • H) := by
    rw [neg_smul, neg_neg, star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    rw [neg_mul, neg_neg, mul_comm]
  rw [h, ← Matrix.exp_add_of_commute _ _ (Commute.refl ((-(Complex.I * (t : ℂ))) • H)).neg_left,
    neg_add_cancel,
    NormedSpace.exp_zero]

lemma evol_add (H : Op n) (a b : ℝ) : evol H (a + b) = evol H a * evol H b := by
  rw [evol, evol, evol, ← Matrix.exp_add_of_commute]
  · congr 1
    rw [← add_smul]
    congr 1
    push_cast
    ring
  · exact ((Commute.refl H).smul_left _).smul_right _

lemma evol_zero (H : Op n) : evol H 0 = 1 := by
  simp [evol]

end

end QCertBench.TAYLORSIM
