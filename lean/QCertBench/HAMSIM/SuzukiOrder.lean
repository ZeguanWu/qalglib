import QCertBench.HAMSIM.Statement
import QCertBench.TROTTER.Lemma6
import QCertBench.TROTTER.Block

/-!
# HAMSIM: the order of Suzuki's formulas, with explicit constants

**This module is local to the proof of item `HAMSIM`.** BACS (4) cites Suzuki for
`‖exp(λ ∑_j H_j) − S_{2k}(λ)‖ ∈ O(|λ|^{2k+1})`, and no source of the library proves it (issue TROT-1 of
item `TROTTER`). BACS Lemma 1 uses it, so AGENTS.md rule 4 requires it to be proved here. It is not
stated as a claim of a source. The derivation is the one TROT-1 records:

* `S₂` is a palindrome and of order `1` (derivative at `0`), so it is symmetric,
  `S(t) S(−t) = I`, and the recursion keeps the palindrome;
* a smooth symmetric `S` with `S = e^{tH} + O(t^{q+1})`, `q + 1` even, is `e^{tH} + O(t^{q+2})`
  (`order_lift`);
* if `S_{2k−2} = e^{tH} + t^{2k−1} E + o(t^{2k−1})`, the five factors give
  `e^{tH} + t^{2k−1}(4p^{2k−1} + (1−4p)^{2k−1}) E + o(t^{2k−1})`, and the bracket is `0` for
  `p = p_k` (`four_pk_pow_add`).

For anti-Hermitian generators the Taylor route of `QCertBench.TROTTER.lemma6` then gives the explicit
bound `suzuki_bound`: `‖S_{2k}(s) − e^{sH}‖ ≤ (5^{k−1} (∑_j ‖A_j‖) s)^{2k+1}` for `s ≥ 0`.
-/

namespace QCertBench.HAMSIM

open Matrix Filter Topology Asymptotics QCertBench.TROTTER Set
open scoped Matrix.Norms.L2Operator ContDiff Nat

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-! ## The formulas as lists of generators -/

/-- The generators of `S₂` at scale `c`. -/
def s2List (A : Fin m → Matrix ι ι ℂ) (c : ℝ) : List (Matrix ι ι ℂ) :=
  List.ofFn (fun j => (c / 2) • A j) ++ (List.ofFn fun j => (c / 2) • A j).reverse

/-- The generators of `S_{2k}` at scale `c`. -/
def suzList : ℕ → (Fin m → Matrix ι ι ℂ) → ℝ → List (Matrix ι ι ℂ)
  | 0, _, _ => []
  | 1, A, c => s2List A c
  | k + 2, A, c =>
    suzList (k + 1) A (pk (k + 2) * c) ++ suzList (k + 1) A (pk (k + 2) * c) ++
      suzList (k + 1) A ((1 - 4 * pk (k + 2)) * c) ++
      suzList (k + 1) A (pk (k + 2) * c) ++ suzList (k + 1) A (pk (k + 2) * c)

omit [Fintype ι] [DecidableEq ι] in
theorem suzList_reverse (A : Fin m → Matrix ι ι ℂ) :
    ∀ (k : ℕ) (c : ℝ), (suzList k A c).reverse = suzList k A c
  | 0, _ => rfl
  | 1, c => by simp [suzList, s2List]
  | k + 2, c => by
    simp only [suzList, List.reverse_append, suzList_reverse A (k + 1), List.append_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem suzList_sum (A : Fin m → Matrix ι ι ℂ) :
    ∀ (k : ℕ) (c : ℝ), 1 ≤ k → (suzList k A c).sum = c • ∑ j, A j
  | 0, _, h => by omega
  | 1, c, _ => by
    simp only [suzList, s2List, List.sum_append, List.sum_reverse, List.sum_ofFn, ← Finset.smul_sum,
      ← add_smul]
    congr 1; ring
  | k + 2, c, _ => by
    have h := suzList_sum A (k + 1)
    simp only [suzList, List.sum_append, h _ (Nat.succ_pos k)]
    simp only [← add_smul]
    congr 1; ring

omit [Fintype ι] [DecidableEq ι] in
theorem antiHermitian_of_mem_suzList {A : Fin m → Matrix ι ι ℂ} (hA : ∀ j, (A j)ᴴ = -A j) :
    ∀ (k : ℕ) (c : ℝ), ∀ B ∈ suzList k A c, Bᴴ = -B
  | 0, _, B, hB => by simp [suzList] at hB
  | 1, c, B, hB => by
    simp only [suzList, s2List, List.mem_append, List.mem_reverse, or_self, List.mem_ofFn] at hB
    obtain ⟨j, rfl⟩ := hB
    rw [conjTranspose_smul, star_trivial, hA, smul_neg]
  | k + 2, c, B, hB => by
    have h := antiHermitian_of_mem_suzList hA (k + 1)
    simp only [suzList, List.mem_append] at hB
    rcases hB with (((hB | hB) | hB) | hB) | hB <;> exact h _ B hB

theorem listExp_append (L L' : List (Matrix ι ι ℂ)) (s : ℝ) :
    listExp (L ++ L') s = listExp L s * listExp L' s := by
  simp [listExp, List.prod_append]

theorem listExp_suzList_scale (A : Fin m → Matrix ι ι ℂ) :
    ∀ (k : ℕ) (c s : ℝ), listExp (suzList k A c) s = listExp (suzList k A 1) (c * s)
  | 0, _, _ => by simp [suzList, listExp]
  | 1, c, s => by
    simp only [suzList, s2List, listExp_append]
    have key : ∀ j, expPath ((c / 2) • A j) s = expPath ((1 / 2 : ℝ) • A j) (c * s) := fun j => by
      simp only [expPath, smul_smul]
      congr 2; ring
    simp only [listExp, List.map_reverse, List.map_ofFn, Function.comp_def, key]
  | k + 2, c, s => by
    have h := listExp_suzList_scale A (k + 1)
    simp only [suzList, listExp_append]
    have e : ∀ x : ℝ, listExp (suzList (k + 1) A (x * c)) s =
        listExp (suzList (k + 1) A (x * 1)) (c * s) := fun x => by
      rw [h (x * c) s, h (x * 1) (c * s)]
      congr 1; ring
    simp only [e]

/-- `S_{2k}(s)` as a path in the real parameter: `S_{2k}` with generators `A_j`. -/
def suzPath (k : ℕ) (A : Fin m → Matrix ι ι ℂ) : ℝ → Matrix ι ι ℂ :=
  listExp (suzList k A 1)

theorem suzPath_succ (k : ℕ) (A : Fin m → Matrix ι ι ℂ) (s : ℝ) :
    suzPath (k + 2) A s =
      suzPath (k + 1) A (pk (k + 2) * s) * suzPath (k + 1) A (pk (k + 2) * s) *
        suzPath (k + 1) A ((1 - 4 * pk (k + 2)) * s) *
        suzPath (k + 1) A (pk (k + 2) * s) * suzPath (k + 1) A (pk (k + 2) * s) := by
  simp only [suzPath, suzList, listExp_append]
  rw [listExp_suzList_scale A (k + 1) (pk (k + 2) * 1) s,
    listExp_suzList_scale A (k + 1) ((1 - 4 * pk (k + 2)) * 1) s, mul_one, mul_one]

/-! ## Symmetry -/

theorem expPath_mul_neg (B : Matrix ι ι ℂ) (s : ℝ) : expPath B s * expPath B (-s) = 1 := by
  rw [expPath, expPath, ← Matrix.exp_add_of_commute _ _
    ((Commute.refl B).smul_left s |>.smul_right (-s))]
  simp

theorem listExp_mul_reverse_neg (L : List (Matrix ι ι ℂ)) (s : ℝ) :
    listExp L s * listExp L.reverse (-s) = 1 := by
  induction L with
  | nil => simp [listExp]
  | cons B L ih =>
    rw [List.reverse_cons, listExp_append, listExp_cons]
    have hB : listExp [B] (-s) = expPath B (-s) := by simp [listExp]
    rw [hB]
    calc expPath B s * listExp L s * (listExp L.reverse (-s) * expPath B (-s))
        = expPath B s * (listExp L s * listExp L.reverse (-s)) * expPath B (-s) := by
          simp only [mul_assoc]
      _ = 1 := by rw [ih, mul_one, expPath_mul_neg]

/-- `S(t) S(−t) = I` for Suzuki's formulas. -/
theorem suzPath_symm (k : ℕ) (A : Fin m → Matrix ι ι ℂ) (s : ℝ) :
    suzPath k A s * suzPath k A (-s) = 1 := by
  have h := listExp_mul_reverse_neg (suzList k A 1) s
  rwa [suzList_reverse] at h

theorem contDiff_suzPath (k : ℕ) (A : Fin m → Matrix ι ι ℂ) : ContDiff ℝ ∞ (suzPath k A) :=
  contDiff_listExp _

/-! ## Leading terms -/

/-- `S(s) = e^{s(cH)} + sⁿ E + o(sⁿ)` as `s → 0`. -/
def Lead (H : Matrix ι ι ℂ) (n : ℕ) (c : ℝ) (E : Matrix ι ι ℂ) (S : ℝ → Matrix ι ι ℂ) : Prop :=
  (fun s : ℝ => S s - expPath (c • H) s - s ^ n • E) =o[𝓝 0] fun s : ℝ => s ^ n

theorem expPath_smul_add (H : Matrix ι ι ℂ) (a b s : ℝ) :
    expPath (a • H) s * expPath (b • H) s = expPath ((a + b) • H) s := by
  simp only [expPath]
  rw [← Matrix.exp_add_of_commute]
  · congr 1
    simp only [smul_smul, ← add_smul]
    congr 1; ring
  · exact ((Commute.refl H).smul_left _ |>.smul_right _).smul_left _ |>.smul_right _

theorem expPath_scale (H : Matrix ι ι ℂ) (c a s : ℝ) :
    expPath (c • H) (a * s) = expPath ((a * c) • H) s := by
  simp only [expPath, smul_smul]
  congr 2; ring

theorem continuous_expPath (B : Matrix ι ι ℂ) : Continuous (expPath B) :=
  (contDiff_expPath B).continuous

theorem expPath_isBigO_one (B : Matrix ι ι ℂ) :
    expPath B =O[𝓝 0] fun _ : ℝ => (1 : ℝ) :=
  ((continuous_expPath B).tendsto 0).isBigO_one ℝ

theorem expPath_sub_one_isLittleO (B : Matrix ι ι ℂ) :
    (fun s => expPath B s - 1) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
  rw [isLittleO_one_iff]
  have := (continuous_expPath B).tendsto 0
  rw [expPath_zero] at this
  simpa using this.sub_const 1

theorem pow_smul_isBigO (n : ℕ) (E : Matrix ι ι ℂ) :
    (fun s : ℝ => s ^ n • E) =O[𝓝 0] fun s : ℝ => s ^ n := by
  refine IsBigO.of_bound ‖E‖ (Eventually.of_forall fun s => ?_)
  rw [norm_smul, norm_pow, mul_comm]

/-- The product rule for leading terms. -/
theorem Lead.mul {H : Matrix ι ι ℂ} {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {F G : Matrix ι ι ℂ}
    {S T : ℝ → Matrix ι ι ℂ} (hS : Lead H n a F S) (hT : Lead H n b G T) :
    Lead H n (a + b) (F + G) fun s => S s * T s := by
  unfold Lead at *
  set ea := expPath (a • H)
  set eb := expPath (b • H)
  -- the pieces
  have hrS : (fun s => S s - ea s) =O[𝓝 0] fun s : ℝ => s ^ n :=
    (hS.isBigO.add (pow_smul_isBigO n F)).congr_left fun s => by simp
  have hrT : (fun s => T s - eb s) =O[𝓝 0] fun s : ℝ => s ^ n :=
    (hT.isBigO.add (pow_smul_isBigO n G)).congr_left fun s => by simp
  have hpow : (fun s : ℝ => s ^ n) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
    rw [isLittleO_one_iff]
    have := (continuous_pow (M := ℝ) n).tendsto 0
    rwa [zero_pow (by omega)] at this
  have h1 : (fun s => ea s * (T s - eb s - s ^ n • G)) =o[𝓝 0] fun s : ℝ => s ^ n := by
    have := (expPath_isBigO_one (a • H)).mul_isLittleO hT
    simpa using this
  have h2 : (fun s => (ea s - 1) * (s ^ n • G)) =o[𝓝 0] fun s : ℝ => s ^ n := by
    have := (expPath_sub_one_isLittleO (a • H)).mul_isBigO (pow_smul_isBigO n G)
    simpa using this
  have h3 : (fun s => (S s - ea s - s ^ n • F) * eb s) =o[𝓝 0] fun s : ℝ => s ^ n := by
    have := hS.mul_isBigO (expPath_isBigO_one (b • H))
    simpa using this
  have h4 : (fun s => (s ^ n • F) * (eb s - 1)) =o[𝓝 0] fun s : ℝ => s ^ n := by
    have := (pow_smul_isBigO n F).mul_isLittleO (expPath_sub_one_isLittleO (b • H))
    simpa using this
  have h5 : (fun s => (S s - ea s) * (T s - eb s)) =o[𝓝 0] fun s : ℝ => s ^ n := by
    have := (hrS.trans_isLittleO hpow).mul_isBigO hrT
    simpa using this
  refine ((h1.add h2).add (h3.add h4)).add h5 |>.congr_left fun s => ?_
  have hE : expPath ((a + b) • H) s = ea s * eb s := (expPath_smul_add H a b s).symm
  rw [hE, smul_add]
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul, smul_sub]
  abel

/-- Composition with `s ↦ as`. -/
theorem Lead.scale {H : Matrix ι ι ℂ} {n : ℕ} {c : ℝ} {E : Matrix ι ι ℂ} {S : ℝ → Matrix ι ι ℂ}
    (h : Lead H n c E S) (a : ℝ) :
    Lead H n (a * c) (a ^ n • E) fun s => S (a * s) := by
  unfold Lead at *
  have ht : Tendsto (fun s : ℝ => a * s) (𝓝 0) (𝓝 0) := by
    have := (continuous_const_mul a (M := ℝ)).tendsto 0
    simpa using this
  have h1 := h.comp_tendsto ht
  have hb : (fun s : ℝ => (a * s) ^ n) =O[𝓝 0] fun s : ℝ => s ^ n := by
    simp only [mul_pow]
    exact (isBigO_refl _ _).const_mul_left _
  refine (h1.trans_isBigO hb).congr_left fun s => ?_
  show S (a * s) - expPath (c • H) (a * s) - (a * s) ^ n • E = _
  rw [expPath_scale, mul_pow, smul_smul, mul_comm (a ^ n)]

theorem lead_of_taylor {H : Matrix ι ι ℂ} {n : ℕ} {S : ℝ → Matrix ι ι ℂ}
    (hS : ContDiff ℝ ∞ S)
    (h0 : ∀ k < n, iteratedDeriv k (fun s => S s - expPath H s) 0 = 0) :
    (fun s : ℝ => S s - expPath H s -
        s ^ n • (((n ! : ℝ)⁻¹) • iteratedDeriv n (fun s => S s - expPath H s) 0)) =o[𝓝 0]
      fun s : ℝ => s ^ n := by
  set f := fun s => S s - expPath H s with hf
  have hfc : ContDiff ℝ ∞ f := hS.sub (contDiff_expPath H)
  have hT := taylor_isLittleO_univ (f := f) (x₀ := 0) (n := n) (contDiff_infty.1 hfc n)
  refine (hT.congr_left fun s => ?_).congr_right fun s => by simp
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [iteratedDerivWithin_univ, sub_zero, zero_add, smul_smul]
    congr 2
    rw [mul_comm]
  · intro k hk
    rw [iteratedDerivWithin_univ, h0 k (Finset.mem_range.1 hk), smul_zero]

/-- If `f` is smooth and `o(s^p)` then its derivatives up to order `p` vanish at `0`. -/
theorem iteratedDeriv_eq_zero_of_isLittleO {f : ℝ → Matrix ι ι ℂ} (hf : ContDiff ℝ ∞ f) {p : ℕ}
    (hf' : f =o[𝓝 0] fun t : ℝ => t ^ p) : ∀ k ≤ p, iteratedDeriv k f 0 = 0 := by
  have hT := taylor_isLittleO_univ (f := f) (x₀ := 0) (n := p) (contDiff_infty.1 hf p)
  have hpoly : (fun t : ℝ => taylorWithinEval f p univ 0 t) =o[𝓝 0] fun t : ℝ => t ^ p := by
    have := hf'.sub (by simpa using hT)
    simpa using this
  have hpoly' : (fun t : ℝ => ∑ k ∈ Finset.range (p + 1),
      t ^ k • (((k ! : ℝ)⁻¹) • iteratedDeriv k f 0)) =o[𝓝[≠] 0] fun t : ℝ => t ^ p := by
    refine (hpoly.mono nhdsWithin_le_nhds).congr_left fun t => ?_
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDerivWithin_univ, sub_zero, mul_comm, mul_smul]
  intro k hk
  have hck := coeff_eq_zero_of_isLittleO p _ hpoly' k hk
  rwa [smul_eq_zero, or_iff_right (by positivity)] at hck

theorem smul_eq_zero_of_isLittleO {n : ℕ} {E : Matrix ι ι ℂ}
    (h : (fun s : ℝ => s ^ n • E) =o[𝓝 0] fun s : ℝ => s ^ n) : E = 0 := by
  rw [← norm_eq_zero]
  by_contra hne
  have hpos : 0 < ‖E‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have hev := (isLittleO_iff.1 h) (half_pos hpos)
  have hne' : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hne').exists
  rw [norm_smul, norm_pow, mul_comm] at hs
  have hp : 0 < ‖s‖ ^ n := pow_pos (norm_pos_iff.2 hs0) n
  have : ‖E‖ ≤ ‖E‖ / 2 := le_of_mul_le_mul_right (by simpa using hs) hp
  linarith

/-- **Order lift** (TROT-1, step (ii)). A smooth symmetric `S` with `S(s) = e^{sH} + O(s^{q+1})`,
`q + 1` even, is `e^{sH} + O(s^{q+2})`. -/
theorem order_lift {H : Matrix ι ι ℂ} {S : ℝ → Matrix ι ι ℂ} (hS : ContDiff ℝ ∞ S)
    (hsym : ∀ s, S s * S (-s) = 1) {q : ℕ} (hq : Even (q + 1))
    (hO : (fun s => S s - expPath H s) =O[𝓝 0] fun s : ℝ => s ^ (q + 1)) :
    (fun s => S s - expPath H s) =O[𝓝 0] fun s : ℝ => s ^ (q + 2) := by
  set f := fun s => S s - expPath H s with hf
  have hfc : ContDiff ℝ ∞ f := hS.sub (contDiff_expPath H)
  have h0 : ∀ k ≤ q, iteratedDeriv k f 0 = 0 := iteratedDeriv_eq_zero_of_isBigO hfc hO
  set E := ((q + 1)! : ℝ)⁻¹ • iteratedDeriv (q + 1) f 0 with hE
  have hL : Lead H (q + 1) 1 E S := by
    have := lead_of_taylor (H := H) (n := q + 1) hS fun k hk => h0 k (by omega)
    simpa [Lead] using this
  have hL' := hL.scale (-1)
  have hneg : (-1 : ℝ) ^ (q + 1) = 1 := hq.neg_one_pow
  rw [hneg, one_smul] at hL'
  have hP := Lead.mul (by omega) hL hL'
  have hzero : (fun s : ℝ => s ^ (q + 1) • (E + E)) =o[𝓝 0] fun s : ℝ => s ^ (q + 1) := by
    have := hP.neg_left
    refine this.congr_left fun s => ?_
    have h1 : S s * S (-1 * s) = 1 := by rw [neg_one_mul]; exact hsym s
    have h2 : expPath ((1 + -1 * 1 : ℝ) • H) s = 1 := by simp [expPath]
    show -(S s * S (-1 * s) - expPath ((1 + -1 * 1 : ℝ) • H) s - s ^ (q + 1) • (E + E)) =
      s ^ (q + 1) • (E + E)
    rw [h1, h2]
    abel
  have hEE : E + E = 0 := smul_eq_zero_of_isLittleO hzero
  have hEz : E = 0 := by
    have : (2 : ℂ) • E = 0 := by rw [two_smul]; exact hEE
    simpa using this
  have hd : iteratedDeriv (q + 1) f 0 = 0 := by
    have : ((q + 1)! : ℝ)⁻¹ • iteratedDeriv (q + 1) f 0 = 0 := hEz
    rwa [smul_eq_zero, or_iff_right (by positivity)] at this
  refine isBigO_of_iteratedDeriv_eq_zero hfc (p := q + 1) fun k hk => ?_
  rcases Nat.lt_or_ge k (q + 1) with h | h
  · exact h0 k (by omega)
  · obtain rfl : k = q + 1 := by omega
    exact hd

/-! ## The constants `p_k` -/

theorem four_rpow_le_two {k : ℕ} (hk : 2 ≤ k) : (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1)) ≤ 2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1)) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine this.trans (le_of_eq ?_)
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem pk_pos {k : ℕ} (hk : 2 ≤ k) : 0 < pk k := by
  have := four_rpow_le_two hk
  exact inv_pos.2 (by linarith)

theorem pk_le_half {k : ℕ} (hk : 2 ≤ k) : pk k ≤ 1 / 2 := by
  have := four_rpow_le_two hk
  rw [pk, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem abs_one_sub_four_pk_le {k : ℕ} (hk : 2 ≤ k) : |1 - 4 * pk k| ≤ 1 := by
  have h1 := pk_pos hk
  have h2 := pk_le_half hk
  rw [abs_le]
  constructor <;> linarith

/-- TROT-1, step (iii): `4 p_k^{2k−1} + (1 − 4p_k)^{2k−1} = 0`. -/
theorem four_pk_pow_add {k : ℕ} (hk : 2 ≤ k) :
    4 * pk k ^ (2 * k - 1) + (1 - 4 * pk k) ^ (2 * k - 1) = 0 := by
  set a : ℝ := (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1)) with ha
  have hle := four_rpow_le_two hk
  have hne : 4 - a ≠ 0 := by
    have : a ≤ 2 := hle
    intro h; linarith
  set n := 2 * k - 1 with hn
  have hnr : ((n : ℕ) : ℝ) = 2 * k - 1 := by
    rw [hn, Nat.cast_sub (by omega)]; push_cast; ring
  have han : a ^ n = 4 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hnr, one_div,
      inv_mul_cancel₀, Real.rpow_one]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hodd : Odd n := ⟨k - 1, by omega⟩
  have hp : pk k = (4 - a)⁻¹ := rfl
  have h1 : 1 - 4 * pk k = -(a * pk k) := by
    rw [hp]; field_simp; ring
  rw [h1, hodd.neg_pow, mul_pow, han]
  ring

/-! ## Suzuki's order theorem, locally -/

/-- **Local form of Suzuki's order theorem** (TROT-1): `S_{2k}(s) = e^{sH} + O(s^{2k+1})`. -/
theorem suzPath_order (A : Fin m → Matrix ι ι ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      (fun s => suzPath k A s - expPath (∑ j, A j) s) =O[𝓝 0] fun s : ℝ => s ^ (2 * k + 1)
  | 0, h => by omega
  | 1, _ => by
    have h1 := isBigO_listExp_sub_expPath (suzList 1 A 1) (∑ j, A j)
      (by rw [suzList_sum A 1 1 le_rfl, one_smul])
    exact order_lift (q := 1) (contDiff_suzPath 1 A) (suzPath_symm 1 A) (by decide) h1
  | k + 2, _ => by
    have ih := suzPath_order A (k + 1) (Nat.succ_pos k)
    set H := ∑ j, A j
    set S := suzPath (k + 1) A
    have hSc : ContDiff ℝ ∞ S := contDiff_suzPath _ A
    set n := 2 * (k + 1) + 1 with hn
    have h0 : ∀ j ≤ 2 * (k + 1), iteratedDeriv j (fun s => S s - expPath H s) 0 = 0 :=
      iteratedDeriv_eq_zero_of_isBigO (hSc.sub (contDiff_expPath H)) ih
    set E := ((n ! : ℝ)⁻¹) • iteratedDeriv n (fun s => S s - expPath H s) 0 with hE
    have hL : Lead H n 1 E S := by
      have := lead_of_taylor (H := H) (n := n) hSc fun j hj => h0 j (by omega)
      simpa [Lead] using this
    set p := pk (k + 2) with hp
    have hLp := hL.scale p
    have hLb := hL.scale (1 - 4 * p)
    have hn1 : 1 ≤ n := by omega
    have hT := Lead.mul hn1 (Lead.mul hn1 (Lead.mul hn1 (Lead.mul hn1 hLp hLp) hLb) hLp) hLp
    -- the coefficient of `sⁿ` is `0` and the exponent is `H`
    have hcoef : p ^ n • E + p ^ n • E + (1 - 4 * p) ^ n • E + p ^ n • E + p ^ n • E = 0 := by
      have h2 := four_pk_pow_add (k := k + 2) (by omega)
      have hn' : 2 * (k + 2) - 1 = n := by omega
      rw [hn'] at h2
      simp only [← add_smul]
      rw [show p ^ n + p ^ n + (1 - 4 * p) ^ n + p ^ n + p ^ n =
        4 * p ^ n + (1 - 4 * p) ^ n by ring, h2, zero_smul]
    have hsum : p * 1 + p * 1 + (1 - 4 * p) * 1 + p * 1 + p * 1 = 1 := by ring
    have hT' : (fun s => suzPath (k + 2) A s - expPath H s) =o[𝓝 0] fun s : ℝ => s ^ n := by
      unfold Lead at hT
      rw [hcoef, hsum, one_smul] at hT
      refine hT.congr_left fun s => ?_
      simp only [smul_zero, sub_zero]
      exact congrArg (· - expPath H s) (suzPath_succ k A s).symm
    have hc : ContDiff ℝ ∞ fun s => suzPath (k + 2) A s - expPath H s :=
      (contDiff_suzPath _ A).sub (contDiff_expPath H)
    have hder := iteratedDeriv_eq_zero_of_isLittleO hc hT'
    have hO : (fun s => suzPath (k + 2) A s - expPath H s) =O[𝓝 0] fun s : ℝ => s ^ (n + 1) :=
      isBigO_of_iteratedDeriv_eq_zero hc hder
    have hl := order_lift (q := n) (contDiff_suzPath (k + 2) A) (suzPath_symm (k + 2) A)
      (by rw [hn]; exact ⟨k + 2, by ring⟩) hO
    have he : n + 2 = 2 * (k + 2) + 1 := by omega
    rwa [he] at hl

/-! ## The explicit bound -/

/-- The sum of the norms of the generators of `S_{2k}` at scale `c`. -/
theorem sum_norm_suzList_le (A : Fin m → Matrix ι ι ℂ) :
    ∀ (k : ℕ) (c : ℝ), 1 ≤ k →
      ((suzList k A c).map fun B => ‖B‖).sum ≤ 5 ^ (k - 1) * (|c| * ∑ j, ‖A j‖)
  | 0, _, h => by omega
  | 1, c, _ => by
    have h : ∀ j, ‖(c / 2) • A j‖ = |c| / 2 * ‖A j‖ := fun j => by
      rw [norm_smul, Real.norm_eq_abs, abs_div]; simp
    simp only [suzList, s2List, List.map_append, List.sum_append, List.map_reverse,
      List.sum_reverse, List.map_ofFn, List.sum_ofFn, Function.comp_def, h, ← Finset.mul_sum]
    apply le_of_eq; ring
  | k + 2, c, _ => by
    have ih := sum_norm_suzList_le A (k + 1)
    simp only [suzList, List.map_append, List.sum_append]
    set G := ∑ j, ‖A j‖
    have hG : 0 ≤ G := Finset.sum_nonneg fun j _ => norm_nonneg _
    have hp0 := pk_pos (k := k + 2) (by omega)
    have hp1 := pk_le_half (k := k + 2) (by omega)
    have hb := abs_one_sub_four_pk_le (k := k + 2) (by omega)
    have h1 := ih (pk (k + 2) * c) (Nat.succ_pos k)
    have h2 := ih ((1 - 4 * pk (k + 2)) * c) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    have hP : (0 : ℝ) < 5 ^ k := by positivity
    have e1 : |pk (k + 2) * c| * G ≤ |c| * G := by
      rw [abs_mul, abs_of_pos hp0]
      have : pk (k + 2) * |c| ≤ 1 * |c| := by gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_right this hG]
    have e2 : |(1 - 4 * pk (k + 2)) * c| * G ≤ |c| * G := by
      rw [abs_mul]
      have : |1 - 4 * pk (k + 2)| * |c| ≤ 1 * |c| := by gcongr
      nlinarith [mul_le_mul_of_nonneg_right this hG]
    have h1' := h1.trans (mul_le_mul_of_nonneg_left e1 hP.le)
    have h2' := h2.trans (mul_le_mul_of_nonneg_left e2 hP.le)
    have hpow : (5 : ℝ) ^ (k + 1) = 5 * 5 ^ k := by ring
    rw [show k + 2 - 1 = k + 1 by omega, hpow]
    linarith

/-- **The explicit bound.** For anti-Hermitian `A_j`, `k ≥ 1` and `s ≥ 0`,
`‖S_{2k}(s) − e^{s ∑_j A_j}‖ ≤ (5^{k−1} (∑_j ‖A_j‖) s)^{2k+1}`. -/
theorem suzuki_bound (A : Fin m → Matrix ι ι ℂ) (hA : ∀ j, (A j)ᴴ = -A j) {k : ℕ} (hk : 1 ≤ k)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖suzPath k A s - expPath (∑ j, A j) s‖ ≤ ((5 : ℝ) ^ (k - 1) * (∑ j, ‖A j‖) * s) ^ (2 * k + 1) := by
  set L := suzList k A 1 with hL
  set Hs := ∑ j, A j with hHs
  set G := ∑ j, ‖A j‖ with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => norm_nonneg _
  set p := 2 * k with hp
  set f : ℝ → Matrix ι ι ℂ := fun τ => listExp L τ - expPath Hs τ with hf
  have hfc : ContDiff ℝ ∞ f := (contDiff_listExp L).sub (contDiff_expPath Hs)
  have h0 : ∀ j ≤ p, iteratedDeriv j f 0 = 0 :=
    iteratedDeriv_eq_zero_of_isBigO hfc (suzPath_order A k hk)
  have hD : ∀ y, iteratedDeriv (p + 1) f y =
      iteratedDeriv (p + 1) (listExp L) y - iteratedDeriv (p + 1) (expPath Hs) y := fun y =>
    iteratedDeriv_fun_sub (contDiff_infty.1 (contDiff_listExp L) _).contDiffAt
      (contDiff_infty.1 (contDiff_expPath Hs) _).contDiffAt
  have hanti := antiHermitian_of_mem_suzList hA k 1
  have hantiHs : Hsᴴ = -Hs := by
    rw [hHs, conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun γ _ => hA γ
  have hsum : (L.map fun B => ‖B‖).sum ≤ 5 ^ (k - 1) * G := by
    have := sum_norm_suzList_le A k 1 hk
    simpa using this
  have hsum0 : 0 ≤ (L.map fun B => ‖B‖).sum := sum_norm_nonneg L
  have hHsG : ‖Hs‖ ≤ G := norm_sum_le _ _
  set X : ℝ := 5 ^ (k - 1) * G with hX
  have hX0 : 0 ≤ X := by positivity
  have hGX : G ≤ X := by
    have : (1 : ℝ) ≤ 5 ^ (k - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hM : ∀ y ∈ Icc 0 s, ‖iteratedDeriv (p + 1) f y‖ ≤ 2 * X ^ (p + 1) := by
    intro y _
    rw [hD]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖iteratedDeriv (p + 1) (listExp L) y‖ ≤ X ^ (p + 1) := by
      refine (norm_iteratedDeriv_listExp_le L (p + 1) y).trans ?_
      calc _ ≤ X ^ (p + 1) * 1 :=
            mul_le_mul (pow_le_pow_left₀ hsum0 hsum _) (prod_norm_expPath_le_one L hanti y)
              (prod_norm_expPath_nonneg L y) (by positivity)
        _ = _ := mul_one _
    have h2 : ‖iteratedDeriv (p + 1) (expPath Hs) y‖ ≤ X ^ (p + 1) := by
      refine (norm_iteratedDeriv_expPath_le Hs (p + 1) y).trans ?_
      calc _ ≤ X ^ (p + 1) * 1 :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hHsG.trans hGX) _)
              (norm_expPath_le_one hantiHs y) (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    linarith
  have hb := norm_le_of_iteratedDeriv_eq_zero hfc h0 hs hM
  have hfact : (2 : ℝ) ≤ (p ! : ℝ) := by
    have : 2 ≤ p ! := by
      calc 2 = 2 ! := rfl
        _ ≤ p ! := Nat.factorial_le (by omega)
    exact_mod_cast this
  calc ‖suzPath k A s - expPath Hs s‖ = ‖f s‖ := rfl
    _ ≤ 2 * X ^ (p + 1) * s ^ (p + 1) / p ! := hb
    _ ≤ 2 * X ^ (p + 1) * s ^ (p + 1) / 2 := by gcongr
    _ = (X * s) ^ (p + 1) := by rw [mul_pow]; ring

/-! ## From the lists to the formulas of the statement -/

theorem exp_I_smul (H : Matrix ι ι ℂ) (c : ℝ) (s : ℝ) :
    NormedSpace.exp ((-(Complex.I * ((c * s : ℝ) : ℂ))) • H) =
      expPath (c • ((-Complex.I) • H)) s := by
  simp only [expPath]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem suzuki_eq_suzPath (H : Fin m → Matrix ι ι ℂ) :
    ∀ (k : ℕ) (s : ℝ), 1 ≤ k →
      suzuki k H (-(Complex.I * (s : ℂ))) = suzPath k (fun j => (-Complex.I) • H j) s
  | 0, _, h => by omega
  | 1, s, _ => by
    simp only [suzuki, S2, suzPath, suzList, s2List, listExp_append]
    have key : ∀ j, NormedSpace.exp ((-(Complex.I * (s : ℂ)) / 2) • H j) =
        expPath ((1 / 2 : ℝ) • (-Complex.I) • H j) s := fun j => by
      rw [← exp_I_smul (H j) (1 / 2) s]
      congr 2
      push_cast
      ring
    simp only [listExp, List.map_reverse, List.map_ofFn, Function.comp_def, key]
  | k + 2, s, _ => by
    have ih := suzuki_eq_suzPath H (k + 1)
    have e1 : (pk (k + 2) : ℂ) * -(Complex.I * (s : ℂ)) =
        -(Complex.I * ((pk (k + 2) * s : ℝ) : ℂ)) := by push_cast; ring
    have e2 : (1 - 4 * (pk (k + 2) : ℂ)) * -(Complex.I * (s : ℂ)) =
        -(Complex.I * (((1 - 4 * pk (k + 2)) * s : ℝ) : ℂ)) := by push_cast; ring
    rw [suzuki, e1, e2, ih _ (Nat.succ_pos k), ih _ (Nat.succ_pos k), suzPath_succ]
    simp only [pow_two, mul_assoc]

theorem wordOp_append (H : Fin m → Matrix ι ι ℂ) (w w' : List (Fin m × ℝ)) :
    wordOp H (w ++ w') = wordOp H w * wordOp H w' := by
  simp [wordOp, List.prod_append]

theorem wordOp_suzukiWord (H : Fin m → Matrix ι ι ℂ) :
    ∀ (k : ℕ) (s : ℝ), 1 ≤ k → wordOp H (suzukiWord k m s) = suzuki k H (-(Complex.I * (s : ℂ)))
  | 0, _, h => by omega
  | 1, s, _ => by
    simp only [suzukiWord, s2Word, wordOp_append, suzuki, S2]
    have key : ∀ j, NormedSpace.exp ((-(Complex.I * ((s / 2 : ℝ) : ℂ))) • H j) =
        NormedSpace.exp ((-(Complex.I * (s : ℂ)) / 2) • H j) := fun j => by
      congr 2
      push_cast
      ring
    simp only [wordOp, List.map_reverse, List.map_ofFn, Function.comp_def, key]
  | k + 2, s, _ => by
    have ih := wordOp_suzukiWord H (k + 1)
    have e1 : (pk (k + 2) : ℂ) * -(Complex.I * (s : ℂ)) =
        -(Complex.I * ((pk (k + 2) * s : ℝ) : ℂ)) := by push_cast; ring
    have e2 : (1 - 4 * (pk (k + 2) : ℂ)) * -(Complex.I * (s : ℂ)) =
        -(Complex.I * (((1 - 4 * pk (k + 2)) * s : ℝ) : ℂ)) := by push_cast; ring
    simp only [suzukiWord, wordOp_append]
    rw [suzuki, e1, e2, ih _ (Nat.succ_pos k), ih _ (Nat.succ_pos k)]
    simp only [pow_two, mul_assoc]

theorem wordOp_replicate (H : Fin m → Matrix ι ι ℂ) (w : List (Fin m × ℝ)) (r : ℕ) :
    wordOp H (List.replicate r w).flatten = wordOp H w ^ r := by
  induction r with
  | zero => simp [wordOp]
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, wordOp_append, ih, pow_succ']

theorem length_suzukiWord (m : ℕ) :
    ∀ (k : ℕ) (s : ℝ), 1 ≤ k → (suzukiWord k m s).length = 2 * m * 5 ^ (k - 1)
  | 0, _, h => by omega
  | 1, s, _ => by simp [suzukiWord, s2Word]; ring
  | k + 2, s, _ => by
    have ih := length_suzukiWord m (k + 1)
    simp only [suzukiWord, List.length_append, ih _ (Nat.succ_pos k)]
    rw [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
    ring

theorem length_fullWord (k m r : ℕ) (t : ℝ) (hk : 1 ≤ k) :
    (fullWord k m t r).length = 2 * m * 5 ^ (k - 1) * r := by
  simp [fullWord, length_suzukiWord m k _ hk, List.length_flatten]
  ring

end

end QCertBench.HAMSIM
