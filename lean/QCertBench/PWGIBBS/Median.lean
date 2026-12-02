import QCertBench.PWGIBBS.QPEStage

/-!
# PWGIBBS: `η` runs and their median (`Runs`, `MedianTail`, `BadWeight`, `Uses`)

* `runs_eq` (`Runs`): induction on the number of runs. The vectors `|x_k⟩⋯|x_1⟩|a⟩|φ_a⟩` are
  eigenvectors of `I ⊗ U ⊗ I` with the phase of `E_a` (`act_liftOp_chain`), so QPE's `coherent`
  applies to each run; the new outcome is appended with `Fin.snoc`.
* `medianTail` (`MedianTail`): PW09's `< 2^{−η}` (its Ref. [14], NWZ Lemma 1) by a union bound. A
  median off the window forces at least `⌈η/2⌉` runs off it (`half_bad`); for each set `S` of
  `⌈η/2⌉` runs, the product weight of "all of `S` off" is at most `16^{−⌈η/2⌉}` (`Window` and
  `Fintype.prod_sum`); there are `C(η, ⌈η/2⌉) < 2^η` sets, and `2^η 16^{−⌈η/2⌉} ≤ 2^{−η}`.
* `badWeight` (`BadWeight`): the vectors are orthonormal (`inner_chain`), so the squared norm of the
  bad part is `D^{−1} ∑_a` of the per-eigenvector bad weights.
* `uses` (`Uses`): QPE's `cost` gives one call of each device; `∑_{j<m} 2^j = 2^m − 1`.
-/

namespace QCertBench.PWGIBBS

open QCertBench.CIRCUIT QCertBench.QPE Matrix ComplexConjugate
open scoped InnerProductSpace

noncomputable section

/-! ## The repeated runs -/

section Chain

variable {m' n : ℕ}

lemma kron_one_left_mem {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) :
    DENSITY.kron (1 : Op m') V ∈ unitaryGroup (Qubits (m' + n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, DENSITY.kron_conjTranspose,
    DENSITY.kron_mul_kron, conjTranspose_one, one_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.1 hV, DENSITY.kron_one_one]

lemma chain_succ (v : State n) (k : ℕ) (x : Fin (k + 1) → Qubits m') :
    chain m' n v (k + 1) x =
      (tensor (ket (x (Fin.last k))) (chain m' n v k fun i => x i.castSucc) :
        State (m' + wires m' n k)) :=
  rfl

lemma liftOp_mem {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) :
    ∀ k, liftOp m' n V k ∈ unitaryGroup (Qubits (wires m' n k)) ℂ
  | 0 => hV
  | k + 1 => kron_one_left_mem (liftOp_mem hV k)

lemma chain_smul (c : ℂ) (v : State n) :
    ∀ (k : ℕ) (x : Fin k → Qubits m'), chain m' n (c • v) k x = c • chain m' n v k x
  | 0, _ => rfl
  | k + 1, x => by
    rw [chain_succ, chain_succ, chain_smul c v k, tensor_smul_right]
    rfl

lemma act_liftOp_chain (V : Op n) (v : State n) :
    ∀ (k : ℕ) (x : Fin k → Qubits m'),
      act (liftOp m' n V k) (chain m' n v k x) = chain m' n (act V v) k x
  | 0, _ => rfl
  | k + 1, x => by
    rw [chain_succ, chain_succ]
    show act (DENSITY.kron (1 : Op m') (liftOp m' n V k))
        (tensor (ket (x (Fin.last k))) (chain m' n v k fun i => x i.castSucc)) = _
    rw [act_kron_tensor, act_one_apply, act_liftOp_chain V v k]

lemma inner_chain (v v' : State n) :
    ∀ (k : ℕ) (x x' : Fin k → Qubits m'),
      ⟪chain m' n v k x, chain m' n v' k x'⟫_ℂ = (if x = x' then 1 else 0) * ⟪v, v'⟫_ℂ
  | 0, x, x' => by
    have : x = x' := Subsingleton.elim x x'
    show ⟪v, v'⟫_ℂ = _
    simp [this]
  | k + 1, x, x' => by
    rw [chain_succ, chain_succ]
    show ⟪(tensor (ket (x (Fin.last k))) (chain m' n v k fun i => x i.castSucc) :
        State (m' + wires m' n k)), tensor (ket (x' (Fin.last k)))
          (chain m' n v' k fun i => x' i.castSucc)⟫_ℂ = _
    rw [inner_tensor, inner_ket_ket, inner_chain v v' k]
    by_cases h : x = x'
    · subst h; simp
    · have h' : ¬ (x (Fin.last k) = x' (Fin.last k) ∧
          (fun i : Fin k => x i.castSucc) = fun i => x' i.castSucc) := by
        rintro ⟨h1, h2⟩
        apply h
        funext i
        induction i using Fin.lastCases with
        | last => exact h1
        | cast i => exact congrFun h2 i
      rw [ite_eq_right h]
      by_cases h1 : x (Fin.last k) = x' (Fin.last k)
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => h' ⟨h1, h2⟩)]
        ring
      · rw [ite_eq_right h1]
        ring

/-- Appending the outcome of the newest run. -/
def snocEquiv (k : ℕ) (Q : Type) : (Fin k → Q) × Q ≃ (Fin (k + 1) → Q) where
  toFun p := Fin.snoc (α := fun _ => Q) p.1 p.2
  invFun x := (fun i => x i.castSucc, x (Fin.last k))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv x := Fin.snoc_init_self (α := fun _ => Q) x

lemma sum_snoc {M : Type*} [AddCommMonoid M] (k : ℕ) {Q : Type} [Fintype Q]
    (f : (Fin (k + 1) → Q) → M) :
    ∑ x, f x = ∑ x : Fin k → Q, ∑ y : Q, f (Fin.snoc (α := fun _ => Q) x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (snocEquiv k Q) _ _ fun _ => rfl).symm

end Chain

theorem runs_eq : Runs := by
  intro q s m' η H u E Emax φ W hS hW
  have hU := kron_one_mem (s := s) (evolU_mem hS.1 Emax)
  induction η with
  | zero =>
    simp [runs, maxEnt, runCoeff, chain]
    rfl
  | succ k ih =>
    have hstep : runs m' (q + s) W (maxEnt u φ) (k + 1) =
        (qpeProgram m' (wires m' (q + s) k)).run (W k)
          (tensor (ket 0) (runs m' (q + s) W (maxEnt u φ) k)) := rfl
    have hin : runs m' (q + s) W (maxEnt u φ) k =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Qubits q × (Fin k → Qubits m'))),
          runCoeff q m' Emax (E p.1) k p.2 • chain m' (q + s) (tensor (u p.1) (φ p.1)) k p.2 := by
      rw [ih, Finset.sum_product]
    have hcoh := coherent m' (wires m' (q + s) k)
      (liftOp m' (q + s) (DENSITY.kron (evolU H Emax) (1 : Op s)) k) (W k)
      (Finset.univ ×ˢ Finset.univ)
      (fun p : Qubits q × (Fin k → Qubits m') => chain m' (q + s) (tensor (u p.1) (φ p.1)) k p.2)
      (fun p => phaseOf Emax (E p.1)) (fun p => runCoeff q m' Emax (E p.1) k p.2)
      (liftOp_mem hU k) (hW k)
      (fun p _ => by
        rw [act_liftOp_chain, act_kronU hS φ p.1, chain_smul])
      (fun p _ => phaseOf_mem (hS.2 p.1).1 (hS.2 p.1).2)
    beta_reduce at hcoh
    rw [hstep, hin, hcoh, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_snoc]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [KICKBACK.tensor_sum_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [chain, Fin.snoc_last, Fin.snoc_castSucc, runCoeff, Fin.prod_univ_castSucc,
      tensor_smul_left, smul_smul]
    congr 1
    ring

/-! ## The median bound -/

section MedianBound

variable {Emax Ea : ℝ} {m η : ℕ}

/-- A run whose reading misses `E_a` by more than the window. -/
def offWin (Emax Ea : ℝ) (m : ℕ) (y : Qubits (m + 4)) : Prop :=
  8 * Emax / 2 ^ m < |enRead Emax (m + 4) y - Ea|

open scoped Classical in
/-- A median off the window forces at least half of the runs off it. -/
lemma half_bad {x : Fin η → Qubits (m + 4)} (h : medianBad Emax Ea m η x) :
    η ≤ 2 * (Finset.univ.filter fun i => offWin Emax Ea m (x i)).card := by
  obtain ⟨med, ⟨hle, hge⟩, hoff⟩ := h
  rcases lt_abs.1 hoff with h1 | h1
  · refine hge.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    unfold offWin
    rw [lt_abs]
    left
    linarith
  · refine hle.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun i hi => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    unfold offWin
    rw [lt_abs]
    right
    linarith

lemma choose_lt_two_pow {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : n.choose k < 2 ^ n := by
  have hsum := Nat.sum_range_choose n
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp; omega
  have hle := Finset.sum_le_sum_of_subset (f := fun j => n.choose j) hsub
  rw [Finset.sum_pair (Nat.pos_iff_ne_zero.1 hk).symm, Nat.choose_zero_right, hsum] at hle
  omega

open scoped Classical in
/-- The product weight of "every run in `S` is off the window" is at most `16^{−|S|}`. -/
lemma weight_all_off (p : Qubits (m + 4) → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (hoff : ∑ y ∈ Finset.univ.filter (offWin Emax Ea m), p y ≤ 1 / 16) (S : Finset (Fin η)) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin η → Qubits (m + 4) => ∀ i ∈ S, offWin Emax Ea m (x i)),
      ∏ i, p (x i) ≤ (1 / 16) ^ S.card := by
  have hprod : ∑ x ∈ Finset.univ.filter
      (fun x : Fin η → Qubits (m + 4) => ∀ i ∈ S, offWin Emax Ea m (x i)), ∏ i, p (x i) =
      ∏ i, ∑ y, (if i ∈ S → offWin Emax Ea m y then p y else 0) := by
    rw [Fintype.prod_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left (fun hi => hx i hi)]
    · simp only [not_forall] at hx
      obtain ⟨i, hi, hni⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right (fun h => hni (h hi))])).symm
  rw [hprod, ← Finset.prod_mul_prod_compl S]
  have hin : ∀ i ∈ S, ∑ y, (if i ∈ S → offWin Emax Ea m y then p y else 0) ≤ 1 / 16 := by
    intro i hi
    rw [← Finset.sum_filter]
    simpa only [hi, forall_const] using hoff
  have hout : ∀ i ∈ Sᶜ, ∑ y, (if i ∈ S → offWin Emax Ea m y then p y else 0) = 1 := by
    intro i hi
    rw [Finset.mem_compl] at hi
    simp only [hi, false_imp_iff, ite_true]
    exact h1
  rw [Finset.prod_congr rfl hout, Finset.prod_const_one, mul_one, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun y _ => ite_nonneg (hp y) le_rfl) hin

end MedianBound

open scoped Classical in
/-- The median bound for any outcome law `p` whose off-window weight is at most `1/16`. -/
lemma median_bound {Emax Ea : ℝ} {m η : ℕ} (hη : 1 ≤ η) (p : Qubits (m + 4) → ℝ)
    (hp : ∀ y, 0 ≤ p y) (h1p : ∑ y, p y = 1)
    (hoff : ∑ y ∈ Finset.univ.filter (offWin Emax Ea m), p y ≤ 1 / 16) :
    ∑ x ∈ Finset.univ.filter (medianBad Emax Ea m η), ∏ i, p (x i) < (1 / 2) ^ η := by
  set k := (η + 1) / 2 with hk
  have hk0 : 0 < k := by omega
  have hkη : k ≤ η := by omega
  have h2k : η ≤ 2 * k := by omega
  set P := Finset.powersetCard k (Finset.univ : Finset (Fin η)) with hP
  have hprod_nn : ∀ x : Fin η → Qubits (m + 4), 0 ≤ ∏ i, p (x i) :=
    fun x => Finset.prod_nonneg fun i _ => hp _
  set g : (Fin η → Qubits (m + 4)) → Finset (Fin η) → ℝ :=
    fun x S => if ∀ i ∈ S, offWin Emax Ea m (x i) then ∏ i, p (x i) else 0 with hg
  have hg_nn : ∀ x S, 0 ≤ g x S := fun x S => by
    simp only [hg]
    split_ifs
    · exact hprod_nn x
    · exact le_rfl
  have hcover : ∑ x ∈ Finset.univ.filter (medianBad Emax Ea m η), ∏ i, p (x i) ≤
      ∑ S ∈ P, ∑ x ∈ Finset.univ.filter
        (fun x : Fin η → Qubits (m + 4) => ∀ i ∈ S, offWin Emax Ea m (x i)), ∏ i, p (x i) := by
    calc ∑ x ∈ Finset.univ.filter (medianBad Emax Ea m η), ∏ i, p (x i)
        ≤ ∑ x ∈ Finset.univ.filter (medianBad Emax Ea m η), ∑ S ∈ P, g x S := by
          refine Finset.sum_le_sum fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hkc : k ≤ (Finset.univ.filter fun i => offWin Emax Ea m (x i)).card := by
            have := half_bad hx
            omega
          obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hkc
          have hTP : T ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩
          have hgT : g x T = ∏ i, p (x i) := by
            simp only [hg]
            rw [ite_eq_left]
            intro i hi
            have := hT hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this
          rw [← hgT]
          exact Finset.single_le_sum (fun S _ => hg_nn x S) hTP
      _ ≤ ∑ x, ∑ S ∈ P, g x S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ => Finset.sum_nonneg fun S _ => hg_nn x S
      _ = ∑ S ∈ P, ∑ x, g x S := Finset.sum_comm
      _ = ∑ S ∈ P, ∑ x ∈ Finset.univ.filter
            (fun x : Fin η → Qubits (m + 4) => ∀ i ∈ S, offWin Emax Ea m (x i)),
              ∏ i, p (x i) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_filter]
  have hS : ∀ S ∈ P, ∑ x ∈ Finset.univ.filter
      (fun x : Fin η → Qubits (m + 4) => ∀ i ∈ S, offWin Emax Ea m (x i)), ∏ i, p (x i) ≤
        (1 / 16 : ℝ) ^ k := by
    intro S hSP
    have h := weight_all_off p hp h1p hoff S
    rwa [(Finset.mem_powersetCard.1 hSP).2] at h
  have hcard : (P.card : ℝ) < 2 ^ η := by
    rw [hP, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast choose_lt_two_pow hk0 hkη
  have hpow : (1 / 16 : ℝ) ^ k ≤ (1 / 4) ^ η := by
    calc (1 / 16 : ℝ) ^ k = (1 / 4) ^ (2 * k) := by rw [pow_mul]; norm_num
      _ ≤ (1 / 4) ^ η := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2k
  calc ∑ x ∈ Finset.univ.filter (medianBad Emax Ea m η), ∏ i, p (x i)
      ≤ ∑ S ∈ P, (1 / 16 : ℝ) ^ k := hcover.trans (Finset.sum_le_sum hS)
    _ = P.card * (1 / 16 : ℝ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ P.card * (1 / 4 : ℝ) ^ η := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ < 2 ^ η * (1 / 4 : ℝ) ^ η := mul_lt_mul_of_pos_right hcard (by positivity)
    _ = (1 / 2) ^ η := by rw [← mul_pow]; norm_num

open scoped Classical in
theorem medianTail : MedianTail := by
  intro Emax Ea m η h0 h1 hm hη
  set p : Qubits (m + 4) → ℝ := fun y => ‖amp (m + 4) (phaseOf Emax Ea) (toNat y)‖ ^ 2 with hpdef
  have hp : ∀ y, 0 ≤ p y := fun y => sq_nonneg _
  have h1p : ∑ y, p y = 1 := sum_norm_amp_sq _
  have hoff : ∑ y ∈ Finset.univ.filter (offWin Emax Ea m), p y ≤ 1 / 16 :=
    window Emax Ea m h0 h1 hm
  have hbad := median_bound (Emax := Emax) (Ea := Ea) hη p hp h1p hoff
  have htot : ∑ x : Fin η → Qubits (m + 4), ∏ i, p (x i) = 1 := by
    rw [← Fintype.prod_sum, h1p, Finset.prod_const_one]
  refine ⟨hbad, ?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (medianBad Emax Ea m η)
    (fun x : Fin η → Qubits (m + 4) => ∏ i, p (x i))
  rw [htot] at hsplit
  linarith

/-! ## `⟨bad|bad⟩` -/

lemma norm_runCoeff_sq (q m' : ℕ) (Emax Ea : ℝ) (η : ℕ) (x : Fin η → Qubits m') :
    ‖runCoeff q m' Emax Ea η x‖ ^ 2 =
      (1 / 2 ^ q) * ∏ i, ‖amp m' (phaseOf Emax Ea) (toNat (x i))‖ ^ 2 := by
  rw [runCoeff, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity), one_div]

open scoped Classical in
theorem badWeight : BadWeight := by
  intro q s m η H u E Emax φ hS hφ hm hη
  set v : Qubits q × (Fin η → Qubits (m + 4)) → State (wires (m + 4) (q + s) η) :=
    fun p => chain (m + 4) (q + s) (tensor (u p.1) (φ p.1)) η p.2 with hv
  set T := Finset.univ.filter
    (fun p : Qubits q × (Fin η → Qubits (m + 4)) => medianBad Emax (E p.1) m η p.2) with hT
  have hsum : ∑ a, ∑ x ∈ Finset.univ.filter (medianBad Emax (E a) m η),
      runCoeff q (m + 4) Emax (E a) η x • chain (m + 4) (q + s) (tensor (u a) (φ a)) η x =
      ∑ p ∈ T, runCoeff q (m + 4) Emax (E p.1) η p.2 • v p := by
    rw [hT, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
  have horth : ∀ p ∈ T, ∀ p' ∈ T, ⟪v p, v p'⟫_ℂ = if p = p' then 1 else 0 := by
    rintro ⟨a, x⟩ _ ⟨a', x'⟩ _
    simp only [hv, inner_chain, inner_tensor, inner_u, orthonormal_iff_ite.1 hφ, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hconv : ∑ p ∈ T, ‖runCoeff q (m + 4) Emax (E p.1) η p.2‖ ^ 2 =
      ∑ a, ∑ x ∈ Finset.univ.filter (medianBad Emax (E a) m η),
        ‖runCoeff q (m + 4) Emax (E a) η x‖ ^ 2 := by
    rw [hT, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
  rw [hsum, norm_sq_sum_orth T v horth, hconv]
  simp only [norm_runCoeff_sq]
  rw [Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm]
  calc ∑ a, 1 / 2 ^ q * ∑ x ∈ Finset.univ.filter (medianBad Emax (E a) m η),
        ∏ i, ‖amp (m + 4) (phaseOf Emax (E a)) (toNat (x i))‖ ^ 2
      < ∑ _a : Qubits q, 1 / 2 ^ q * (1 / 2 : ℝ) ^ η :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ =>
          mul_lt_mul_of_pos_left
            (medianTail Emax (E a) m η (hS.2 a).1 (hS.2 a).2 hm hη).1 (by positivity)
    _ = (1 / 2) ^ η := by
        rw [Finset.sum_const, Finset.card_univ, DENSITY.card_qubits, nsmul_eq_mul]
        push_cast
        field_simp

/-! ## `Uses` -/

lemma sum_two_pow (m : ℕ) : ∑ j : Fin m, 2 ^ (j : ℕ) = 2 ^ m - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) m]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

lemma uUses_qpe (m n : ℕ) : uUses (qpeProgram m n) = 2 ^ m - 1 := by
  rw [uUses, ← sum_two_pow m]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(cost.1 m n).2 j, mul_one]

theorem uses : Uses :=
  ⟨uUses_qpe, fun m' n η => by
    simp only [uUses_qpe, Finset.sum_const, Finset.card_range, smul_eq_mul]⟩

end

end QCertBench.PWGIBBS
