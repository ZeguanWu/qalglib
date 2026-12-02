import QCertBench.MATPOWER.Ctrl
import QCertBench.BEPROD.Main

/-!
# MATPOWER: CGJ Lemma 52 (controlled `(M, γ)`-simulation)

CGJ Eq. (32): `W = (|1⟩⟨1|_J ⊗ e^{−i2^Jγ H} + |0⟩⟨0|_J ⊗ I) ∏_{j<J} (|1⟩⟨1|_j ⊗ e^{i2^jγ H} + |0⟩⟨0|_j ⊗ I)`. Here
register wire `r` holds `b_{J−r}`, so its factor has the time `τ_r = −2^J γ` for `r = 0` and `2^{J−r} γ` otherwise
(`prod_factors`). Each factor is Theorem 7's algorithm, controlled and placed (`facAlg`), a
`(1, a + 3, ε/(4(J + 1)²))`-block-encoding of the factor (`fac_enc`); item BEPROD's Corollary 55 (CGJ Corollary 49)
gives the product's error `4(J + 1)² · ε/(4(J + 1)²) = ε`.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- A gate on wires of wires (the argument of item AE's `embed_trans`, repeated so that this item does not
import AE). -/
lemma embed_trans' {k l w : ℕ} (e : Fin k ↪ Fin l) (f : Fin l ↪ Fin w) (A : Op k) :
    embed (e.trans f) A = embed f (embed e A) := by
  ext x y
  rw [embed_apply, embed_apply, embed_apply]
  have hiff : Agree (e.trans f) x y ↔ Agree f x y ∧ Agree e (x ∘ f) (y ∘ f) := by
    constructor
    · intro h
      refine ⟨fun j hj => h j fun i hi => hj (e i) hi, fun j hj => ?_⟩
      exact h (f j) fun i hi => hj i (f.injective hi)
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjr : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hjr
        exact h2 i fun i' hi' => hj i' (by rw [Function.Embedding.trans_apply, hi'])
      · exact h1 j fun i hi => hjr ⟨i, hi⟩
  by_cases h : Agree (e.trans f) x y
  · obtain ⟨h1, h2⟩ := hiff.1 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : Agree f x y
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hiff.2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

/-! ## One factor -/

/-- The wires of register wire `r`'s factor: `controlled T` (`1 + (n + s)`) in `n + (m + s)`. -/
def wFac (n m s : ℕ) (r : Fin m) : Fin (1 + (n + s)) ↪ Fin (n + (m + s)) :=
  (ctlLast n s).trans (sumEmb n (vCtl m s r))

lemma fac_enc {n m s : ℕ} (r : Fin m) {X : Op (n + s)} {E : Op s} {ε : ℝ}
    (hX : IsBlockEncoding 1 n ε E X) :
    IsBlockEncoding 1 n ε (embed (vCtl m s r) (controlled E)) (embed (wFac n m s r) (controlled X)) := by
  refine ⟨embed_mem_unitaryGroup _ (controlled_mem_unitaryGroup hX.1), one_pos, hX.2.2.1, ?_⟩
  have hb : block (a := n) (s := m + s) (embed (wFac n m s r) (controlled X)) =
      embed (vCtl m s r) (controlled (block (a := n) (s := s) X)) := by
    rw [wFac, embed_trans', block_embed_sumEmb, block_ctlLast]
  rw [hb, Complex.ofReal_one, one_smul, ← embed_sub']
  have h1 := hX.2.2.2
  rw [Complex.ofReal_one, one_smul] at h1
  exact (norm_embed_le _ _).trans ((norm_controlled_sub_le _ _).trans h1)

/-! ## The product (32) -/

lemma bdiag_mul {m s : ℕ} (X Y : Qubits m → Op s) :
    bdiag X * bdiag Y = bdiag fun b => X b * Y b := by
  simp only [bdiag, Finset.sum_mul_sum, DENSITY.kron_mul_kron]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb' => by
    rw [proj_mul_proj_of_ne (Ne.symm hb')]
    simp [DENSITY.kron]) (by simp), proj_mul_self]

lemma bdiag_one {m s : ℕ} : bdiag (fun _ : Qubits m => (1 : Op s)) = 1 := by
  rw [bdiag, kron_sum_left, sum_proj, DENSITY.kron_one_one]

lemma prod_ofFn_bdiag {m s : ℕ} : ∀ {K : ℕ} (Y : Fin K → Qubits m → Op s),
    (List.ofFn fun r => bdiag (Y r)).prod = bdiag fun b => (List.ofFn fun r => Y r b).prod
  | 0, _ => by simp [bdiag_one]
  | K + 1, Y => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_bdiag (fun r => Y r.succ), bdiag_mul]
    simp [List.ofFn_succ]

lemma expI_add {s : ℕ} (H : Op s) (x y : ℝ) : expI x H * expI y H = expI (x + y) H := by
  rw [expI, expI, expI, ← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _),
    ← add_smul]
  congr 2
  push_cast
  ring

lemma expI_zero {s : ℕ} (H : Op s) : expI 0 H = 1 := by
  simp [expI]

lemma prod_ofFn_expI {s : ℕ} (H : Op s) : ∀ {K : ℕ} (g : Fin K → ℝ),
    (List.ofFn fun r => expI (g r) H).prod = expI (∑ r, g r) H
  | 0, _ => by simp [expI_zero]
  | K + 1, g => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_expI H (fun r => g r.succ), expI_add,
      Fin.sum_univ_succ]

/-- The time of register wire `r`: `−2^J γ` for `r = 0` (the sign bit `b_J`), `2^{J−r} γ` otherwise. -/
def tau (J : ℕ) (γ : ℝ) (r : Fin (J + 1)) : ℝ :=
  (if (r : ℕ) = 0 then -(2 : ℝ) ^ J else 2 ^ (J - r)) * γ

lemma ite_bit {x : ℝ} (c : Fin 2) : (if c = 1 then x else 0) = ((c : ℕ) : ℝ) * x := by
  rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with h | h <;> simp [h]

lemma sum_tau {J : ℕ} (γ : ℝ) (b : Qubits (J + 1)) :
    ∑ r, (if b r = 1 then tau J γ r else 0) = (signedVal b : ℝ) * γ := by
  have hT : (toNat b : ℝ) = ∑ r : Fin (J + 1), ((b r : ℕ) : ℝ) * 2 ^ (J - (r : ℕ)) := by
    rw [CIRCUIT.toNat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  have hL : ∀ r : Fin (J + 1), (if b r = 1 then tau J γ r else 0) =
      (((b r : ℕ) : ℝ) * 2 ^ (J - (r : ℕ)) -
        (if (r : ℕ) = 0 then 2 * 2 ^ J * ((b r : ℕ) : ℝ) else 0)) * γ := by
    intro r
    rw [ite_bit, tau]
    split_ifs with h
    · rw [h, Nat.sub_zero]
      ring
    · ring
  have h0 : ∑ r : Fin (J + 1), (if (r : ℕ) = 0 then 2 * 2 ^ J * ((b r : ℕ) : ℝ) else 0) =
      2 * 2 ^ J * ((b 0 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp
  rw [Finset.sum_congr rfl fun r _ => hL r, ← Finset.sum_mul, Finset.sum_sub_distrib, ← hT, h0,
    signedVal]
  push_cast
  ring

lemma prod_factors {J s : ℕ} (γ : ℝ) (H : Op s) :
    (List.ofFn fun r => embed (vCtl (J + 1) s r) (controlled (expI (tau J γ r) H))).prod =
      ctrlSim J γ H := by
  simp only [embed_vCtl]
  rw [prod_ofFn_bdiag]
  have h : ∀ b : Qubits (J + 1),
      (List.ofFn fun r => if b r = 1 then expI (tau J γ r) H else 1).prod =
        expI ((signedVal b : ℝ) * γ) H := by
    intro b
    have he : (fun r => if b r = 1 then expI (tau J γ r) H else 1) =
        fun r => expI (if b r = 1 then tau J γ r else 0) H := by
      funext r
      split_ifs <;> simp [expI_zero]
    rw [he, prod_ofFn_expI, sum_tau]
  simp only [h]
  rfl

/-! ## The algorithm -/

/-- The algorithms `A₀, A₁, …` one after the other: the operator `A₀ A₁ ⋯` (the last acts first). -/
def algProd {k n : ℕ} : List (Alg k n) → Alg k n
  | [] => .free 1 (one_mem _)
  | A :: As => .seq (algProd As) A

lemma eval_algProd {k n : ℕ} (U : Op k) : ∀ L : List (Alg k n),
    (algProd L).eval U = (L.map fun A => A.eval U).prod
  | [] => rfl
  | A :: As => by
    show A.eval U * (algProd As).eval U = _
    rw [eval_algProd U As]
    rfl

lemma uses_algProd {k n : ℕ} : ∀ L : List (Alg k n), (algProd L).uses = (L.map Alg.uses).sum
  | [] => rfl
  | A :: As => by
    show (algProd As).uses + A.uses = _
    rw [uses_algProd As, List.map_cons, List.sum_cons, add_comm]

lemma abs_tau_le {J : ℕ} (γ : ℝ) (r : Fin (J + 1)) : |tau J γ r| ≤ 2 ^ J * |γ| := by
  rw [tau, abs_mul]
  gcongr
  split_ifs
  · rw [abs_neg, abs_of_pos (by positivity)]
  · rw [abs_of_pos (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

lemma geom_le : ∀ J : ℕ, ∑ i : Fin J, (2 : ℝ) ^ (J - ((i : ℕ) + 1)) ≤ 2 ^ J
  | 0 => by simp
  | J + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, Nat.add_sub_cancel, Fin.val_succ]
    have h : ∀ i : Fin J, J + 1 - ((i : ℕ) + 1 + 1) = J - ((i : ℕ) + 1) := fun i => by omega
    simp only [h]
    have := geom_le J
    rw [pow_succ]
    linarith

lemma sum_abs_tau_le {J : ℕ} (γ : ℝ) : ∑ r, |tau J γ r| ≤ 2 * (2 ^ J * |γ|) := by
  rw [Fin.sum_univ_succ]
  have h0 : |tau J γ 0| = 2 ^ J * |γ| := by
    simp [tau, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ J by positivity)]
  have hs : ∀ i : Fin J, |tau J γ i.succ| = 2 ^ (J - ((i : ℕ) + 1)) * |γ| := by
    intro i
    simp [tau, abs_mul, Fin.val_succ]
  rw [h0, Finset.sum_congr rfl fun i _ => hs i, ← Finset.sum_mul]
  have := geom_le J
  nlinarith [abs_nonneg γ]

/-- **CGJ Lemma 52.** -/
theorem lemma52 : Lemma52 := by
  obtain ⟨C₇, hC₇, h7⟩ := theorem7
  refine ⟨3 * C₇, by positivity, ?_⟩
  intro a s J α γ ε hα hε hε1
  set ε' : ℝ := ε / (4 * ((J : ℝ) + 1) ^ 2) with hε'
  have hJ : (0 : ℝ) < 4 * ((J : ℝ) + 1) ^ 2 := by positivity
  have hε'0 : 0 < ε' := div_pos hε hJ
  have hε'1 : ε' < 1 := by
    rw [hε', div_lt_one hJ]
    have : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
    linarith
  choose T hTu hT using fun r : Fin (J + 1) => h7 a s α (tau J γ r) ε' hα hε'0 hε'1
  let G : Fin (J + 1) → Alg (a + s) ((a + 3) + ((J + 1) + s)) := fun r =>
    .place (.ctrl (T r)) (wFac (a + 3) (J + 1) s r)
  refine ⟨algProd (List.ofFn G), ?_, ?_⟩
  · rw [uses_algProd, List.map_ofFn, List.sum_ofFn]
    push_cast
    have hlog : Real.log (1 / ε') + 1 ≤ 3 * (Real.log (((J : ℝ) + 1) / ε) + 1) := by
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
      have h1 : 1 / ε' = 4 * ((J : ℝ) + 1) ^ 2 / ε := by
        rw [hε']
        field_simp
      have hl : Real.log (4 * ((J : ℝ) + 1) ^ 2 / ε) =
          Real.log 4 + 2 * Real.log ((J : ℝ) + 1) + Real.log (1 / ε) := by
        rw [Real.log_div (by positivity) hε.ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, one_div, Real.log_inv]
        push_cast
        ring
      have hl2 : Real.log (((J : ℝ) + 1) / ε) = Real.log ((J : ℝ) + 1) + Real.log (1 / ε) := by
        rw [Real.log_div (by positivity) hε.ne', one_div, Real.log_inv]
        ring
      have hl4 : Real.log 4 ≤ 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        have := Real.log_two_lt_d9
        linarith
      have hlJ : 0 ≤ Real.log ((J : ℝ) + 1) := Real.log_nonneg hJ1
      have hle : 0 ≤ Real.log (1 / ε) := by
        rw [one_div]
        exact Real.log_nonneg (one_le_inv_iff₀.2 ⟨hε, hε1.le⟩)
      rw [h1, hl, hl2]
      nlinarith
    calc (∑ r, ((T r).uses : ℝ)) ≤ ∑ r : Fin (J + 1), C₇ * (α * |tau J γ r| + Real.log (1 / ε') + 1) :=
          Finset.sum_le_sum fun r _ => hTu r
      _ = C₇ * (α * ∑ r, |tau J γ r| + ((J : ℝ) + 1) * (Real.log (1 / ε') + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ C₇ * (α * (2 * (2 ^ J * |γ|)) + ((J : ℝ) + 1) * (3 * (Real.log (((J : ℝ) + 1) / ε) + 1))) := by
          gcongr
          exact sum_abs_tau_le γ
      _ ≤ 3 * C₇ * (α * 2 ^ J * |γ| + ((J : ℝ) + 1) * (Real.log (((J : ℝ) + 1) / ε) + 1)) := by
          have hlpos : 0 ≤ Real.log (((J : ℝ) + 1) / ε) + 1 := by
            have : (1 : ℝ) ≤ ((J : ℝ) + 1) / ε := by
              rw [le_div_iff₀ hε]
              nlinarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
            linarith [Real.log_nonneg this]
          have hpos : 0 ≤ α * 2 ^ J * |γ| := by positivity
          nlinarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  · intro H U δ hH hU hδ
    have hδ0 : 0 ≤ δ := hU.2.2.1
    have hfac : ∀ r, IsBlockEncoding 1 (a + 3) ε'
        (embed (vCtl (J + 1) s r) (controlled (expI (tau J γ r) H))) ((G r).eval U) := by
      intro r
      refine fac_enc r (hT r H U δ hH hU ?_)
      have h1 := abs_tau_le γ r
      rw [hε', le_div_iff₀ hJ]
      have : 2 * |tau J γ r| * δ ≤ 2 * (2 ^ J * |γ|) * δ := by gcongr
      nlinarith
    have hprod := BEPROD.statement.2.2.2.2 ((J + 1) + s) (a + 3) (J + 1) ε'
      (fun r => embed (vCtl (J + 1) s r) (controlled (expI (tau J γ r) H)))
      (fun r => (G r).eval U)
      (fun r => embed_mem_unitaryGroup _ (controlled_mem_unitaryGroup (expI_mem H hH _))) hfac
    rw [prod_factors] at hprod
    rw [eval_algProd, List.map_ofFn]
    have he : 4 * (((J + 1 : ℕ) : ℝ)) ^ 2 * ε' = ε := by
      rw [hε']
      push_cast
      field_simp
    rw [he] at hprod
    exact hprod

end

end QCertBench.MATPOWER
