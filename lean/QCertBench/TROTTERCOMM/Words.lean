import QCertBench.TROTTERCOMM.Statement
import QCertBench.HADAMARDLEMMA.Main

/-!
# TROTTERCOMM: counting nested commutators (CSTWZ App. C, (190)–(191))

`alphaComm_le_count`: for layers `A_i = c_i H_{σ(i)}` and `X = c H_γ` with `|c_i|, |c| ≤ 1`, whose
labels `i ↦ (stage(i), σ(i)) ∈ Fin Υ × Fin Γ` are injective,
`α_comm(A, X) ≤ p! Υ^p ∑_{γ_2,…,γ_{p+1}} ‖[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_γ]]‖`. The steps:
* each multinomial coefficient is at most `p!` (`alphaComm_le_factorial_mul`);
* each `ad_{A_s}^{q_s} ⋯ ad_{A_1}^{q_1}(X)` is the word `ad_{A_{w_p}} ⋯ ad_{A_{w_1}}(X)` of the sorted
  word `w` of the composition `q`, and distinct compositions give distinct words
  (`sum_nestedAd_le_words`);
* the coefficients only shrink the norm (`norm_wordAd_smul_le`), as in App. C, where the
  coefficients do not appear in (186);
* a word of layers is determined by its stage and summand sequences, so at most `Υ^p` words of layers
  give one summand sequence (`sum_words_map_le`): CSTWZ's "Each operator `H_{γ_2}, …, H_{γ_{p+1}}` can
  appear in `Υ` possible stages and hence there are `Υ^p` possibilities in total";
* a summand word is a nested commutator of `α̃_comm` (`wordAd_ofFn`).
-/

namespace QCertBench.TROTTERCOMM

open Matrix QCertBench.HADAMARDLEMMA
open scoped Matrix.Norms.L2Operator Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

/-- The word `ad_{A_{w_m}} ⋯ ad_{A_{w_1}}(X)` for `w = [w_1, …, w_m]` (`w_1` applied first). -/
noncomputable def wordAd {s : ℕ} (A : Fin s → M) (w : List (Fin s)) (X : M) : M :=
  w.foldl (fun Y i => ad (A i) Y) X

/-- The words of length `p` over `Fin s`. -/
def words (s p : ℕ) : Finset (List (Fin s)) :=
  Finset.univ.image fun g : Fin p → Fin s => List.ofFn g

theorem wordAd_append {s : ℕ} (A : Fin s → M) (w w' : List (Fin s)) (X : M) :
    wordAd A (w ++ w') X = wordAd A w' (wordAd A w X) := by
  simp [wordAd, List.foldl_append]

theorem wordAd_replicate {s : ℕ} (A : Fin s → M) (i : Fin s) :
    ∀ (n : ℕ) (X : M), wordAd A (List.replicate n i) X = (ad (A i) ^ n) X
  | 0, X => by simp [wordAd]
  | n + 1, X => by
    rw [List.replicate_succ', wordAd_append, wordAd_replicate A i n X]
    simp [wordAd, pow_succ']

theorem wordAd_map_succ {s : ℕ} (a : M) (A : Fin s → M) (w : List (Fin s)) (X : M) :
    wordAd (Fin.cons a A : Fin (s + 1) → M) (w.map Fin.succ) X = wordAd A w X := by
  simp [wordAd, List.foldl_map]

theorem mem_words {s p : ℕ} {w : List (Fin s)} : w ∈ words s p ↔ w.length = p := by
  constructor
  · intro h
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 h
    simp
  · intro h
    subst h
    exact Finset.mem_image.2 ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

/-- **Multinomials are at most `p!`**: `α_comm(A, X) ≤ p! ∑_q ‖ad_{A_s}^{q_s} ⋯ ad_{A_1}^{q_1}(X)‖`. -/
theorem alphaComm_le_factorial_mul {s : ℕ} (A : Fin s → M) (X : M) (p : ℕ) :
    alphaComm A X p ≤ (p ! : ℝ) *
      ∑ q ∈ Finset.Nat.antidiagonalTuple s p, ‖nestedAd A q X‖ := by
  rw [alphaComm, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsum : ∑ i, q i = p := (Finset.Nat.mem_antidiagonalTuple.1 hq)
  have hspec := Nat.multinomial_spec Finset.univ q
  have hpos : 0 < ∏ i, (q i)! := Finset.prod_pos fun i _ => Nat.factorial_pos _
  have hle : Nat.multinomial Finset.univ q ≤ p ! := by
    rw [← hsum, ← hspec]
    exact Nat.le_mul_of_pos_left _ hpos
  exact_mod_cast hle

/-- **Compositions give distinct sorted words**:
`∑_q ‖ad_{A_s}^{q_s} ⋯ ad_{A_1}^{q_1}(X)‖ ≤ ∑_{|w| = p} ‖ad_{A_{w_p}} ⋯ ad_{A_{w_1}}(X)‖`. -/
theorem sum_nestedAd_le_words : ∀ {s : ℕ} (A : Fin s → M) (p : ℕ) (X : M),
    ∑ q ∈ Finset.Nat.antidiagonalTuple s p, ‖nestedAd A q X‖ ≤
      ∑ w ∈ words s p, ‖wordAd A w X‖
  | 0, A, p, X => by
    rcases p with _ | p
    · rw [Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton]
      have hw : words 0 0 = {[]} := by
        ext w; simp [mem_words, List.length_eq_zero_iff]
      rw [hw, Finset.sum_singleton]
      simp [nestedAd, wordAd]
    · rw [Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  | s + 1, A', p, X => by
    obtain ⟨a, A, rfl⟩ : ∃ (a : M) (A : Fin s → M), A' = Fin.cons a A :=
      ⟨A' 0, Fin.tail A', (Fin.cons_self_tail A').symm⟩
    rw [sum_antidiagonalTuple_succ]
    simp only [nestedAd_cons]
    calc ∑ n ∈ Finset.range (p + 1), ∑ q ∈ Finset.Nat.antidiagonalTuple s (p - n),
          ‖nestedAd A q ((ad a ^ n) X)‖
        ≤ ∑ n ∈ Finset.range (p + 1), ∑ w ∈ words s (p - n), ‖wordAd A w ((ad a ^ n) X)‖ :=
          Finset.sum_le_sum fun n _ => sum_nestedAd_le_words A (p - n) _
      _ = ∑ x ∈ (Finset.range (p + 1)).sigma (fun n => words s (p - n)),
            ‖wordAd (Fin.cons a A : Fin (s + 1) → M)
              (List.replicate x.1 0 ++ x.2.map Fin.succ) X‖ := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
          rw [wordAd_append, wordAd_replicate, wordAd_map_succ, Fin.cons_zero]
      _ = ∑ w ∈ ((Finset.range (p + 1)).sigma (fun n => words s (p - n))).image
              (fun x => List.replicate x.1 (0 : Fin (s + 1)) ++ x.2.map Fin.succ),
            ‖wordAd (Fin.cons a A : Fin (s + 1) → M) w X‖ := by
          rw [Finset.sum_image]
          rintro ⟨n, w⟩ _ ⟨n', w'⟩ _ h
          simp only at h
          have hc := congrArg (List.count (0 : Fin (s + 1))) h
          have h0 : ∀ v : List (Fin s), (v.map Fin.succ).count (0 : Fin (s + 1)) = 0 := by
            intro v
            rw [List.count_eq_zero]
            simp [Fin.succ_ne_zero]
          simp only [List.count_append, List.count_replicate_self, h0, add_zero] at hc
          subst hc
          have hw := List.append_cancel_left h
          have := List.map_injective_iff.2 (Fin.succ_injective s) hw
          subst this
          rfl
      _ ≤ ∑ w ∈ words (s + 1) p, ‖wordAd (Fin.cons a A : Fin (s + 1) → M) w X‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
          intro w hw
          obtain ⟨⟨n, v⟩, hx, rfl⟩ := Finset.mem_image.1 hw
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          rw [mem_words] at hx ⊢
          simp only [List.length_append, List.length_replicate, List.length_map, hx.2]
          omega

/-- **The coefficients only shrink the norm**: for `A_i = c_i K_i` and `X = d Y` with
`|c_i|, |d| ≤ 1`, `‖ad_{A_{w_m}} ⋯ ad_{A_{w_1}}(X)‖ ≤ ‖ad_{K_{w_m}} ⋯ ad_{K_{w_1}}(Y)‖`. -/
theorem norm_wordAd_smul_le {s : ℕ} (c : Fin s → ℝ) (K : Fin s → M) (hc : ∀ i, |c i| ≤ 1) :
    ∀ (w : List (Fin s)) (d : ℝ) (Y : M), |d| ≤ 1 →
      ‖wordAd (fun i => c i • K i) w (d • Y)‖ ≤ ‖wordAd K w Y‖
  | [], d, Y, hd => by
    simp only [wordAd, List.foldl_nil, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hd
  | i :: w, d, Y, hd => by
    have h : ad (c i • K i) (d • Y) = (c i * d) • ad (K i) Y := by
      rw [ad_smul_apply, map_smul, smul_smul]
    have hcd : |c i * d| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (c i), abs_nonneg d, hc i]
    have := norm_wordAd_smul_le c K hc w (c i * d) (ad (K i) Y) hcd
    simpa only [wordAd, List.foldl_cons, h] using this

/-- **`Υ^p` stage sequences per summand sequence**: if `i ↦ (st i, σ i)` is injective, then
`∑_{|w| = p} F(σ ∘ w) ≤ Υ^p ∑_{|v| = p} F(v)` for `F ≥ 0`. -/
theorem sum_words_map_le {s Υ Γ : ℕ} (st : Fin s → Fin Υ) (σ : Fin s → Fin Γ)
    (hinj : Function.Injective fun i => (st i, σ i)) (F : List (Fin Γ) → ℝ) (hF : ∀ v, 0 ≤ F v)
    (p : ℕ) :
    ∑ w ∈ words s p, F (w.map σ) ≤ (Υ : ℝ) ^ p * ∑ v ∈ words Γ p, F v := by
  have hw : ∀ (t : ℕ) (G : List (Fin t) → ℝ), ∑ w ∈ words t p, G w =
      ∑ g : Fin p → Fin t, G (List.ofFn g) := fun t G => by
    rw [words, Finset.sum_image fun g _ g' _ h => List.ofFn_injective h]
  rw [hw, hw]
  let emb : (Fin p → Fin s) → (Fin p → Fin Υ) × (Fin p → Fin Γ) := fun g => (st ∘ g, σ ∘ g)
  have hemb : Function.Injective emb := fun g g' h => by
    funext j
    have h1 := congrFun (congrArg Prod.fst h) j
    have h2 := congrFun (congrArg Prod.snd h) j
    exact hinj (Prod.ext h1 h2)
  calc ∑ g : Fin p → Fin s, F ((List.ofFn g).map σ)
      = ∑ y ∈ Finset.univ.image emb, F (List.ofFn y.2) := by
        rw [Finset.sum_image fun g _ g' _ h => hemb h]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp [emb, List.map_ofFn]
    _ ≤ ∑ y : (Fin p → Fin Υ) × (Fin p → Fin Γ), F (List.ofFn y.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hF _
    _ = (Υ : ℝ) ^ p * ∑ g : Fin p → Fin Γ, F (List.ofFn g) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **A summand word is a nested commutator** of `α̃_comm`:
`ad_{H_{g_p}} ⋯ ad_{H_{g_1}}(H_γ) = [H_{g_p}, ⋯ [H_{g_1}, H_γ]]`. -/
theorem wordAd_ofFn {Γ : ℕ} (H : Fin Γ → M) (γ : Fin Γ) :
    ∀ {p : ℕ} (g : Fin p → Fin Γ),
      wordAd H (List.ofFn g) (H γ) = nestedComm H (Fin.cons γ g : Fin (p + 1) → Fin Γ)
  | 0, g => by simp [wordAd, nestedComm]
  | p + 1, g => by
    rw [List.ofFn_succ', List.concat_eq_append, wordAd_append, wordAd_ofFn H γ (fun i => g i.castSucc)]
    have h1 : (Fin.cons γ g : Fin (p + 1 + 1) → Fin Γ) (Fin.last (p + 1)) = g (Fin.last p) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have h2 : (fun i : Fin (p + 1) => (Fin.cons γ g : Fin (p + 1 + 1) → Fin Γ) i.castSucc) =
        (Fin.cons γ (fun i : Fin p => g i.castSucc) : Fin (p + 1) → Fin Γ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    simp only [nestedComm, h1, h2, wordAd, List.foldl_cons, List.foldl_nil, ad_apply']

/-- `α̃_comm` as a sum over the innermost summand. -/
theorem alphaTilde_eq {Γ : ℕ} (H : Fin Γ → M) (p : ℕ) :
    alphaTilde H p = ∑ γ, ∑ g : Fin p → Fin Γ,
      ‖nestedComm H (Fin.cons γ g : Fin (p + 1) → Fin Γ)‖ := by
  rw [alphaTilde, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin Γ) _ _ fun x => rfl).symm

/-- **CSTWZ (191)** for one term: for layers `A_i = c_i H_{σ(i)}` and `X = c H_γ` with
`|c_i|, |c| ≤ 1` and injective labels `i ↦ (st i, σ i)`,
`α_comm(A, X) ≤ p! Υ^p ∑_g ‖[H_{g_p}, ⋯ [H_{g_1}, H_γ]]‖`. -/
theorem alphaComm_le_count {s Υ Γ : ℕ} (H : Fin Γ → M) (c : Fin s → ℝ) (σ : Fin s → Fin Γ)
    (st : Fin s → Fin Υ) (hinj : Function.Injective fun i => (st i, σ i)) (hc : ∀ i, |c i| ≤ 1)
    (d : ℝ) (hd : |d| ≤ 1) (γ : Fin Γ) (p : ℕ) :
    alphaComm (fun i => c i • H (σ i)) (d • H γ) p ≤
      (p ! : ℝ) * (Υ : ℝ) ^ p * ∑ g : Fin p → Fin Γ,
        ‖nestedComm H (Fin.cons γ g : Fin (p + 1) → Fin Γ)‖ := by
  have hp : (0 : ℝ) ≤ p ! := by positivity
  calc alphaComm (fun i => c i • H (σ i)) (d • H γ) p
      ≤ (p ! : ℝ) * ∑ w ∈ words s p, ‖wordAd (fun i => c i • H (σ i)) w (d • H γ)‖ :=
        (alphaComm_le_factorial_mul _ _ p).trans
          (mul_le_mul_of_nonneg_left (sum_nestedAd_le_words _ p _) hp)
    _ ≤ (p ! : ℝ) * ∑ w ∈ words s p, ‖wordAd H (w.map σ) (H γ)‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) hp
        refine (norm_wordAd_smul_le c (fun i => H (σ i)) hc w d (H γ) hd).trans (le_of_eq ?_)
        simp [wordAd, List.foldl_map]
    _ ≤ (p ! : ℝ) * ((Υ : ℝ) ^ p * ∑ v ∈ words Γ p, ‖wordAd H v (H γ)‖) :=
        mul_le_mul_of_nonneg_left
          (sum_words_map_le st σ hinj (fun v => ‖wordAd H v (H γ)‖) (fun _ => norm_nonneg _) p) hp
    _ = (p ! : ℝ) * (Υ : ℝ) ^ p * ∑ g : Fin p → Fin Γ,
          ‖nestedComm H (Fin.cons γ g : Fin (p + 1) → Fin Γ)‖ := by
        rw [words, Finset.sum_image fun g _ g' _ h => List.ofFn_injective h, mul_assoc]
        simp only [wordAd_ofFn]

end QCertBench.TROTTERCOMM
