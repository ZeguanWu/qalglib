import QAlgLib.TANUSYN.Sanity
import QAlgLib.TANUCU.Sanity
import QAlgLib.RECURSIVECSD.Main

/-!
# TANUSYN: the factors of Eq. (4), and Eqs. (8) and (9)

Tan25 (arXiv:2509.25702v1), §4.2, pp. 10–11, with `n = c + k`:

1. `U = W₀ ∏_{j=1}^{2^c−1} U_{j·2^k} W_j` (Theorem 3.5 and Eq. (4); item `RECURSIVECSD`: `tanTheorem35`,
   `groupingAll`).
2. Each `W_j` by Lemma 4.3 (item `TANUCU`), to the error `δ = ε · 2^{−c}/2`.
3. Each `U_{j·2^k}` to the same error. The paper uses Corollary 3.6 here. This file uses Lemma 4.3 with
   `k = 1`, after a swap that moves the target qubit to the last wire (`Lemma43.single`; a change of route,
   `items/TANUSYN/ITEM.md`, R8).
4. Lemma 2.1: the errors and the T counts of the `2^{c+1} − 1` factors add, and the ancillas are shared
   (item `CTMODEL`, `ProgramComposition`; here `Cheap.mul`, `cheap_oprod`).
5. The count: `k + log₂(1/δ) = L + 1 ≤ 2L`. This gives Eqs. (8) and (9) for every `k` with
   `1 ≤ k ≤ n − 1` (`exists_eq89`).
-/

namespace QAlgLib.TANUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.RECURSIVECSD
open QAlgLib.TANUCU (TanLemma43 ucuBound one_le_ucuBound tanLemma43_blockForm)

noncomputable section

/-! ## Composition (Lemma 2.1) -/

/-- `U` is unitary, and some Clifford+T circuit `ε`-approximates it with at most `T` T gates and at most
`M` ancillas. -/
def Cheap {n : ℕ} (U : Op n) (ε T : ℝ) (M : ℕ) : Prop :=
  U ∈ unitaryGroup (Qubits n) ℂ ∧ ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧ (ℓ : ℝ) ≤ T ∧ m ≤ M

lemma cheap_one (n M : ℕ) : Cheap (1 : Op n) 0 0 M :=
  ⟨one_mem _, 0, 0, ⟨[], rfl, implementsWithin_one n 0⟩, by simp, Nat.zero_le _⟩

/-- **Lemma 2.1 for two factors**: errors and T counts add, the ancillas are shared. -/
lemma Cheap.mul {n : ℕ} {U₁ U₂ : Op n} {ε₁ ε₂ T₁ T₂ : ℝ} {M : ℕ} (h₁ : Cheap U₁ ε₁ T₁ M)
    (h₂ : Cheap U₂ ε₂ T₂ M) : Cheap (U₁ * U₂) (ε₁ + ε₂) (T₁ + T₂) M := by
  obtain ⟨hU₁, ℓ₁, m₁, hA₁, hℓ₁, hm₁⟩ := h₁
  obtain ⟨hU₂, ℓ₂, m₂, hA₂, hℓ₂, hm₂⟩ := h₂
  have h := (programComposition_claim n 2 M ![m₁, m₂] ![ℓ₁, ℓ₂] ![U₁, U₂] ![ε₁, ε₂]
    (Fin.forall_fin_two.2 ⟨hm₁, hm₂⟩)).1 (Fin.forall_fin_two.2 ⟨hU₁, hU₂⟩)
    (Fin.forall_fin_two.2 ⟨hA₁, hA₂⟩)
  have e : (List.ofFn ![U₁, U₂]).prod = U₁ * U₂ := by simp [List.ofFn_succ]
  rw [e, Fin.sum_univ_two, Fin.sum_univ_two] at h
  refine ⟨mul_mem hU₁ hU₂, ℓ₁ + ℓ₂, M, h, ?_, le_rfl⟩
  push_cast
  linarith

/-- **Lemma 2.1 for an ordered product** of `len` factors with the same error and the same bounds. -/
lemma cheap_oprod {n : ℕ} {F : ℕ → Op n} {ε T : ℝ} {M : ℕ} (a len : ℕ)
    (h : ∀ i, a ≤ i → i < a + len → Cheap (F i) ε T M) :
    Cheap (oprod F a len) (len * ε) (len * T) M := by
  induction len generalizing a with
  | zero => simpa using cheap_one n M
  | succ len ih =>
    have h' := (h a le_rfl (by omega)).mul (ih (a + 1) fun i hi hi' => h i (by omega) (by omega))
    have e : ∀ x : ℝ, x + len * x = ((len + 1 : ℕ) : ℝ) * x := fun x => by push_cast; ring
    rwa [← oprod_succ, e, e] at h'

/-! ## The factors (Lemma 4.3) -/

/-- **Tan25 Lemma 4.3 with the constant `C`**, for one circuit on `n + m` qubits, as item `TANUCU`'s
`tanLemma43_blockForm` gives it. -/
def Lemma43 (C : ℝ) : Prop :=
  ∀ c k : ℕ, 1 ≤ c → 1 ≤ k → ∀ V : Qubits c → Op k, (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ ℓ m : ℕ, EpsApprox (ucOp V) ε ℓ m ∧
      (ℓ : ℝ) ≤ C * ucuBound (c + k) k ε ∧ (m : ℝ) ≤ C * ucuBound (c + k) k ε

/-- Renaming the wires of `U` by a permutation `σ` moves its target from `t` to `σ t`. -/
lemma supp_embed_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {t : Fin n} {U : Op n}
    (h : Supp (fun j => j = t) U) : Supp (fun j => j = σ t) (embed σ.toEmbedding U) := by
  intro x y j hj hxy
  rw [embed_apply]
  split_ifs
  · refine h _ _ (σ.symm j) (fun h' => hj ?_) ?_
    · rw [← h', Equiv.apply_symm_apply]
    · simpa using hxy
  · rfl

/-- **Lemma 4.3 with `k = 1`, for any target qubit**: swap the target with the last wire, apply the lemma,
and swap back. Used for the factors `U_{j·2^k}`, where the paper uses Corollary 3.6. -/
lemma Lemma43.single {C : ℝ} (hC : Lemma43 C) {n q : ℕ} (hn : 2 ≤ n) {U : Op n}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hq : IsMCSingle q U) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ ℓ m : ℕ, EpsApprox U δ ℓ m ∧ (ℓ : ℝ) ≤ C * ucuBound n 1 δ ∧ (m : ℝ) ≤ C * ucuBound n 1 δ := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht, -⟩ := id hq
  have hs : Supp (fun j => j = t) U :=
    (supp_of_isMCSingle hq).mono fun j hj => Fin.ext (by omega)
  let σ : Equiv.Perm (Fin (c + 1)) := Equiv.swap t (Fin.last c)
  have hσ : σ t = Fin.last c := Equiv.swap_apply_left _ _
  obtain ⟨V, hV, hUV⟩ := isMCLast_of_supp (c := c) (k := 1) (embed_mem_unitaryGroup σ.toEmbedding hU)
    ((supp_embed_perm σ hs).mono fun j hj => by rw [hj, hσ, Fin.val_last])
  obtain ⟨ℓ, m, hA, hℓ, hm⟩ := hC c 1 (by omega) le_rfl V hV δ hδ hδ1
  have hback := (relabel_claim.2.2 (c + 1) (c + 1) m m σ.symm.toEmbedding _ δ ℓ le_rfl).1 hA
  have e : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl (Fin (c + 1)) := by
    ext i
    simp
  rw [← hUV, ← AE.embed_trans, e, embed_refl] at hback
  exact ⟨ℓ, m, hback, hℓ, hm⟩

/-! ## The count -/

/-- **The expression in Eq. (8)**, `2^{(n+k)/2} √L + 4^k L`. -/
def eq8 (n k : ℕ) (L : ℝ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) + k) / 2) * Real.sqrt L + 4 ^ k * L

/-- Lemma 4.3's bound at `k = 1` is at most its bound at `k`. -/
lemma ucuBound_one_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ucuBound n 1 δ ≤ ucuBound n k δ := by
  have hk1 : ((1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ ((1 : ℕ) : ℝ) + Real.logb 2 (1 / δ) :=
    (Nat.cast_nonneg 1).trans (TANUCU.le_add_logb 1 hδ hδ1)
  have h2 : ((1 : ℕ) : ℝ) + Real.logb 2 (1 / δ) ≤ k + Real.logb 2 (1 / δ) :=
    add_le_add hk1 le_rfl
  refine add_le_add (mul_le_mul ?_ (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity))
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) hk) h2 h1 (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **The count** (p. 11): for `δ = ε · 2^{−c}/2`, Lemma 4.3's bound is at most twice the expression in
Eq. (8), because `k + log₂(1/δ) = L + 1 ≤ 2L`. -/
lemma ucuBound_le {c k : ℕ} (hn : 2 ≤ c + k) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    ucuBound (c + k) k (ε / (2 * 2 ^ c)) ≤ 2 * eq8 (c + k) k (bigL (c + k) ε) := by
  have hL := one_lt_bigL hn hε hε2
  have e : (k : ℝ) + Real.logb 2 (1 / (ε / (2 * 2 ^ c))) = bigL (c + k) ε + 1 := by
    rw [one_div_div, div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), bigL]
    push_cast
    ring
  rw [ucuBound, e, eq8]
  generalize bigL (c + k) ε = L at hL
  have h1 : Real.sqrt (L + 1) ≤ 2 * Real.sqrt L := by
    calc Real.sqrt (L + 1) ≤ Real.sqrt (2 ^ 2 * L) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt L := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 : (2 : ℝ) ^ ((((c + k : ℕ) : ℝ) + k) / 2) * Real.sqrt (L + 1) ≤
      (2 : ℝ) ^ ((((c + k : ℕ) : ℝ) + k) / 2) * (2 * Real.sqrt L) := by gcongr
  have h3 : (4 : ℝ) ^ k * (L + 1) ≤ 4 ^ k * (2 * L) := by
    gcongr
    linarith
  linarith

/-! ## Eqs. (8) and (9) -/

/-- **Eqs. (8) and (9) with the constant `D`**: for `n = c + k` with `c, k ≥ 1` and `0 < ε < 2`, every
`U ∈ U(2^n)` is `ε`-approximated with at most `D · 2^{n−k} (2^{(n+k)/2} √L + 4^k L)` T gates and at most
`D (2^{(n+k)/2} √L + 4^k L)` ancillas. -/
def Eq89 (D : ℝ) : Prop :=
  ∀ c k : ℕ, 1 ≤ c → 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 2 → ∀ U ∈ unitaryGroup (Qubits (c + k)) ℂ,
    ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
      (ℓ : ℝ) ≤ D * (2 ^ c * eq8 (c + k) k (bigL (c + k) ε)) ∧
      (m : ℝ) ≤ D * eq8 (c + k) k (bigL (c + k) ε)

/-- **Eqs. (8) and (9)** (p. 11), from Lemma 4.3. -/
theorem exists_eq89 (H : TanLemma43) : ∃ D : ℝ, 0 ≤ D ∧ Eq89 D := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, Lemma43 C := tanLemma43_blockForm H
  refine ⟨4 * |C|, by positivity, fun c k hc hk ε hε hε2 U hU => ?_⟩
  -- the error `δ = ε · 2^{−c}/2` of each factor
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (2 * 2 ^ c) := ⟨_, rfl⟩
  have hc2 : (2 : ℝ) ≤ 2 ^ c := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hc
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδε : δ * (2 * 2 ^ c) = ε := by
    rw [hδ]
    field_simp
  have hδ1 : δ < 1 := by nlinarith
  -- the bounds `T` and `M` for each factor
  obtain ⟨B, hB⟩ : ∃ B, B = ucuBound (c + k) k δ := ⟨_, rfl⟩
  have hB1 : ucuBound (c + k) 1 δ ≤ B := hB ▸ ucuBound_one_le (c + k) hk hδ0 hδ1
  have hB0 : 0 ≤ ucuBound (c + k) 1 δ :=
    zero_le_one.trans (one_le_ucuBound (c + k) 1 le_rfl hδ0 hδ1)
  have hB2 : B ≤ 2 * eq8 (c + k) k (bigL (c + k) ε) := by
    rw [hB, hδ]
    exact ucuBound_le (by omega) hε hε2
  obtain ⟨T, hT⟩ : ∃ T, T = |C| * B := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg (abs_nonneg C) (hB0.trans hB1)
  have hbound : ∀ b : ℝ, 0 ≤ b → b ≤ B → C * b ≤ T := fun b h0 h1 =>
    hT ▸ mul_le_mul (le_abs_self C) h1 h0 (abs_nonneg C)
  have hcheap : ∀ (X : Op (c + k)) (b : ℝ), X ∈ unitaryGroup (Qubits (c + k)) ℂ → 0 ≤ b → b ≤ B →
      (∃ ℓ m : ℕ, EpsApprox X δ ℓ m ∧ (ℓ : ℝ) ≤ C * b ∧ (m : ℝ) ≤ C * b) → Cheap X δ T ⌊T⌋₊ := by
    rintro X b hX h0 h1 ⟨ℓ, m, hA, hℓ, hm⟩
    exact ⟨hX, ℓ, m, hA, hℓ.trans (hbound b h0 h1), Nat.le_floor (hm.trans (hbound b h0 h1))⟩
  -- `U = W₀ ∏_{j=1}^{2^c−1} U_{j·2^k} W_j`
  obtain ⟨F, hF, hU'⟩ := tanTheorem35 (c + k) (by omega) U hU
  obtain ⟨hW, hprod⟩ := groupingAll c k hc hk U hU F hF hU'
  have hcW : ∀ j, j < 2 ^ c → Cheap (oprod F (j * 2 ^ k + 1) (2 ^ k - 1)) δ T ⌊T⌋₊ := by
    intro j hj
    obtain ⟨V, hV, hWV⟩ := hW j hj
    rw [hWV]
    exact hcheap _ B (ucOp_mem_unitaryGroup hV) (hB0.trans hB1) le_rfl
      (hB ▸ hC c k hc hk V hV δ hδ0 hδ1)
  have hcU : ∀ j, 1 ≤ j → j < 2 ^ c → Cheap (F (j * 2 ^ k)) δ T ⌊T⌋₊ := by
    intro j hj hjc
    have h1 : 1 ≤ j * 2 ^ k := Nat.mul_pos hj (by positivity)
    have h2 : j * 2 ^ k < 2 ^ (c + k) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right hjc (by positivity)
    obtain ⟨hFu, hFs⟩ := hF _ h1 h2
    exact hcheap _ _ hFu hB0 hB1 (hC.single (by omega) hFu hFs hδ0 hδ1)
  -- Lemma 2.1
  have h0 := hcW 0 (by positivity)
  rw [zero_mul, zero_add] at h0
  have hall := h0.mul (cheap_oprod 1 (2 ^ c - 1) fun j hj hj' =>
    (hcU j hj (by omega)).mul (hcW j (by omega)))
  rw [← hprod, Nat.cast_sub Nat.one_le_two_pow] at hall
  push_cast at hall
  obtain ⟨-, ℓ, m, ⟨P, hP, hPi⟩, hℓ, hm⟩ := hall
  have hm' : (m : ℝ) ≤ T := (Nat.cast_le.2 hm).trans (Nat.floor_le hT0)
  have hT2 : T ≤ 2 * |C| * eq8 (c + k) k (bigL (c + k) ε) := by
    have := mul_le_mul_of_nonneg_left hB2 (abs_nonneg C)
    linarith
  refine ⟨ℓ, m, ⟨P, hP, implementsWithin_mono hPi ?_⟩, ?_, ?_⟩
  · -- the total error is `(2^{c+1} − 1) δ ≤ ε`
    linarith
  · calc (ℓ : ℝ) ≤ 2 * 2 ^ c * T := by linarith
      _ ≤ 2 * 2 ^ c * (2 * |C| * eq8 (c + k) k (bigL (c + k) ε)) := by gcongr
      _ = 4 * |C| * (2 ^ c * eq8 (c + k) k (bigL (c + k) ε)) := by ring
  · linarith

end

end QAlgLib.TANUSYN
