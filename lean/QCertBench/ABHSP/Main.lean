import QCertBench.ABHSP.Sampling
import QCertBench.ABHSP.System
import QCertBench.ABHSP.Generation

/-!
# ABHSP: Lomont Theorem 3.13 (the main theorem)

Lomont's argument (§3.5.2, p. 23): the `T` readings are independent and uniform on `H^⊥`
(`runProb_eq`); with probability `ψ_T(H^⊥) ≥ 1 − 2^{−t₁}` (Theorem D.1) they generate `H^⊥`; then
the solutions of (70) are `H^⊥⊥ = H` (`System70`, Theorem 3.10), and `S` uniform solutions generate
`H` with probability `ψ_S(H) ≥ 1 − 2^{−t₂}` (Theorem D.1 again).
-/

namespace QCertBench.ABHSP

open Matrix Finset QCertBench.DFT QCertBench.ADVPOS QCertBench.HELSTROM QCertBench.DENSITY
open scoped Classical

noncomputable section

variable {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]

/-! ## Generating a subgroup with tuples of `G` -/

lemma mem_of_closure_eq {L : AddSubgroup (Grp N)} {n : ℕ} {ω : Fin n → Grp N}
    (h : AddSubgroup.closure (Set.range ω) = L) (i : Fin n) : ω i ∈ L :=
  h ▸ AddSubgroup.subset_closure (Set.mem_range_self i)

/-- Tuples of `G` generating a subgroup `L` are the tuples of `L` generating `L`. -/
lemma natCard_closure_eq (L : AddSubgroup (Grp N)) (n : ℕ) :
    Nat.card {ω : Fin n → Grp N // AddSubgroup.closure (Set.range ω) = L} =
      Nat.card {s : Fin n → L // AddSubgroup.closure (Set.range s) = ⊤} := by
  have key : ∀ s : Fin n → L, AddSubgroup.closure (Set.range s) = ⊤ ↔
      AddSubgroup.closure (Set.range fun i => (s i : Grp N)) = L := by
    intro s
    have hinj : Function.Injective L.subtype := Subtype.coe_injective
    rw [← (AddSubgroup.map_injective hinj).eq_iff, AddMonoidHom.map_closure, ← Set.range_comp,
      ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]
    rfl
  refine Nat.card_congr
    { toFun := fun ω => ⟨fun i => ⟨ω.1 i, mem_of_closure_eq N ω.2 i⟩, by
          rw [key]; exact ω.2⟩
      invFun := fun s => ⟨fun i => (s.1 i : Grp N), (key s.1).1 s.2⟩
      left_inv := fun ω => rfl
      right_inv := fun s => rfl }

/-- `x ↦ χ_x(h)`'s kernel in the second variable: `{h | χ_x(h) = 1}`. -/
def kerChi (x : Grp N) : AddSubgroup (Grp N) where
  carrier := {h | chi N x h = 1}
  zero_mem' := chi_zero_right N x
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [chi_add_right, ha, hb, one_mul]
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [chi_neg_right, ha, inv_one]

lemma orth_closure (S : Set (Grp N)) : orth N (AddSubgroup.closure S) = orth N S := by
  ext x
  constructor
  · exact fun hx h hh => hx h (AddSubgroup.subset_closure hh)
  · intro hx
    have : AddSubgroup.closure S ≤ kerChi N x := (AddSubgroup.closure_le _).2 fun h hh => hx h hh
    exact fun h hh => this hh

/-- Readings that generate `H^⊥` have solution set `H^⊥⊥ = H`. -/
lemma sol_eq_of_closure {H : AddSubgroup (Grp N)} {T : ℕ} {ω : Fin T → Grp N}
    (hω : AddSubgroup.closure (Set.range ω) = orthSub N H) :
    (sol N ω : Set (Grp N)) = H := by
  ext x
  rw [Finset.mem_coe, mem_sol_iff]
  have : (∀ j, chi N x (ω j) = 1) ↔ x ∈ orth N (Set.range ω) := by
    simp only [mem_orth, Set.forall_mem_range]
  rw [this, ← orth_closure, hω, coe_orthSub, orth_orth]


/-! ## The classical step -/

omit [∀ j, NeZero (N j)] in
lemma ite_div' {p : Prop} [Decidable p] (a c : ℝ) : (if p then a / c else 0) = (if p then a else 0) / c := by
  split_ifs <;> simp

/-- The probability that the classical step outputs a set in `E`. -/
lemma sum_indicator_hspPost (S : ℕ) {T : ℕ} (ω : Fin T → Grp N) (E : Set (Finset (Grp N))) :
    ∑ F, E.indicator (hspPost N S ω) F =
      (#{s ∈ Fintype.piFinset (fun _ : Fin S => sol N ω) | Finset.univ.image s ∈ E} : ℝ) /
        (#(sol N ω) : ℝ) ^ S := by
  simp only [Set.indicator_apply, hspPost, ite_div']
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.sum_filter, ← Nat.cast_sum]
  congr 1
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun s : Fin S → Grp N => Finset.univ.image s)
    (s := (Fintype.piFinset fun _ : Fin S => sol N ω).filter fun s => Finset.univ.image s ∈ E)
    (t := Finset.univ.filter fun F => F ∈ E)
    (fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hFE : F ∈ E := (Finset.mem_filter.1 hF).2
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun s _ => ?_
  constructor
  · intro h
    exact ⟨h ▸ hFE, h⟩
  · exact fun h => h.2

variable {N}

/-- On readings that generate `H^⊥`, the classical step succeeds with probability `ψ_S(H)`. -/
lemma sum_generates_hspPost {H : AddSubgroup (Grp N)} {T : ℕ} {ω : Fin T → Grp N}
    (hω : AddSubgroup.closure (Set.range ω) = orthSub N H) (S : ℕ) :
    ∑ F, (Generates N H).indicator (hspPost N S ω) F = genProb H S := by
  have hsol := sol_eq_of_closure N hω
  have hcard : #(sol N ω) = Fintype.card H := by
    rw [← Set.ncard_coe_finset, hsol, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rfl
  rw [sum_indicator_hspPost, hcard, genProb]
  congr 2
  rw [← natCard_closure_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.ext fun s => ?_)
  rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset]
  have hrange : ((Finset.univ.image s : Finset (Grp N)) : Set (Grp N)) = Set.range s := by simp
  simp only [Finset.mem_univ, true_and, Generates, Set.mem_ofPred_eq, hrange]
  constructor
  · rintro ⟨-, -, h⟩
    exact h
  · intro h
    have hsub : Set.range s ⊆ H := h ▸ AddSubgroup.subset_closure
    refine ⟨fun i => ?_, hsub, h⟩
    rw [← Finset.mem_coe, hsol]
    exact hsub (Set.mem_range_self i)

/-! ## Theorem D.1 for the subgroups `H^⊥` and `H` -/

/-- Theorem D.1 for a subgroup `L` of `G`, with `n ≥ t + ⌈log₂ |G|⌉` samples. -/
lemma genProb_subgroup_ge (L : AddSubgroup (Grp N)) {t n : ℕ} (hn : t + logG N ≤ n) :
    1 - 1 / (2 : ℝ) ^ t ≤ genProb L n := by
  have hcard : Fintype.card L ≤ Fintype.card (Grp N) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hc : Nat.clog 2 (Fintype.card L) ≤ logG N := Nat.clog_mono_right 2 hcard
  have hD1 := theoremD1 L (n - Nat.clog 2 (Fintype.card L))
  rw [Nat.sub_add_cancel (by omega)] at hD1
  refine le_trans ?_ hD1
  have hmono : (2 : ℝ) ^ t ≤ 2 ^ (n - Nat.clog 2 (Fintype.card L)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : 1 / (2 : ℝ) ^ (n - Nat.clog 2 (Fintype.card L)) ≤ 1 / 2 ^ t :=
    one_div_le_one_div_of_le (by positivity) hmono
  linarith

lemma genProb_nonneg (K : Type*) [AddGroup K] [Fintype K] (n : ℕ) : 0 ≤ genProb K n := by
  unfold genProb
  positivity

/-! ## The bound `(1 − 2^{−t₁})(1 − 2^{−t₂})` -/

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]

lemma hspAlg_queries (t₁ t₂ : ℕ) : (hspAlg N Y t₁ t₂).queries = t₁ + logG N := by
  simp [SamplingAlg.queries, hspAlg, run, Algorithm.queries]

lemma hspAlg_bound (t₁ t₂ : ℕ) {H : AddSubgroup (Grp N)} {f : Grp N → Y}
    (hf : SeparatesCosets N f H) :
    (1 - 1 / (2 : ℝ) ^ t₁) * (1 - 1 / (2 : ℝ) ^ t₂) ≤
      (hspAlg N Y t₁ t₂).outProb (xorQuery Unit f) (Generates N H) := by
  set A := hspAlg N Y t₁ t₂ with hA
  set K := orthSub N H
  set nO : ℝ := (Nat.card (orth N H) : ℝ)
  have hrun : ∀ g, A.runProb (xorQuery Unit f) g =
      (orth N H).indicator (fun _ => 1 / nO) g := fun g => runProb_eq hf g
  have hruns : A.runs = t₁ + logG N := rfl
  have hpost : ∀ ω, A.post ω = hspPost N (t₂ + logG N) ω := fun ω => rfl
  unfold SamplingAlg.outProb
  set Gen := Finset.univ.filter fun ω : Fin A.runs → Grp N =>
    AddSubgroup.closure (Set.range ω) = K
  have hnn : ∀ ω : Fin A.runs → Grp N, 0 ≤ (∏ i, A.runProb (xorQuery Unit f) (ω i)) *
      ∑ F, (Generates N H).indicator (A.post ω) F := by
    intro ω
    refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (Finset.sum_nonneg fun F _ => ?_)
    · rw [hrun]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · exact Set.indicator_nonneg (fun F _ => A.post_nonneg ω F) _
  have hterm : ∀ ω ∈ Gen, (∏ i, A.runProb (xorQuery Unit f) (ω i)) *
      ∑ F, (Generates N H).indicator (A.post ω) F =
        (1 / nO) ^ A.runs * genProb H (t₂ + logG N) := by
    intro ω hω
    have hcl : AddSubgroup.closure (Set.range ω) = K := (Finset.mem_filter.1 hω).2
    have hprod : ∏ i, A.runProb (xorQuery Unit f) (ω i) = (1 / nO) ^ A.runs := by
      rw [Finset.prod_congr rfl fun i _ => by
        rw [hrun, Set.indicator_of_mem (show ω i ∈ orth N H from mem_of_closure_eq N hcl i)],
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hprod, hpost, sum_generates_hspPost hcl]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gen)
    (fun ω _ _ => hnn ω)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hle
  have hgen : (Gen.card : ℝ) * (1 / nO) ^ A.runs = genProb K A.runs := by
    have hc : Gen.card = Nat.card {s : Fin A.runs → K // AddSubgroup.closure (Set.range s) = ⊤} := by
      rw [← natCard_closure_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hK : (Fintype.card K : ℝ) = nO := by
      rw [← Nat.card_eq_fintype_card]
      rfl
    rw [hc, genProb, hK, one_div, inv_pow, div_eq_mul_inv]
  have hD1K : 1 - 1 / (2 : ℝ) ^ t₁ ≤ genProb K A.runs :=
    genProb_subgroup_ge K (by rw [hruns])
  have hD1H : 1 - 1 / (2 : ℝ) ^ t₂ ≤ genProb H (t₂ + logG N) :=
    genProb_subgroup_ge H le_rfl
  have hpos2 : (0 : ℝ) ≤ 1 - 1 / 2 ^ t₂ := by
    have : (1 : ℝ) / 2 ^ t₂ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    linarith
  calc (1 - 1 / (2 : ℝ) ^ t₁) * (1 - 1 / (2 : ℝ) ^ t₂)
      ≤ genProb K A.runs * genProb H (t₂ + logG N) :=
        mul_le_mul hD1K hD1H hpos2 (genProb_nonneg K _)
    _ = (Gen.card : ℝ) * ((1 / nO) ^ A.runs * genProb H (t₂ + logG N)) := by
        rw [← hgen]
        ring
    _ ≤ _ := hle

theorem algorithmBound : AlgorithmBound := by
  intro k N _ Y _ _ _ t₁ t₂
  exact ⟨hspAlg_queries t₁ t₂, fun H f hf => hspAlg_bound t₁ t₂ hf⟩

/-! ## Lomont's choice `t₁ = t₂ = ⌈log₂ |G|⌉ + 1` -/

lemma lomont_bound_le (N : Fin k → ℕ) [∀ j, NeZero (N j)] :
    1 - 1 / (Fintype.card (Grp N) : ℝ) ≤
      (1 - 1 / (2 : ℝ) ^ (logG N + 1)) * (1 - 1 / (2 : ℝ) ^ (logG N + 1)) := by
  have hG : (Fintype.card (Grp N) : ℝ) ≤ 2 ^ logG N := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
  have hGpos : (0 : ℝ) < Fintype.card (Grp N) := by exact_mod_cast Fintype.card_pos
  set u : ℝ := 1 / 2 ^ (logG N + 1)
  have hu0 : 0 ≤ u := by positivity
  have hu : 2 * u ≤ 1 / (Fintype.card (Grp N) : ℝ) := by
    have : 2 * u = 1 / 2 ^ logG N := by
      simp only [u, pow_succ]
      field_simp
    rw [this]
    exact one_div_le_one_div_of_le hGpos hG
  nlinarith [mul_nonneg hu0 hu0]

theorem lomontAlgorithm : LomontAlgorithm := by
  intro k N _ Y _ _ _
  refine ⟨?_, fun H f hf => (lomont_bound_le N).trans (hspAlg_bound _ _ hf)⟩
  rw [lomontAlg, hspAlg_queries]
  ring

/-! ## Theorem 3.13 -/

lemma queries_le_log (N : Fin k → ℕ) [∀ j, NeZero (N j)] (h2 : 2 ≤ Fintype.card (Grp N)) :
    ((2 * logG N + 1 : ℕ) : ℝ) ≤ 5 * Real.logb 2 (Fintype.card (Grp N)) := by
  have hn : (0 : ℝ) < Fintype.card (Grp N) := by exact_mod_cast (by omega : 0 < Fintype.card (Grp N))
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (Fintype.card (Grp N)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn, Real.rpow_one]
    exact_mod_cast h2
  have hpred := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < Fintype.card (Grp N))
  have hpos : 0 < logG N := Nat.clog_pos (by norm_num) (by omega)
  have hlt : ((logG N - 1 : ℕ) : ℝ) < Real.logb 2 (Fintype.card (Grp N)) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hn, Real.rpow_natCast]
    exact_mod_cast hpred
  have hcast : ((logG N - 1 : ℕ) : ℝ) = (logG N : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hcast] at hlt
  push_cast
  linarith

theorem theorem313 : Theorem313 := by
  refine ⟨5, fun k N _ Y _ _ _ => ⟨lomontAlg N Y, fun h2 => ?_, fun H f hf => ?_⟩⟩
  · rw [(lomontAlgorithm k N Y).1]
    exact queries_le_log N h2
  · exact (lomontAlgorithm k N Y).2 H f hf

/-! ## The statement -/

/-- **The item's main theorem**: Lomont Theorem 3.13 with Lomont's algorithm and every result its
proof uses. -/
theorem statement : Statement :=
  ⟨theorem313, lomontAlgorithm, algorithmBound, fourierSampling, theoremD1, lemmaD3, lemmaD4,
    system70, smithSampling, characterLaws, tensorQFT, theorem39, theorem310, theorem311, shiftLaw⟩

end

end QCertBench.ABHSP
