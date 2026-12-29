import QAlgLib.LIUQSVTSIM.Compile
import QAlgLib.LIUQSVTSIM.Poly

/-!
# LIUQSVTSIM: Lemma 3

* `exists_word`: the errors of imperfectly carried out instructions add up, for any alphabet and any
  error per letter. With error `η` for each query and none for the other gates the total is `Qη`.
* `lemma3`: for `t ≠ 0` the circuit `ampC`, relabeled so that the data come first, with the polynomials
  of `Poly` at error `δ²/24`. The block of `B` is within `δ²/12` of `e^{iAt}/2`, the block of `BRB†RB`
  within `δ²/2` of `e^{iAt}` (Theorem 28), and the full-output error is at most `√(2 · δ²/2) = δ`. For
  `t = 0` the empty circuit.
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix QAlgLib.CIRCUIT
open QAlgLib.BLOCKENC (IsBlockEncoding)
open QAlgLib.CTMODEL (ImplementsWithin implementsWithin_one implementsWithin_mul
  implementsWithin_place norm_le_one_of_unitary)
open QAlgLib.JACOBIANGER (R57)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a n m : ℕ}

theorem evolution_mem_unitaryGroup {A : Op n} (hA : A.IsHermitian) (t : ℝ) :
    evolution A t ∈ unitaryGroup (Qubits n) ℂ := by
  have h : (((t : ℂ) * Complex.I) • A)ᴴ = -(((t : ℂ) * Complex.I) • A) := by
    rw [conjTranspose_smul, hA.eq, ← neg_smul]
    congr 1
    simp
  have hc : Commute (-(((t : ℂ) * Complex.I) • A)) (((t : ℂ) * Complex.I) • A) :=
    (Commute.refl (((t : ℂ) * Complex.I) • A)).neg_left
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, evolution, ← Matrix.exp_conjTranspose, h,
    ← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]

theorem evolution_zero (A : Op n) : evolution A 0 = 1 := by
  rw [evolution, Complex.ofReal_zero, zero_mul, zero_smul, NormedSpace.exp_zero]

/-! ### Imperfect instructions -/

/-- **Errors add up.** Each instruction `i` of `S` is carried out by a unitary that implements its gate
to error `e i`, with `m'` further ancillas shared by all instructions. Then the product implements the
circuit's operator to the sum of these errors. -/
theorem exists_word {G : ℕ → Type} {I : ∀ k, G k → Op k}
    (hI : ∀ (k : ℕ) (g : G k), I k g ∈ unitaryGroup (Qubits k) ℂ) (e : ∀ k, G k → ℝ) {m' : ℕ}
    {S : Circuit G (n + m)} {Ws : List (Op (n + (m + m')))}
    (h : List.Forall₂ (fun (i : Instr G (n + m)) W => ∃ V : Op (i.arity + m'),
      W = embed (withExtra i.wires m') V ∧
        Implements V (I i.arity i.gate) (e i.arity i.gate)) S Ws) :
    ∃ X : Op ((n + m) + m'), Ws.reverse.prod = embed (assocW n m m') X ∧
      Implements X (Circuit.eval I S) (S.map fun i => e i.arity i.gate).sum := by
  induction h with
  | nil => exact ⟨1, (embed_one _).symm, one_mem _, implementsWithin_one (n + m) m'⟩
  | @cons i W S Ws hi _ ih =>
    obtain ⟨V, rfl, hV, hV'⟩ := hi
    obtain ⟨X, hX, hXu, hX'⟩ := ih
    refine ⟨X * embed (MCGATE.sumEmb i.wires (Function.Embedding.refl (Fin m'))) V, ?_,
      mul_mem hXu (embed_mem_unitaryGroup _ hV), ?_⟩
    · rw [List.reverse_cons, List.prod_append, List.prod_singleton, hX, embed_mul, ← AE.embed_trans]
      rfl
    · rw [Circuit.eval_cons, List.map_cons, List.sum_cons]
      exact implementsWithin_mul (norm_le_one_of_unitary hXu)
        (norm_le_one_of_unitary (embed_mem_unitaryGroup _ (hI _ _))) (implementsWithin_place _ _ hV') hX'

theorem sum_queries (η : ℝ) {N : ℕ} (S : Circuit (Sym a n) N) :
    (S.map fun i => if Sym.isQuery i.arity i.gate then η else 0).sum = queries S * η := by
  induction S with
  | nil => simp [queries, Circuit.count]
  | cons i S ih =>
    have hq : (queries (i :: S) : ℝ) = queries S + if Sym.isQuery i.arity i.gate then 1 else 0 := by
      unfold queries Circuit.count
      rw [List.countP_cons]
      push_cast
      rfl
    rw [List.map_cons, List.sum_cons, ih, hq]
    split_ifs <;> ring

/-- **The clause on imperfect queries**, for any circuit. -/
theorem implements_of_carriesOut {U : Op (a + n)} (hU : U ∈ unitaryGroup (Qubits (a + n)) ℂ)
    {S : Circuit (Sym a n) (n + m)} {V : Op n} {δ η : ℝ}
    (hS : Implements (Circuit.eval (Sym.mat U) S) V δ) {m' : ℕ} {Ws : List (Op (n + (m + m')))}
    (h : List.Forall₂ (CarriesOut U η) S Ws) : Implements Ws.reverse.prod V (δ + queries S * η) := by
  obtain ⟨X, hX, hXu, hX'⟩ := exists_word (mat_mem_unitaryGroup hU)
    (fun k g => if Sym.isQuery k g then η else 0) (h.imp fun i W hi => by
      obtain ⟨V, hW, hV⟩ := hi
      refine ⟨V, hW, ?_⟩
      show Implements V _ (if Sym.isQuery i.arity i.gate = true then η else 0)
      by_cases hq : Sym.isQuery i.arity i.gate = true
      · rw [ite_eq_left hq] at hV ⊢
        exact hV
      · rw [ite_eq_right hq] at hV ⊢
        rw [hV]
        exact ⟨CTMODEL.pad_mem_unitaryGroup _ (mat_mem_unitaryGroup hU _ _),
          implementsWithin_pad_self m' _⟩)
  rw [sum_queries] at hX'
  rw [hX, add_comm δ]
  exact ⟨embed_mem_unitaryGroup _ hXu, implementsWithin_regroup hX' hS.2⟩

/-! ### The circuit for `t ≠ 0` -/

/-- The circuit's wires with the system first: `c`, `b` and the ancillas of `U` follow it, then the
work qubits. -/
def relabel (a n : ℕ) :
    Fin ((1 + (1 + (a + n))) + (1 + (a + 1))) ↪ Fin (n + ((a + 2) + (1 + (a + 1)))) where
  toFun i := ⟨if (i : ℕ) < a + 2 then n + i else if (i : ℕ) < a + 2 + n then i - (a + 2) else i, by
    have := i.isLt
    split_ifs <;> omega⟩
  inj' i j h := by
    have h' := congrArg Fin.val h
    simp only at h'
    refine Fin.ext ?_
    split_ifs at h' <;> omega

theorem relabel_val (i : Fin ((1 + (1 + (a + n))) + (1 + (a + 1)))) : (relabel a n i : ℕ) =
    if (i : ℕ) < a + 2 then n + i else if (i : ℕ) < a + 2 + n then i - (a + 2) else i :=
  rfl

theorem sysW_relabel (a n : ℕ) : ((sysW a n).trans (Fin.castAddEmb (1 + (a + 1)))).trans (relabel a n) =
    Fin.castAddEmb ((a + 2) + (1 + (a + 1))) := by
  ext i
  have hi := i.isLt
  have h1 : (((sysW a n).trans (Fin.castAddEmb (1 + (a + 1)))) i : ℕ) = 1 + (1 + (a + i)) := rfl
  show (relabel a n (((sysW a n).trans (Fin.castAddEmb (1 + (a + 1)))) i) : ℕ) = i
  rw [relabel_val, h1]
  split_ifs <;> omega

/-- **The circuit for `t ≠ 0`**: `N = 2k + 1` steps with `k = max(R, 1)`, where `R` is the truncation
index of Lemma 57 for the time `αt` and the error `δ²/24`. -/
theorem exists_circuit (a n : ℕ) {α t δ : ℝ} (hα : 0 < α) (ht : t ≠ 0) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃ (φN : ℝ) (L : List (ℝ × ℝ)), L.length = 2 * max (R57 (α * t) (δ ^ 2 / 24)) 1 ∧
      ∀ (A : Op n) (U : Op (a + n)), A.IsHermitian → IsBlockEncoding α a 0 A U →
        Implements (Circuit.eval (Sym.mat U) (Circuit.mapWires (relabel a n) (ampC a n φN L)))
          (evolution A t) δ := by
  have hε : 0 < δ ^ 2 / 24 := by positivity
  have hδ2 : δ ^ 2 < 1 / 4 := by nlinarith
  have he : δ ^ 2 / 24 < 1 / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  obtain ⟨Pc, Ps, hcd, hsd, hce, hso, hb⟩ := exists_polys (mul_ne_zero hα.ne' ht) hε he
  have hR := le_max_left (R57 (α * t) (δ ^ 2 / 24)) 1
  obtain ⟨φN, L, hL, hblock⟩ := exists_base a n (le_max_right (R57 (α * t) (δ ^ 2 / 24)) 1)
    (hcd.trans (by omega)) (hsd.trans (by omega)) hce hso (fun x hx => (hb x hx).1)
    (fun x hx => (hb x hx).2.1)
  refine ⟨φN, L, hL, fun A U hA hU => ⟨Circuit.eval_mem_unitaryGroup _ (mat_mem_unitaryGroup hU.1) _, ?_⟩⟩
  have hAα : ‖A‖ ≤ α := by
    have := BLOCKENC.statement.1 n a α 0 A U hU
    rwa [add_zero] at this
  -- the block of `B` is within `δ²/12` of `e^{iAt}/2`
  have h2 : ‖(1 / 2 : ℂ) • evolution A t -
      (Jd (sysW a n))ᴴ * baseOp U φN L * Jd (sysW a n)‖ ≤ δ ^ 2 / 12 := by
    rw [hblock α A U hU hA, ← smul_sub, norm_smul]
    have h3 := norm_evolution_sub_le (t := t) hα hA hAα fun x hx => (hb x hx).2.2
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h4]
    linarith
  have h5 := norm_amp_output_le (baseOp_mem_unitaryGroup hU.1 φN L) (evolution_mem_unitaryGroup hA t)
    (by linarith) h2
  rw [show 2 * (6 * (δ ^ 2 / 12)) = δ ^ 2 by ring, Real.sqrt_sq h0.le] at h5
  rw [AE.eval_mapWires]
  exact implementsWithin_relabel (relabel a n) (sysW a n) (sysW_relabel a n)
    ((MCGATE.cleanImpl_iff_J _ _ _).1 (cleanImpl_ampC hU.1 φN L)) h5

/-! ### Lemma 3 -/

/-- **Liu26 Lemma 3**, with the constant `40`. -/
theorem lemma3 : Lemma3 := by
  refine ⟨40, fun a n α t δ hα h0 h1 => ?_⟩
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div h0).mpr (by linarith))
  by_cases ht : t = 0
  · -- `t = 0`: the empty circuit
    subst ht
    have hq : queries ([] : Circuit (Sym a n) (n + 0)) = 0 := rfl
    have hS : ∀ (A : Op n) (U : Op (a + n)),
        Implements (Circuit.eval (Sym.mat U) ([] : Circuit (Sym a n) (n + 0))) (evolution A 0) δ := by
      intro A U
      rw [Circuit.eval_nil, evolution_zero]
      exact ⟨one_mem _, CTMODEL.implementsWithin_mono (implementsWithin_one n 0) h0.le⟩
    refine ⟨0, [], ?_, fun θ hθ hθ0 => ?_, ?_, ?_, ?_, fun A U hA hU => ⟨hS A U, fun m' η Ws h =>
      implements_of_carriesOut hU.1 (hS A U) h⟩⟩
    · rw [hq, abs_zero, mul_zero, zero_add, Nat.cast_zero]
      positivity
    · rw [hθ, abs_zero, mul_zero, zero_div] at hθ0
      exact absurd hθ0 (lt_irrefl _)
    · rw [hq]
      simp [cliffordToffoli, Circuit.count]
    · rw [hq]
      simp [rotations, Circuit.count]
    · rw [Nat.cast_zero]
      positivity
  · obtain ⟨φN, L, hL, hS⟩ := exists_circuit a n hα ht h0 h1
    obtain ⟨c1, c2, c3⟩ := counts_ampC a n φN L
    have hmap : ∀ p : ∀ k, Sym a n k → Bool,
        Circuit.count p (Circuit.mapWires (relabel a n) (ampC a n φN L)) =
          Circuit.count p (ampC a n φN L) := fun p => AE.count_mapWires p _ _
    have hQ : queries (Circuit.mapWires (relabel a n) (ampC a n φN L)) = 3 * (L.length + 1) :=
      (hmap _).trans c1
    have hC : cliffordToffoli (Circuit.mapWires (relabel a n) (ampC a n φN L)) ≤
        24 * a * (L.length + 1) + 12 * (L.length + 1) + 16 * a + 51 := (hmap _).trans_le c2
    have hr : rotations (Circuit.mapWires (relabel a n) (ampC a n φN L)) = 6 * (L.length + 1) + 2 :=
      (hmap _).trans c3
    have hN : 3 ≤ L.length + 1 := by
      have := le_max_right (R57 (α * t) (δ ^ 2 / 24)) 1
      omega
    obtain ⟨q1, q2⟩ := queries_le (mul_ne_zero hα.ne' ht) h0 h1
    rw [← hL, ← hQ, abs_mul, abs_of_pos hα] at q1 q2
    refine ⟨(a + 2) + (1 + (a + 1)), Circuit.mapWires (relabel a n) (ampC a n φN L), q1,
      fun θ hθ _ hθ1 => ?_, ?_, ?_, ?_, fun A U hA hU => ⟨hS A U hA hU, fun m' η Ws h =>
      implements_of_carriesOut hU.1 (hS A U hA hU) h⟩⟩
    · rw [mul_assoc] at hθ
      rw [hθ] at hθ1 ⊢
      exact q2 hθ1
    · rw [hQ]
      have h2 : 24 * a * (L.length + 1) + 12 * (L.length + 1) + 16 * a + 51 ≤
          40 * ((a + 1) * (3 * (L.length + 1))) := by
        have e1 : 24 * a * (L.length + 1) = 24 * (a * (L.length + 1)) := by ring
        have e2 : 40 * ((a + 1) * (3 * (L.length + 1))) =
            120 * (a * (L.length + 1)) + 120 * (L.length + 1) := by ring
        have e3 : a * 1 ≤ a * (L.length + 1) := Nat.mul_le_mul_left a (by omega)
        rw [e1, e2]
        omega
      exact_mod_cast hC.trans h2
    · rw [hQ, hr]
      exact_mod_cast (by omega : 6 * (L.length + 1) + 2 ≤ 40 * (3 * (L.length + 1)))
    · exact_mod_cast (by omega : (a + 2) + (1 + (a + 1)) ≤ 40 * (a + 1))

/-- **The statement of item `LIUQSVTSIM`.** -/
theorem statement : Statement :=
  lemma3

end

end QAlgLib.LIUQSVTSIM
