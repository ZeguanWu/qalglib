import QAlgLib.TANPROD.Factor
import QAlgLib.TANPROD.Word
import QAlgLib.TANPROD.Count
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# TANPROD: Tan's Lemma 4.1 (main theorem)

Tan25 (arXiv:2509.25702v1) Lemma 4.1, proof on pp. 7–9.

* **The error** (p. 7). `norm_mcOne_le`: `‖U_i − Ũ_i‖ ≤ max_x ‖R_{i,x} − R̃_{i,x}‖`, since both are block
  diagonal. `norm_prod_sub_le`: errors add (Lemma 2.1, item `CTMODEL`'s `Composition` without ancillas).
* **The circuit** (pp. 8–9). `hasExactImpl_factor`: step 3 for one `i` as an exact implementation of
  an operator `factorOp` on `x` and the register `|A⟩`. `hasExactImpl_lookup`: the lookup `U_g` of step 2,
  which reads the last `n − k` qubits. `exists_circuit`: `U_g`, the factors `i = m, …, 1`, and `U_g` once
  more, which clears `|A⟩` (the printed proof leaves it occupied; `items/TANPROD/ITEM.md`, R3).
* **The count** (p. 9) and the main theorem. `tanLemma41`, `statement`.
-/

namespace QAlgLib.TANPROD

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

/-! ## The error -/

/-- `V ↦ ∑_x |x⟩⟨x| ⊗ [V_x]_t` as a `⋆`-homomorphism. -/
def mcOneHom {n : ℕ} (t : Fin n) :
    (({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) →⋆ₐ[ℂ] Op n where
  toFun := mcOne t
  map_one' := mcOne_one t
  map_mul' V W := (mcOne_mul t V W).symm
  map_zero' := by
    ext x y
    simp [mcOne]
  map_add' V W := by
    ext x y
    simp only [mcOne, of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [← mcOne_one t]
    ext x y
    simp only [mcOne, of_apply, Matrix.smul_apply, Pi.smul_apply]
    split_ifs <;> simp
  map_star' V := mcOne_star t V

/-- **A block-diagonal operator has the norm of its blocks.** -/
lemma norm_mcOne_le {n : ℕ} (t : Fin n)
    (V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, ‖V x‖ ≤ δ) : ‖mcOne t V‖ ≤ δ :=
  (NonUnitalStarAlgHom.norm_apply_le (mcOneHom t) V).trans ((pi_norm_le_iff_of_nonneg hδ).2 h)

lemma mcOne_sub {n : ℕ} (t : Fin n)
    (V W : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    mcOne t V - mcOne t W = mcOne t (V - W) :=
  (map_sub (mcOneHom t) V W).symm

/-- **Errors add** (Tan25 Lemma 2.1, without ancillas). -/
lemma norm_prod_sub_le {n m : ℕ} {U Ut : Fin m → Op n} {δ : ℝ}
    (hU : ∀ i, U i ∈ unitaryGroup (Qubits n) ℂ) (hUt : ∀ i, Ut i ∈ unitaryGroup (Qubits n) ℂ)
    (h : ∀ i, ‖U i - Ut i‖ ≤ δ) : ‖(List.ofFn U).prod - (List.ofFn Ut).prod‖ ≤ m * δ := by
  have h1 : ∀ i, ImplementsWithin (m := 0) (Ut i) (U i) δ := fun i => by
    rw [implementsWithin_iff_norm, J_zero]
    have e : (Ut i : Op (n + 0)) * (1 : Op n) - (1 : Op n) * U i = Ut i - U i := by
      rw [Matrix.mul_one, Matrix.one_mul]
    rw [e, norm_sub_rev]
    exact h i
  have h2 := (composition_claim n m 0 (fun _ => 0) (fun _ => le_rfl) Ut U (fun _ => δ) hUt hU h1).2
  have hpad : ∀ (hle : n + 0 ≤ n + 0) (V : Op (n + 0)), pad hle V = V := fun hle V => by
    have e : Fin.castLEEmb hle = Function.Embedding.refl (Fin (n + 0)) := by
      ext i
      rfl
    rw [pad, e, embed_refl]
  simp only [hpad] at h2
  rw [implementsWithin_iff_norm, J_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  have e : ((List.ofFn Ut).prod : Op (n + 0)) * (1 : Op n) - (1 : Op n) * (List.ofFn U).prod =
      (List.ofFn Ut).prod - (List.ofFn U).prod := by
    rw [Matrix.mul_one, Matrix.one_mul]
  rw [norm_sub_rev, ← e]
  exact h2

/-! ## Exact implementations -/

/-- An operator with an exact implementation is unitary. -/
lemma mem_unitaryGroup_of_hasExactImpl {n ℓ M : ℕ} {U : Op n} (h : HasExactImpl U ℓ M) :
    U ∈ unitaryGroup (Qubits n) ℂ := by
  obtain ⟨C, -, hC⟩ := h
  have hJ : progOp C * J n M = J n M * U := (MCGATE.cleanImpl_iff_J ctMat C U).1 hC
  have hCu : (progOp C)ᴴ * progOp C = 1 := mem_unitaryGroup_iff'.1 (progOp_mem_unitaryGroup C)
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  calc Uᴴ * U = Uᴴ * ((J n M)ᴴ * J n M) * U := by rw [J_conj_mul_J, Matrix.mul_one]
    _ = (J n M * U)ᴴ * (J n M * U) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (progOp C * J n M)ᴴ * (progOp C * J n M) := by rw [hJ]
    _ = (J n M)ᴴ * ((progOp C)ᴴ * progOp C) * J n M := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hCu, Matrix.mul_one, J_conj_mul_J]

/-- `V(|x⟩|0^r⟩) = (U|x⟩)|0^r⟩` for every `x` gives `V J = J U`. -/
lemma mul_J_of_ket {n r : ℕ} {V : Op (n + r)} {U : Op n}
    (h : ∀ x : Qubits n, act V (ket (Fin.append x 0)) = tensor (act U (ket x)) (ket 0)) :
    V * J n r = J n r * U := by
  ext z x
  rw [MCGATE.mul_J_apply, MCGATE.J_mul_apply]
  have hz := congrArg (fun φ : State (n + r) => φ z) (h x)
  simp only [act_ket, tensor_apply, ket_apply] at hz
  rw [hz]
  by_cases hw : ∀ j, z (Fin.natAdd n j) = 0
  · rw [ite_eq_left (show (fun j => z (Fin.natAdd n j)) = 0 from funext hw), ite_eq_left hw, mul_one]
    rfl
  · rw [ite_eq_right (show ¬((fun j => z (Fin.natAdd n j)) = 0) from fun h => hw (congrFun h)),
      ite_eq_right hw, mul_zero]

/-! ## Step 3 on `x` and the register `|A⟩` -/

section Factor

variable {k s r L : ℕ}

/-- The wires of step 3: the first `k` qubits, the bits `A` of the register `|A⟩`, the ancillas. -/
def facWires (k s r L : ℕ) (A : (Fin L × Fin 2) × Finset (Fin k) → Fin r) :
    FactorWires k L → Fin (((k + s) + r) + Fintype.card (FactorAnc k L)) :=
  Sum.elim (fun p => Fin.castAdd _ (Fin.castAdd r (Fin.castAdd s p)))
    (Sum.elim (fun i => Fin.castAdd _ (Fin.natAdd (k + s) (A i)))
      (fun a => Fin.natAdd ((k + s) + r) (Fintype.equivFin (FactorAnc k L) a)))

lemma facWires_injective {A : (Fin L × Fin 2) × Finset (Fin k) → Fin r}
    (hA : Function.Injective A) : Function.Injective (facWires k s r L A) := by
  rintro (i | i | i) (j | j | j) h <;>
    simp only [facWires, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd] at h
  · rw [Fin.ext h]
  · omega
  · omega
  · omega
  · rw [hA (Fin.ext (show (A i).val = (A j).val by omega))]
  · omega
  · omega
  · omega
  · have e : i = j := (Fintype.equivFin (FactorAnc k L)).injective (Fin.ext (by omega))
    rw [e]

/-- **The operator of step 3 for one `i`**: the alternating word with the bits
`f_j = ∑_{S ∌ q} (∏_{p ∈ S} x_p) A_{j,S}` acts on the target qubit `q`. -/
def factorOp (s : ℕ) (A : (Fin L × Fin 2) × Finset (Fin k) → Fin r) (q : Fin k) : Op ((k + s) + r) :=
  EXACTUNIV.fib (Fin.castAdd r (Fin.castAdd s q)) fun z => altWord L fun j =>
    ∑ S ∈ (Finset.univ.erase q).powerset, (∏ p ∈ S, z (Fin.castAdd r (Fin.castAdd s p))) *
      z (Fin.natAdd (k + s) (A (j, S)))

/-- **`factorOp` on `|x⟩|y⟩`**, `y` the content of the register `|A⟩`. -/
lemma act_factorOp_ket (A : (Fin L × Fin 2) × Finset (Fin k) → Fin r) (q : Fin k)
    (x : Qubits (k + s)) (y : Qubits r) :
    act (factorOp s A q) (ket (Fin.append x y)) =
      ∑ b, altWord L (fun j => ∑ S ∈ (Finset.univ.erase q).powerset,
        (∏ p ∈ S, x (Fin.castAdd s p)) * y (A (j, S))) b (x (Fin.castAdd s q)) •
          ket (Fin.append (Function.update x (Fin.castAdd s q) b) y) := by
  have e : (fun j : Fin L × Fin 2 => ∑ S ∈ (Finset.univ.erase q).powerset,
      (∏ p ∈ S, Function.update (Fin.append x y) (Fin.castAdd r (Fin.castAdd s q)) 0
        (Fin.castAdd r (Fin.castAdd s p))) *
        Function.update (Fin.append x y) (Fin.castAdd r (Fin.castAdd s q)) 0
          (Fin.natAdd (k + s) (A (j, S)))) = fun j =>
      ∑ S ∈ (Finset.univ.erase q).powerset,
        (∏ p ∈ S, x (Fin.castAdd s p)) * y (A (j, S)) := by
    funext j
    refine Finset.sum_congr rfl fun S hS => ?_
    have hq : q ∉ S := fun h => Finset.notMem_erase q _ (Finset.mem_powerset.1 hS h)
    rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm, Fin.append_right]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Function.update_of_ne fun h => hq (by
      rw [← Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)]
      exact hp), Fin.append_left]
  rw [factorOp, act_fib_ket, e, Fin.append_left]
  exact Finset.sum_congr rfl fun b _ => by rw [append_update_left]

/-- **Step 3 for one `i`**, with at most `59 L 2^k` T gates and `2^k + 2L + 1` ancillas. -/
theorem hasExactImpl_factor (hL : 1 ≤ L) {A : (Fin L × Fin 2) × Finset (Fin k) → Fin r}
    (hA : Function.Injective A) (q : Fin k) :
    ∃ ℓ ≤ 59 * (L * 2 ^ k), HasExactImpl (factorOp s A q) ℓ (2 ^ k + (L * 2 + 1)) := by
  obtain ⟨C, hC, hR⟩ := exists_factor hL q (facWires k s r L A) (facWires_injective hA)
  have hcard : Fintype.card (FactorAnc k L) = 2 ^ k + (L * 2 + 1) := by simp
  refine ⟨tCount C, hC, ?_⟩
  rw [← hcard]
  refine ⟨C, rfl, exactImpl_of_rot fun z => ?_⟩
  have h := hR (Fin.append z 0) fun a => by
    show Fin.append z (0 : Qubits _) (Fin.natAdd _ _) = 0
    rw [Fin.append_right]
    rfl
  have e : (fun j : Fin L × Fin 2 => ∑ S ∈ (Finset.univ.erase q).powerset,
      (∏ p ∈ S, Fin.append z (0 : Qubits (Fintype.card (FactorAnc k L)))
        (facWires k s r L A (.inl p))) *
        Fin.append z (0 : Qubits (Fintype.card (FactorAnc k L)))
          (facWires k s r L A (.inr (.inl (j, S))))) = fun j =>
      ∑ S ∈ (Finset.univ.erase q).powerset,
        (∏ p ∈ S, Function.update z (Fin.castAdd r (Fin.castAdd s q)) 0
          (Fin.castAdd r (Fin.castAdd s p))) *
          Function.update z (Fin.castAdd r (Fin.castAdd s q)) 0 (Fin.natAdd (k + s) (A (j, S))) := by
    funext j
    refine Finset.sum_congr rfl fun S hS => ?_
    have hq : q ∉ S := fun h => Finset.notMem_erase q _ (Finset.mem_powerset.1 hS h)
    rw [Function.update_of_ne (castAdd_ne_natAdd _ _).symm]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [Function.update_of_ne fun h => hq (by
        rw [← Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)]
        exact hp)]
      exact Fin.append_left _ _ _
    · exact Fin.append_left _ _ _
  rw [e] at h
  exact h

end Factor

/-! ## The lookup of step 2 -/

/-- **`U_g` reads only the last `s` of the `k + s` qubits**, so its count is that of `g`. -/
theorem hasExactImpl_lookup {k s r ℓ M : ℕ} {g : Qubits s → Qubits r}
    (h : HasExactImpl (boolOracle g) ℓ M) :
    HasExactImpl (boolOracle fun x : Qubits (k + s) => g fun i => x (Fin.natAdd k i)) ℓ M := by
  set e : Fin (s + r) ↪ Fin ((k + s) + r) :=
    MCGATE.sumEmb (Fin.natAddEmb k) (Function.Embedding.refl (Fin r)) with he
  have e1 : ∀ i : Fin s, e (Fin.castAdd r i) = Fin.castAdd r (Fin.natAdd k i) := fun i => by
    rw [he, MCGATE.sumEmb_castAdd]
    rfl
  have e2 : ∀ j : Fin r, e (Fin.natAdd s j) = Fin.natAdd (k + s) j := fun j => by
    rw [he, MCGATE.sumEmb_natAdd]
    rfl
  have key : embed e (boolOracle g) =
      boolOracle fun x : Qubits (k + s) => g fun i => x (Fin.natAdd k i) := by
    ext x y
    rw [embed_apply]
    simp only [boolOracle, of_apply]
    -- the bits of `y ∘ e`
    have hg : (fun i => (y ∘ e) (Fin.castAdd r i)) =
        fun i => y (Fin.castAdd r (Fin.natAdd k i)) := funext fun i => by
      rw [Function.comp_apply, e1]
    have hiff : x = oracleMap (fun x : Qubits (k + s) => g fun i => x (Fin.natAdd k i)) y ↔
        Agree e x y ∧ x ∘ e = oracleMap g (y ∘ e) := by
      constructor
      · rintro rfl
        refine ⟨fun u hu => ?_, funext fun u => ?_⟩
        · revert hu
          refine Fin.addCases (fun v _ => ?_) (fun j hj => absurd (e2 j) (hj _)) u
          rw [oracleMap, Fin.append_left]
        · refine Fin.addCases (fun i => ?_) (fun j => ?_) u
          · rw [Function.comp_apply, e1, oracleMap, oracleMap, Fin.append_left, Fin.append_left,
              Function.comp_apply, e1]
          · rw [Function.comp_apply, e2, oracleMap, oracleMap, Fin.append_right, Fin.append_right,
              Pi.add_apply, Pi.add_apply, Function.comp_apply, e2, hg]
      · rintro ⟨hA, hx⟩
        funext u
        refine Fin.addCases (fun v => ?_) (fun j => ?_) u
        · rw [oracleMap, Fin.append_left]
          refine Fin.addCases (fun p => ?_) (fun i => ?_) v
          · refine hA _ fun u => ?_
            refine Fin.addCases (fun i => ?_) (fun j => ?_) u
            · rw [e1]
              exact fun h => castAdd_ne_natAdd p i (Fin.castAdd_injective _ _ h).symm
            · rw [e2]
              exact (castAdd_ne_natAdd _ _).symm
          · have := congrFun hx (Fin.castAdd r i)
            rwa [Function.comp_apply, e1, oracleMap, Fin.append_left, Function.comp_apply, e1] at this
        · have := congrFun hx (Fin.natAdd s j)
          rw [Function.comp_apply, e2, oracleMap, Fin.append_right, Pi.add_apply,
            Function.comp_apply, e2, hg] at this
          rw [this, oracleMap, Fin.append_right, Pi.add_apply]
    by_cases hA : Agree e x y
    · rw [ite_eq_left hA]
      by_cases hx : x ∘ e = oracleMap g (y ∘ e)
      · rw [ite_eq_left hx, ite_eq_left (hiff.2 ⟨hA, hx⟩)]
      · rw [ite_eq_right hx, ite_eq_right fun h => hx (hiff.1 h).2]
    · rw [ite_eq_right hA, ite_eq_right fun h => hA (hiff.1 h).1]
  rw [← key]
  exact (relabel_claim.2.2 (s + r) ((k + s) + r) M M e (boolOracle g) 0 ℓ le_rfl).2 h

/-! ## The circuit -/

/-- The outputs `(i, j, b)` of the lookup (Eq. (7)); `b` is the set of variables of its monomial. -/
abbrev Outputs (m L k : ℕ) : Type := Fin m × (Fin L × Fin 2) × Finset (Fin k)

/-- **The circuit of Lemma 4.1** (pp. 8–9). Let `R̃_{i,x}` be the alternating word with the bits `u_i(x)`
and let `g` be the table of Eq. (7), with `r` outputs numbered by `E`. If `U_g` has an exact
implementation with `ℓ₁` T gates and `M₁` ancillas, then `Ũ_1 ⋯ Ũ_m`, `Ũ_i = ∑_x |x⟩⟨x| ⊗ [R̃_{i,x}]_{q_i}`,
has one with at most `2ℓ₁ + m · 59 L 2^k` T gates and `r + max(M₁, 2^k + 2L + 1)` ancillas. -/
theorem exists_circuit {k s m L r : ℕ} (hL : 1 ≤ L) (q : Fin m → Fin k)
    (u : ∀ i : Fin m, ({j : Fin (k + s) // j ≠ Fin.castAdd s (q i)} → Fin 2) → Fin L × Fin 2 → Fin 2)
    (E : Outputs m L k ≃ Fin r) :
    ∃ g : Qubits s → Qubits r, ∀ ℓ₁ M₁ : ℕ, HasExactImpl (boolOracle g) ℓ₁ M₁ →
      ∃ ℓ ≤ 2 * ℓ₁ + m * (59 * (L * 2 ^ k)),
        HasExactImpl (List.ofFn fun i => mcOne (Fin.castAdd s (q i)) fun x => altWord L (u i x)).prod
          ℓ (r + max M₁ (2 ^ k + (L * 2 + 1))) := by
  -- Eq. (6): the coefficients `g_{i,j,b}(x_{k+1}, …, x_n)`
  have h6 : ∀ (i : Fin m) (j : Fin L × Fin 2) (v : Qubits s), ∃ c : Finset (Fin k) → Fin 2,
      ∀ x : Qubits k, u i (fun l => Fin.append x v l.1) j =
        ∑ S ∈ (Finset.univ.erase (q i)).powerset, (∏ p ∈ S, x p) * c S := fun i j v =>
    exists_coeff (Finset.univ.erase (q i)) (fun x => u i (fun l => Fin.append x v l.1) j)
      fun x x' hx => by
        have e : (fun l : {j : Fin (k + s) // j ≠ Fin.castAdd s (q i)} => Fin.append x v l.1) =
            fun l => Fin.append x' v l.1 := by
          funext l
          obtain ⟨l, hl⟩ := l
          revert hl
          refine Fin.addCases (fun p hp => ?_) (fun a _ => ?_) l
          · show Fin.append x v (Fin.castAdd s p) = Fin.append x' v (Fin.castAdd s p)
            rw [Fin.append_left, Fin.append_left]
            exact hx p (Finset.mem_erase.2 ⟨fun h => hp (by rw [h]), Finset.mem_univ p⟩)
          · show Fin.append x v (Fin.natAdd k a) = Fin.append x' v (Fin.natAdd k a)
            rw [Fin.append_right, Fin.append_right]
        show u i _ j = u i _ j
        rw [e]
  choose c hc using h6
  -- Eq. (7): all of them together
  let g : Qubits s → Qubits r := fun v a =>
    c (E.symm a).1 (E.symm a).2.1 v (E.symm a).2.2
  refine ⟨g, fun ℓ₁ M₁ hg => ?_⟩
  let g' : Qubits (k + s) → Qubits r := fun x => g fun i => x (Fin.natAdd k i)
  let O : Op ((k + s) + r) := boolOracle g'
  let Wf : Fin m → Op ((k + s) + r) := fun i => factorOp s (fun a => E (i, a)) (q i)
  let Ut : Fin m → Op (k + s) := fun i => mcOne (Fin.castAdd s (q i)) fun x => altWord L (u i x)
  have hO : HasExactImpl O ℓ₁ M₁ := hasExactImpl_lookup hg
  have hOO : O * O = 1 := AA.op_ext fun z => by
    rw [AA.act_mul_apply, act_boolOracle_ket', act_boolOracle_ket', oracleMap_oracleMap, act_one]
    rfl
  -- one factor between two lookups: `U_g W_i U_g (|x⟩|0^r⟩) = (Ũ_i |x⟩)|0^r⟩`
  have hone : ∀ i, O * (Wf i * O) * J (k + s) r = J (k + s) r * Ut i := fun i => by
    refine mul_J_of_ket fun x => ?_
    have hg' : ∀ b, g' (Function.update x (Fin.castAdd s (q i)) b) = g' x := fun b => by
      show g _ = g _
      congr 1
      funext a
      exact Function.update_of_ne (castAdd_ne_natAdd _ _).symm _ _
    -- the bits of the word are right (Eq. (6))
    have hbits : (fun j : Fin L × Fin 2 => ∑ S ∈ (Finset.univ.erase (q i)).powerset,
        (∏ p ∈ S, x (Fin.castAdd s p)) * g' x (E (i, j, S))) = u i fun l => x l.1 := by
      funext j
      have hx : x = Fin.append (fun p => x (Fin.castAdd s p)) (fun a => x (Fin.natAdd k a)) :=
        Fin.append_castAdd_natAdd.symm
      have h := hc i j (fun a => x (Fin.natAdd k a)) fun p => x (Fin.castAdd s p)
      rw [← hx] at h
      rw [h]
      refine Finset.sum_congr rfl fun S _ => congrArg _ ?_
      show c (E.symm (E (i, j, S))).1 (E.symm (E (i, j, S))).2.1 _ (E.symm (E (i, j, S))).2.2 = _
      rw [Equiv.symm_apply_apply]
    rw [AA.act_mul_apply, AA.act_mul_apply, act_boolOracle_ket, zero_add, act_factorOp_ket, hbits,
      map_sum, act_mcOne_ket, tensor_sum_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, act_boolOracle_ket, hg', qubits_add_self, tensor_ket]
  -- all factors between the two lookups
  have hK : ∀ i, Wf i * (O * J (k + s) r) = O * J (k + s) r * Ut i := fun i => by
    have h := congrArg (fun X : Matrix (Qubits ((k + s) + r)) (Qubits (k + s)) ℂ => O * X) (hone i)
    simp only [← Matrix.mul_assoc] at h ⊢
    rwa [hOO, Matrix.one_mul] at h
  have hlist : ∀ l : List (Fin m), (l.map Wf).prod * (O * J (k + s) r) =
      O * J (k + s) r * (l.map Ut).prod := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, Matrix.one_mul,
        Matrix.mul_one]
    | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hK, Matrix.mul_assoc]
  set P : Op ((k + s) + r) := (List.ofFn Wf).prod with hP
  set V : Op ((k + s) + r) := O * (P * O) with hV
  have hVJ : V * J (k + s) r = J (k + s) r * (List.ofFn Ut).prod := by
    have h := hlist (List.finRange m)
    rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, ← hP] at h
    rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hOO,
      Matrix.one_mul]
  -- the programs
  set M₂ : ℕ := 2 ^ k + (L * 2 + 1) with hM₂
  choose ℓw hℓw hWE using fun i => hasExactImpl_factor (s := s) hL
    (A := fun a => E (i, a))
    (fun a a' (h : E (i, a) = E (i, a')) => (Prod.ext_iff.1 (E.injective h)).2) (q i)
  have hPE : HasExactImpl P (∑ i, ℓw i) M₂ :=
    programComposition_exact _ M₂ m (fun _ => M₂) ℓw Wf (fun _ => le_rfl) hWE
  have hVE : HasExactImpl V (ℓ₁ + ((∑ i, ℓw i) + ℓ₁)) (max M₁ M₂) := by
    have h3 := programComposition_exact _ (max M₁ M₂) 3 ![M₁, M₂, M₁] ![ℓ₁, ∑ i, ℓw i, ℓ₁]
      ![O, P, O] (by intro i; fin_cases i <;> simp) (by
        intro i
        fin_cases i
        · exact hO
        · exact hPE
        · exact hO)
    simpa [List.ofFn_succ, Fin.sum_univ_succ, hV] using h3
  have hVi : ImplementsWithin V (List.ofFn Ut).prod 0 := by
    rw [implementsWithin_iff_norm, hVJ, sub_self, norm_zero]
  obtain ⟨C, hC, hCi⟩ := (ancillaCount_claim _ (List.ofFn Ut).prod 0 _ (r + max M₁ M₂)).2
    ⟨r, max M₁ M₂, rfl, V, mem_unitaryGroup_of_hasExactImpl hVE, hVi, hVE⟩
  refine ⟨ℓ₁ + ((∑ i, ℓw i) + ℓ₁), ?_, C, hC, (exactIsZeroError_claim _ _ C _).2 hCi⟩
  have hsum : ∑ i, ℓw i ≤ m * (59 * (L * 2 ^ k)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hℓw i).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-! ## The main theorem -/

/-- **Tan25 Lemma 4.1** (the claim `TanLemma41`), from the flagged Lemma 2.4. -/
theorem tanLemma41 (hCT : FLAGGED.SingleQubitCliffordTApprox) : TanLemma41 := by
  obtain ⟨a, ha, hword⟩ := exists_approx hCT
  obtain ⟨c, hc, hlook⟩ := lookup_le
  refine ⟨4 * a * (c + 15), fun n m k hm hk hkn h hh R hR ε hε hεm => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, n = k + s := ⟨n - k, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin m → Fin k, h = fun i => Fin.castAdd s (q i) :=
    ⟨fun i => ⟨h i, hh i⟩, funext fun i => Fin.ext rfl⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- the words `R̃_{i,x}`
  obtain ⟨L, hL1, hLa, hL⟩ := hword m ε hm hε hεm
  choose u hu hun using fun i x => hL (R i x) (hR i x)
  -- the circuit
  obtain ⟨r, hr⟩ : ∃ r, r = m * (L * 2 * 2 ^ k) := ⟨_, rfl⟩
  have hcard : Fintype.card (Outputs m L k) = r := by
    rw [hr]
    simp
  obtain ⟨g, hg⟩ := exists_circuit hL1 q u (Fintype.equivFinOfCardEq hcard)
  have hLk : L * 2 * 2 ^ k ≤ r := by
    rw [hr]
    exact Nat.le_mul_of_pos_left _ hm
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : 2 ^ k ≤ L * 2 ^ k := Nat.le_mul_of_pos_left _ hL1
  have h2 : L ≤ L * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : L * 2 * 2 ^ k = 2 * (L * 2 ^ k) := by ring
  obtain ⟨ℓ₁, M₁, hℓ₁, hM₁, hE₁⟩ := hlook s r (by omega) g
  obtain ⟨ℓ, hℓ, hE⟩ := hg ℓ₁ M₁ hE₁
  refine ⟨_, mem_unitaryGroup_of_hasExactImpl hE, ?_, ℓ, _, hE, ?_, ?_⟩
  · -- the error
    have hδ : 0 ≤ ε / m := (div_pos hε hm0).le
    have h := norm_prod_sub_le (U := fun i => mcOne (Fin.castAdd s (q i)) (R i))
      (Ut := fun i => mcOne (Fin.castAdd s (q i)) fun x => altWord L (u i x))
      (fun i => mcOne_mem_unitaryGroup _ fun x => (mem_specialUnitaryGroup_iff.1 (hR i x)).1)
      (fun i => mcOne_mem_unitaryGroup _ fun x => hu i x)
      (fun i => by
        rw [mcOne_sub]
        exact norm_mcOne_le _ _ hδ fun x => hun i x)
    have e : (m : ℝ) * (ε / m) = ε := by field_simp
    rwa [e] at h
  all_goals
    have hl : 0 ≤ Real.logb 2 (2 * m / ε) := by
      refine Real.logb_nonneg (by norm_num) ?_
      rw [le_div_iff₀ hε]
      linarith
    have hQ := outputs_le (s := s) ha hl hLa hr
    set Q : ℝ := Real.sqrt ((r : ℝ) * 2 ^ s) + r with hQdef
    have hrQ : (r : ℝ) ≤ Q := by
      rw [hQdef]
      linarith [Real.sqrt_nonneg ((r : ℝ) * 2 ^ s)]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hfin : (2 * c + 30) * Q ≤ 4 * a * (c + 15) * tanBound (k + s) m k ε := by
      have := mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ 2 * c + 30)
      linarith
    refine le_trans ?_ hfin
  · -- T gates: `2ℓ₁ + m · 59 L 2^k ≤ 2cQ + 30 r`
    have e : 2 * (m * (59 * (L * 2 ^ k))) = 59 * r := by rw [hr]; ring
    have h5 : 2 * ℓ ≤ 4 * ℓ₁ + 59 * r := by omega
    have h6 : 2 * (ℓ : ℝ) ≤ 4 * ℓ₁ + 59 * r := by exact_mod_cast h5
    linarith
  · -- ancillas: `r + max(M₁, 2^k + 2L + 1) ≤ cQ + 3r`
    have h5 : r + max M₁ (2 ^ k + (L * 2 + 1)) ≤ M₁ + 3 * r := by omega
    have h6 : ((r + max M₁ (2 ^ k + (L * 2 + 1)) : ℕ) : ℝ) ≤ M₁ + 3 * r := by exact_mod_cast h5
    have h7 : 0 ≤ c * Q := mul_nonneg hc (hr0.trans hrQ)
    linarith

/-- **The statement of item `TANPROD`**: Tan25 Lemma 2.2 at `y = 0` and Lemma 4.1. The flagged
hypothesis is used only for Lemma 4.1. -/
theorem statement (hCT : FLAGGED.SingleQubitCliffordTApprox) : Statement :=
  ⟨monomialsAtZero, tanLemma41 hCT⟩

end

end QAlgLib.TANPROD
