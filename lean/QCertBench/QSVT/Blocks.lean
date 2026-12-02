import QCertBench.QSVT.Basic
import QCertBench.QSPREAL.Convert

/-!
# QSVT: QSP on a block

The proof of GSLW Theorem 17 runs QSP on each invariant subspace of Lemma 14. `Block` packages what
one subspace needs (derivation D1 in `ITEM.md`): `U` and `U†` act as `R(x)` between a pair of bases,
and the projectors act diagonally. All kinds of block have this form, some with a zero vector:
`H_i` for `i ≤ k`, `H_i` for `k < i ≤ r`, and `H^R_i` as QSP at `x = 0`.

* `alt`: `U_Φ` by a recursion on the list of phases, and `Uphi_eq_alt`: it is Definition 15's `U_Φ`.
* `block_alt`: on a block, `alt L` acts as the matrix `rp L x`, the product (14).
* `exists_block`: every `ψ_i` lies in a block.
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace
open QCertBench.QSPREAL QCertBench.QSPCHAR

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### `U_Φ` by recursion -/

/-- `U_Φ` for the list of phases `φ₁ :: φ₂ :: …`, from the first factor: `e^{iφ₁(2Π̃−I)}U` when the
remaining list is even, `e^{iφ₁(2Π−I)}U†` when it is odd. -/
def alt (U Pi Pit : E →L[ℂ] E) : List ℝ → E →L[ℂ] E
  | [] => 1
  | φ :: L =>
    if Even L.length then phaseOp Pit φ * U * alt U Pi Pit L
    else phaseOp Pi φ * star U * alt U Pi Pit L

theorem alt_nil (U Pi Pit : E →L[ℂ] E) : alt U Pi Pit [] = 1 := rfl

theorem alt_cons_even (U Pi Pit : E →L[ℂ] E) (φ : ℝ) {L : List ℝ} (h : Even L.length) :
    alt U Pi Pit (φ :: L) = phaseOp Pit φ * U * alt U Pi Pit L := by
  simp [alt, h]

theorem alt_cons_odd (U Pi Pit : E →L[ℂ] E) (φ : ℝ) {L : List ℝ} (h : ¬ Even L.length) :
    alt U Pi Pit (φ :: L) = phaseOp Pi φ * star U * alt U Pi Pit L := by
  simp [alt, h]

/-- An even list, two phases at a time: the product of Definition 15's factors. -/
theorem alt_pairs (U Pi Pit : E →L[ℂ] E) (m : ℕ) (f : ℕ → ℝ) :
    alt U Pi Pit ((List.range (2 * m)).map f) =
      ((List.range m).map fun j =>
        phaseOp Pi (f (2 * j)) * star U * phaseOp Pit (f (2 * j + 1)) * U).prod := by
  induction m generalizing f with
  | zero => simp [alt_nil]
  | succ m ih =>
    have hr : (List.range (2 * (m + 1))).map f =
        f 0 :: f 1 :: (List.range (2 * m)).map (fun i => f (i + 2)) := by
      have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [h2, List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      rfl
    have hlen : Even ((List.range (2 * m)).map (fun i => f (i + 2))).length := by
      simp
    have hlen' : ¬ Even (f 1 :: (List.range (2 * m)).map (fun i => f (i + 2))).length := by
      simp
    rw [hr, alt_cons_odd U Pi Pit _ hlen', alt_cons_even U Pi Pit _ hlen, ih,
      List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    have hcongr : ((List.range m).map ((fun j =>
          phaseOp Pi (f (2 * j)) * star U * phaseOp Pit (f (2 * j + 1)) * U) ∘ Nat.succ)).prod =
        ((List.range m).map fun j =>
          phaseOp Pi (f (2 * j + 2)) * star U * phaseOp Pit (f (2 * j + 1 + 2)) * U).prod := by
      congr 1
    rw [hcongr]
    simp only [Nat.mul_zero, Nat.zero_add, mul_assoc]

/-- The list of phases is `f 0, …, f (n − 1)`, for `f i = φ_{i+1}`. -/
theorem ofFn_eq_map {n : ℕ} (Φ : Fin n → ℝ) :
    List.ofFn Φ = (List.range n).map fun i => phaseAt Φ (i + 1) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < n := by simpa using h₁
  simp [phaseAt, hi]

/-- **Definition 15 is the recursion.** -/
theorem Uphi_eq_alt (U Pi Pit : E →L[ℂ] E) {n : ℕ} (Φ : Fin n → ℝ) :
    Uphi U Pi Pit Φ = alt U Pi Pit (List.ofFn Φ) := by
  rw [ofFn_eq_map]
  by_cases hn : Even n
  · obtain ⟨m, rfl⟩ := hn
    have h2 : m + m = 2 * m := by ring
    have hdiv : (2 * m) / 2 = m := by omega
    rw [Uphi, ite_eq_left (by simp [h2])]
    simp only [h2]
    rw [alt_pairs, hdiv]
    congr 1
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hn
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    rw [Uphi, ite_eq_right hn, hdiv, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hlen : Even ((List.range (2 * m)).map
        ((fun i => phaseAt Φ (i + 1)) ∘ Nat.succ)).length := by simp
    rw [alt_cons_even U Pi Pit _ hlen, alt_pairs]
    simp only [Nat.zero_add]
    congr 2

/-! ### A block -/

/-- **A block** (derivation D1): `U` and `U†` act as `R(x)` between `(a, b)` and `(at', bt')`; `Π` is
`1` on `a` and `0` on `b`; `Π̃` is `1` on `at'` and `0` on `bt'`. Some vectors may be `0`. -/
structure Block (U Pi Pit : E →L[ℂ] E) (x : ℝ) (a b at' bt' : E) : Prop where
  U_a : U a = (x : ℂ) • at' + ((√(1 - x ^ 2) : ℝ) : ℂ) • bt'
  U_b : U b = ((√(1 - x ^ 2) : ℝ) : ℂ) • at' - (x : ℂ) • bt'
  Ustar_at : star U at' = (x : ℂ) • a + ((√(1 - x ^ 2) : ℝ) : ℂ) • b
  Ustar_bt : star U bt' = ((√(1 - x ^ 2) : ℝ) : ℂ) • a - (x : ℂ) • b
  Pi_a : Pi a = a
  Pi_b : Pi b = 0
  Pit_at : Pit at' = at'
  Pit_bt : Pit bt' = 0

/-- The entries of `e^{iφσ_z}R(x)M`, first row. -/
theorem phase_R_mul_zero (φ x : ℝ) (m : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (phase φ * R x * m) 0 j =
      Complex.exp (φ * Complex.I) * ((x : ℂ) * m 0 j + ((√(1 - x ^ 2) : ℝ) : ℂ) * m 1 j) := by
  simp [phase, R, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The entries of `e^{iφσ_z}R(x)M`, second row. -/
theorem phase_R_mul_one (φ x : ℝ) (m : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (phase φ * R x * m) 1 j =
      Complex.exp (-(φ * Complex.I)) *
        (((√(1 - x ^ 2) : ℝ) : ℂ) * m 0 j - (x : ℂ) * m 1 j) := by
  simp [phase, R, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  ring

theorem rp_cons (φ : ℝ) (L : List ℝ) (x : ℝ) : rp (φ :: L) x = phase φ * R x * rp L x := by
  simp [rp]

variable {U Pi Pit : E →L[ℂ] E}

/-- **QSP on a block.** `alt L` acts on `a`, `b` as the matrix `rp L x`: into `a`, `b` when `L` is
even, and into `at'`, `bt'` when `L` is odd. -/
theorem block_alt (hP : IsStarProjection Pi) (hPt : IsStarProjection Pit) {x : ℝ} {a b at' bt' : E}
    (B : Block U Pi Pit x a b at' bt') (L : List ℝ) :
    (Even L.length →
      alt U Pi Pit L a = rp L x 0 0 • a + rp L x 1 0 • b ∧
      alt U Pi Pit L b = rp L x 0 1 • a + rp L x 1 1 • b) ∧
    (¬ Even L.length →
      alt U Pi Pit L a = rp L x 0 0 • at' + rp L x 1 0 • bt' ∧
      alt U Pi Pit L b = rp L x 0 1 • at' + rp L x 1 1 • bt') := by
  have hat : ∀ φ : ℝ, phaseOp Pit φ at' = Complex.exp (φ * Complex.I) • at' :=
    fun φ => phaseOp_fix φ hPt B.Pit_at
  have hbt : ∀ φ : ℝ, phaseOp Pit φ bt' = Complex.exp (-(φ * Complex.I)) • bt' :=
    fun φ => phaseOp_kill φ hPt B.Pit_bt
  have ha : ∀ φ : ℝ, phaseOp Pi φ a = Complex.exp (φ * Complex.I) • a :=
    fun φ => phaseOp_fix φ hP B.Pi_a
  have hb : ∀ φ : ℝ, phaseOp Pi φ b = Complex.exp (-(φ * Complex.I)) • b :=
    fun φ => phaseOp_kill φ hP B.Pi_b
  induction L with
  | nil =>
    refine ⟨fun _ => ?_, fun h => absurd (by simp) h⟩
    simp [alt_nil, rp]
  | cons φ L ih =>
    have hstep : ∀ j : Fin 2,
        (rp (φ :: L) x 0 j = Complex.exp (φ * Complex.I) *
          ((x : ℂ) * rp L x 0 j + ((√(1 - x ^ 2) : ℝ) : ℂ) * rp L x 1 j)) ∧
        (rp (φ :: L) x 1 j = Complex.exp (-(φ * Complex.I)) *
          (((√(1 - x ^ 2) : ℝ) : ℂ) * rp L x 0 j - (x : ℂ) * rp L x 1 j)) := by
      intro j
      rw [rp_cons]
      exact ⟨phase_R_mul_zero φ x _ j, phase_R_mul_one φ x _ j⟩
    by_cases hL : Even L.length
    · -- `L` even: `e^{iφ(2Π̃−I)}U` takes the `H` side to the `H̃` side
      have hne : ¬ Even (φ :: L).length := by simp [Nat.even_add_one, hL]
      refine ⟨fun h => absurd h hne, fun _ => ?_⟩
      obtain ⟨h1, h2⟩ := ih.1 hL
      have key : ∀ p q : ℂ, phaseOp Pit φ (U (p • a + q • b)) =
          (Complex.exp (φ * Complex.I) * ((x : ℂ) * p + ((√(1 - x ^ 2) : ℝ) : ℂ) * q)) • at' +
            (Complex.exp (-(φ * Complex.I)) *
              (((√(1 - x ^ 2) : ℝ) : ℂ) * p - (x : ℂ) * q)) • bt' := by
        intro p q
        rw [map_add, map_smul, map_smul, B.U_a, B.U_b]
        simp only [map_add, map_sub, map_smul, hat, hbt]
        module
      have e : ∀ v, alt U Pi Pit (φ :: L) v = phaseOp Pit φ (U (alt U Pi Pit L v)) := fun v => by
        rw [alt_cons_even U Pi Pit φ hL]; rfl
      rw [e, e, h1, h2]
      rw [(hstep 0).1, (hstep 0).2, (hstep 1).1, (hstep 1).2]
      exact ⟨key _ _, key _ _⟩
    · -- `L` odd: `e^{iφ(2Π−I)}U†` takes the `H̃` side back to the `H` side
      have hev : Even (φ :: L).length := by
        simpa [Nat.even_add_one] using hL
      refine ⟨fun _ => ?_, fun h => absurd hev h⟩
      obtain ⟨h1, h2⟩ := ih.2 hL
      have key : ∀ p q : ℂ, phaseOp Pi φ (star U (p • at' + q • bt')) =
          (Complex.exp (φ * Complex.I) * ((x : ℂ) * p + ((√(1 - x ^ 2) : ℝ) : ℂ) * q)) • a +
            (Complex.exp (-(φ * Complex.I)) *
              (((√(1 - x ^ 2) : ℝ) : ℂ) * p - (x : ℂ) * q)) • b := by
        intro p q
        rw [map_add, map_smul, map_smul, B.Ustar_at, B.Ustar_bt]
        simp only [map_add, map_sub, map_smul, ha, hb]
        module
      have e : ∀ v, alt U Pi Pit (φ :: L) v = phaseOp Pi φ (star U (alt U Pi Pit L v)) := fun v => by
        rw [alt_cons_odd U Pi Pit φ hL]; rfl
      rw [e, e, h1, h2]
      rw [(hstep 0).1, (hstep 0).2, (hstep 1).1, (hstep 1).2]
      exact ⟨key _ _, key _ _⟩

/-! ### Every `ψ_i` lies in a block -/

variable {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}

/-- **Every `ψ_i` lies in a block** (derivation D1), `ς_i` being its value of `x`. The first vector
on the `H̃` side is `ψ̃_i` when `i < d̃`, and `0` otherwise. -/
theorem exists_block (hU : U ∈ unitary (E →L[ℂ] E)) (hP : IsStarProjection Pi)
    (hPt : IsStarProjection Pit) (h : IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt) {i : ℕ}
    (hi : i < d) :
    ∃ b bt', Block U Pi Pit (ς i) (ψ i) b (if i < dt then ψt i else 0) bt' := by
  by_cases h0 : ς i = 0
  · have hRt : Pit (U (ψ i)) = 0 := by rw [pit_U_ψ h hP hi, h0]; simp
    by_cases hdt : i < dt
    · -- `H^R` paired with `H^L`, or a value `0` inside `d_min`
      have hLt : Pi (star U (ψt i)) = 0 := by rw [pi_Ustar_ψt h hP hPt hdt, h0]; simp
      refine ⟨star U (ψt i), U (ψ i), ?_⟩
      rw [h0, ite_eq_left hdt]
      exact ⟨by simp, by simp [U_star_U hU], by simp, by simp [star_U_U hU], h.fix hP hi, hLt,
        h.fixT hPt hdt, hRt⟩
    · -- `H^R` beyond `d̃`
      refine ⟨0, U (ψ i), ?_⟩
      rw [h0, ite_eq_right hdt]
      exact ⟨by simp, by simp, by simp, by simp [star_U_U hU], h.fix hP hi, by simp, by simp, hRt⟩
  · have hm := h.lt_of_ne_zero h0
    have hdt : i < dt := lt_of_lt_of_le hm (min_le_right _ _)
    by_cases h1 : ς i = 1
    · -- a one-dimensional block `H_i`, `i ≤ k`
      have hz : (1 - Pit) (U (ψ i)) = 0 := by
        have := norm_sq_compl_U hU hP hPt h hi
        rw [h1] at this
        have h2 : ‖(1 - Pit) (U (ψ i))‖ ^ 2 = 0 := by linarith
        simpa using h2
      have hUψ : U (ψ i) = ψt i := by
        have := U_ψ_split h hP hi
        rw [hz, h1] at this
        simpa using this
      refine ⟨0, 0, ?_⟩
      rw [h1, ite_eq_left hdt]
      exact ⟨by simp [hUψ], by simp, by simp [← hUψ, star_U_U hU], by simp, h.fix hP hi, by simp,
        h.fixT hPt hdt, by simp⟩
    · -- a two-dimensional block `H_i`, `k < i ≤ r`
      have hlt : ς i < 1 := lt_of_le_of_ne (sv_le_one hU hP hPt h i) h1
      have hn := h.nonneg i
      refine ⟨psiPerp U Pi ς ψt i, psitPerp U Pit ς ψ i, ?_⟩
      rw [ite_eq_left hdt]
      refine ⟨?_, U_psiPerp hU hP hPt h hi hdt hlt, ?_, Ustar_psitPerp hU hP hPt h hi hdt hlt,
        h.fix hP hi, ?_, h.fixT hPt hdt, ?_⟩
      · rw [smul_psitPerp hn hlt]; exact U_ψ_split h hP hi
      · rw [smul_psiPerp hn hlt]; exact Ustar_ψt_split h hP hPt hdt
      · rw [psiPerp, map_smul, proj_compl_proj hP, smul_zero]
      · rw [psitPerp, map_smul, proj_compl_proj hPt, smul_zero]

end

end QCertBench.QSVT
