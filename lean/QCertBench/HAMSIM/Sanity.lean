import QCertBench.HAMSIM.Main

/-!
# HAMSIM: sanity checks

Not part of the proof. They show that the hypotheses of the statement can hold together, and they
check the definitions.

* `exists_valueCode`: a code exists for every finite set of values that contains `0` and is closed
  under conjugation (`ValueCode` is not vacuous).
* `exists_rowFunction`, `exists_rowOracle`: every Hermitian matrix whose entries a code can write has a
  black-box function and an oracle for it. `theorem2_hyps` puts these together for every Hermitian `H`:
  the hypotheses of `Theorem2` hold for all `n ≥ 2`, `k ≥ 1`, `t`, `0 < ε ≤ 1`.
* `valueOracle_exists`, `positionOracle_example`: de Wolf's two oracles are not vacuous.
* `rowSparse_of_rowFunction`: a black-box function of sparsity `d` makes `H` `d`-sparse.
* `row_not_col`: without Hermiticity row sparsity does not bound the columns, so the block's "a
  non-Hermitian `A` needs a separate column oracle" has a basis.
* `lemma1_hyps`: the hypotheses of `Lemma1` and `Theorem1` hold together with non-commuting summands
  for every `k`. `eq2_hyps`: the range of `Eq2`, with the same summands.
* `lemma1_false_without_norm`: **BACS Lemma 1 is false without `‖H_j‖ ≤ ‖H‖`** (issue HAMSIM-1).
* `logStar_two`, `zn_one`: small values of `log*` and `z_n`.
-/

namespace QCertBench.HAMSIM.Sanity

open QCertBench.CIRCUIT QCertBench.Sparse Matrix QCertBench.TROTTER
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

/-! ## Codes, black-box functions and oracles -/

/-- A code for a finite set of values containing `0` and closed under conjugation. -/
theorem exists_valueCode (S : Finset ℂ) (h0 : (0 : ℂ) ∈ S) (hc : ∀ z ∈ S, conj z ∈ S) {b : ℕ}
    (hb : S.card ≤ 2 ^ b) :
    ∃ code : ValueCode b, (∀ z ∈ S, ∃ c, code.Valid c ∧ code.dec c = z) ∧
      ∀ c, code.Valid c → code.dec c ∈ S := by
  have hcard : Fintype.card S ≤ Fintype.card (Qubits b) := by simpa using hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  classical
  let dec : Qubits b → ℂ := fun c => if h : ∃ z : S, e z = c then (h.choose : ℂ) else 0
  have hdec : ∀ z : S, dec (e z) = z := fun z => by
    have h : ∃ w : S, e w = e z := ⟨z, rfl⟩
    simp only [dec, dif_pos h]
    rw [e.injective h.choose_spec]
  refine ⟨⟨dec, fun c => ∃ z : S, e z = c, e ⟨0, h0⟩, ⟨_, rfl⟩, hdec _, ?_, ?_⟩, ?_, ?_⟩
  · rintro c c' ⟨z, rfl⟩ ⟨z', rfl⟩ h
    rw [hdec, hdec] at h
    rw [Subtype.ext h]
  · rintro c ⟨z, rfl⟩
    exact ⟨e ⟨conj z, hc z z.2⟩, ⟨_, rfl⟩, by rw [hdec, hdec]⟩
  · intro z hz
    exact ⟨e ⟨z, hz⟩, ⟨_, rfl⟩, hdec _⟩
  · rintro c ⟨z, rfl⟩
    show dec (e z) ∈ S
    rw [hdec]
    exact z.2

/-- Every matrix with entries in a code, at most `s` nonzero per row, has a black-box function. -/
theorem exists_rowFunction {n b s : ℕ} (code : ValueCode b) (H : Op n) (hs : IsRowSparse s H)
    (hcode : ∀ x y, ∃ c, code.Valid c ∧ code.dec c = H x y) :
    ∃ f : Qubits n → Fin s → Qubits n × Qubits b, IsRowFunction code H f := by
  classical
  choose lab hlab1 hlab2 using hcode
  let T : Qubits n → Finset (Qubits n) := fun x => Finset.univ.filter fun y => H x y ≠ 0
  let f : Qubits n → Fin s → Qubits n × Qubits b := fun x i =>
    if h : (i : ℕ) < (T x).card then
      ((T x).equivFin.symm ⟨i, h⟩, lab x ((T x).equivFin.symm ⟨i, h⟩))
    else (x, code.zero)
  refine ⟨f, fun x => ⟨(T x).card, hs x, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    simp only [f, dif_pos hi]
    refine ⟨?_, hlab1 _ _, hlab2 _ _⟩
    have := ((T x).equivFin.symm ⟨i, hi⟩).2
    exact (Finset.mem_filter.1 this).2
  · intro i hi
    simp only [f, dif_neg (by omega : ¬ (i : ℕ) < (T x).card)]
  · intro i j hi hj h
    simp only [f, dif_pos hi, dif_pos hj] at h
    have := (T x).equivFin.symm.injective (Subtype.ext h)
    exact Fin.ext (by simpa using this)
  · intro y hy
    have hmem : y ∈ T x := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
    set j := (T x).equivFin ⟨y, hmem⟩ with hj
    refine ⟨⟨j, lt_of_lt_of_le j.isLt (hs x)⟩, j.isLt, ?_⟩
    simp only [f, dif_pos j.isLt]
    have : (T x).equivFin.symm ⟨(j : ℕ), j.isLt⟩ = ⟨y, hmem⟩ := by
      rw [show (⟨(j : ℕ), j.isLt⟩ : Fin (T x).card) = j from rfl, hj, Equiv.symm_apply_apply]
    rw [this]

/-- A black-box function of sparsity `d` makes `H` `d`-sparse. -/
theorem rowSparse_of_rowFunction {n b d : ℕ} {code : ValueCode b} {H : Op n}
    {f : Qubits n → Fin d → Qubits n × Qubits b} (hf : IsRowFunction code H f) :
    IsRowSparse d H := by
  intro x
  obtain ⟨d', hd', -, -, -, h4⟩ := hf x
  have hsub : (Finset.univ.filter fun y => H x y ≠ 0) ⊆
      (Finset.univ : Finset (Fin d)).image fun i => (f x i).1 := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := h4 y (Finset.mem_filter.1 hy).2
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  calc _ ≤ ((Finset.univ : Finset (Fin d)).image fun i => (f x i).1).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
    _ = d := by simp

/-- The permutation `|p, q⟩ ↦ |p, q + F(p)⟩`. -/
def xorFn {p r : ℕ} (F : Qubits p → Qubits r) (z : Qubits (p + r)) : Qubits (p + r) :=
  Fin.appendEquiv p r (((Fin.appendEquiv p r).symm z).1,
    ((Fin.appendEquiv p r).symm z).2 + F ((Fin.appendEquiv p r).symm z).1)

theorem xorFn_inv {p r : ℕ} (F : Qubits p → Qubits r) : Function.Involutive (xorFn F) := by
  intro z
  simp only [xorFn, Equiv.symm_apply_apply, add_assoc, qubits_add_self, add_zero]
  exact (Fin.appendEquiv p r).apply_symm_apply z

theorem act_invM_ket {N : ℕ} (π : Qubits N → Qubits N) (y : Qubits N) :
    act (invM π) (ket y) = ket (π y) := by
  rw [act_ket]
  ext x
  simp only [invM, of_apply, ket_apply]

theorem xorFn_append {p r : ℕ} (F : Qubits p → Qubits r) (u : Qubits p) (v : Qubits r) :
    xorFn F (Fin.append u v) = Fin.append u (v + F u) := by
  have e : Fin.append u v = Fin.appendEquiv p r (u, v) := funext fun a => by
    rw [Fin.appendEquiv_apply]
  rw [e, xorFn, Equiv.symm_apply_apply]
  funext a
  rw [Fin.appendEquiv_apply]

/-- Every black-box function has an oracle, with no work qubits and no garbage beyond the input. -/
theorem exists_rowOracle {n l b s : ℕ} (f : Qubits n → Fin s → Qubits n × Qubits b) (hs : 0 < s) :
    ∃ U : Op (n + l + 0 + (n + b)), IsRowOracle (g := 0) f U := by
  classical
  let F : Qubits (n + l + 0) → Qubits (n + b) := fun z =>
    let i : Qubits l := fun a => z (Fin.castAdd 0 (Fin.natAdd n a))
    let x : Qubits n := fun a => z (Fin.castAdd 0 (Fin.castAdd l a))
    if hi : toNat i < s then Fin.append (f x ⟨toNat i, hi⟩).1 (f x ⟨toNat i, hi⟩).2 else 0
  refine ⟨invM (xorFn F), invM_mem_unitaryGroup (xorFn_inv F), ?_⟩
  intro x i hi
  refine ⟨ket (Fin.append (Fin.append x i) 0), ?_⟩
  rw [tensor_ket, act_invM_ket, oracleInput, xorFn_append, zero_add]
  congr 2
  have hx : (fun a => (Fin.append (Fin.append x i) (0 : Qubits 0) : Qubits (n + l + 0))
      (Fin.castAdd 0 (Fin.castAdd l a))) = x := by
    funext a
    rw [Fin.append_left, Fin.append_left]
  have hl : (fun a => (Fin.append (Fin.append x i) (0 : Qubits 0) : Qubits (n + l + 0))
      (Fin.castAdd 0 (Fin.natAdd n a))) = i := by
    funext a
    rw [Fin.append_left, Fin.append_right]
  simp only [F, hx, hl, dif_pos hi]

/-- de Wolf's value oracle exists for every matrix with entries in a code. -/
theorem valueOracle_exists {n b : ℕ} (code : ValueCode b) (A : Op n)
    (hcode : ∀ x y, ∃ c, code.Valid c ∧ code.dec c = A x y) :
    ∃ O : Op (n + n + b), IsValueOracle code A O := by
  classical
  choose lab hlab1 hlab2 using hcode
  let F : Qubits (n + n) → Qubits b := fun z =>
    lab (fun a => z (Fin.castAdd n a)) (fun a => z (Fin.natAdd n a))
  refine ⟨invM (xorFn F), invM_mem_unitaryGroup (xorFn_inv F), fun i j => ?_⟩
  have hF : F (Fin.append i j) = lab i j := by
    have e1 : (fun a => (Fin.append i j : Qubits (n + n)) (Fin.castAdd n a)) = i :=
      funext (Fin.append_left i j)
    have e2 : (fun a => (Fin.append i j : Qubits (n + n)) (Fin.natAdd n a)) = j :=
      funext (Fin.append_right i j)
    show lab _ _ = _
    rw [e1, e2]
  exact ⟨lab i j, hlab1 i j, hlab2 i j, by
    rw [act_invM_ket, xorFn_append, zero_add, hF]⟩

/-- de Wolf's position oracle for the identity matrix: `|j, 0⟩ ↦ |j, j⟩`, by `xorFn`. -/
theorem positionOracle_example {n : ℕ} :
    IsPositionOracle (s := 1) (1 : Op n) (fun j _ => j) (invM (xorFn fun j : Qubits n => j)) := by
  refine ⟨invM_mem_unitaryGroup (xorFn_inv _), ?_, fun j => ⟨1, le_rfl, ?_, ?_, ?_⟩⟩
  · intro j l hl
    have hl0 : l = 0 := by
      have h0 : CIRCUIT.toNat (0 : Qubits n) = 0 := by simp [CIRCUIT.toNat]
      have hl1 : toNat l = 0 := by omega
      exact (toNat_bijOn (n := n)).injOn (Set.mem_univ _) (Set.mem_univ _) (hl1.trans h0.symm)
    rw [act_invM_ket, xorFn_append, hl0, zero_add]
  · intro l l' hl hl' _
    have h0 : CIRCUIT.toNat (0 : Qubits n) = 0 := by simp [CIRCUIT.toNat]
    have e1 : l = 0 := (toNat_bijOn (n := n)).injOn (Set.mem_univ _) (Set.mem_univ _)
      ((by omega : toNat l = 0).trans h0.symm)
    have e2 : l' = 0 := (toNat_bijOn (n := n)).injOn (Set.mem_univ _) (Set.mem_univ _)
      ((by omega : toNat l' = 0).trans h0.symm)
    rw [e1, e2]
  · intro l _
    simp
  · intro k hk
    have : j = k := by
      by_contra h
      exact hk (Matrix.one_apply_ne h)
    subst this
    exact ⟨0, by simp [CIRCUIT.toNat], rfl⟩

/-- **The hypotheses of `Theorem2` hold together** for every Hermitian `H`, in particular for
non-commuting and dense ones: with `d = 2ⁿ` and any `n ≥ 2`, `k ≥ 1`, `t`, `0 < ε ≤ 1`, there are a code,
a black-box function, an oracle and a `τ`. -/
theorem theorem2_hyps {n : ℕ} (H : Op n) (hH : H.IsHermitian) (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    ∃ (b l : ℕ) (code : ValueCode b) (f : Qubits n → Fin (2 ^ n) → Qubits n × Qubits b)
      (U : Op (n + l + 0 + (n + b))) (τ : ℝ),
      2 ^ n ≤ 2 ^ l ∧ 0 ≤ τ ∧ ‖H‖ * |t| ≤ τ ∧
      1 ≤ 2 * (6 * ((2 ^ n : ℕ) : ℝ) ^ 2) * (5 : ℝ) ^ (k - 1) * τ ∧
      IsRowFunction code H f ∧ IsRowOracle (g := 0) f U := by
  classical
  let S : Finset ℂ := insert 0 ((Finset.univ : Finset (Qubits n × Qubits n)).image fun p => H p.1 p.2)
  have h0 : (0 : ℂ) ∈ S := Finset.mem_insert_self _ _
  have hc : ∀ z ∈ S, conj z ∈ S := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · simp [h0]
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(p.2, p.1), Finset.mem_univ _, ?_⟩)
      have := congrFun (congrFun hH p.1) p.2
      simp only [conjTranspose_apply] at this
      rw [← this]
      simp
  obtain ⟨code, hcode, -⟩ := exists_valueCode S h0 hc (b := S.card)
    (Nat.lt_two_pow_self).le
  have hentries : ∀ x y, ∃ c, code.Valid c ∧ code.dec c = H x y := fun x y =>
    hcode _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, rfl⟩))
  have hs : IsRowSparse (2 ^ n) H := fun x => by
    refine (Finset.card_le_univ _).trans ?_
    simp
  obtain ⟨f, hf⟩ := exists_rowFunction code H hs hentries
  obtain ⟨U, hU⟩ := exists_rowOracle (l := n) f (by positivity)
  refine ⟨S.card, n, code, f, U, ‖H‖ * |t| + 1, le_rfl, by positivity, by linarith, ?_, hf, hU⟩
  have h1 : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact one_le_pow₀ this
  have h2 : (1 : ℝ) ≤ (5 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ ‖H‖ * |t| + 1 := by
    have : 0 ≤ ‖H‖ * |t| := by positivity
    linarith
  calc (1 : ℝ) ≤ 1 * 1 * 1 := by norm_num
    _ ≤ (2 * (6 * ((2 ^ n : ℕ) : ℝ) ^ 2)) * (5 : ℝ) ^ (k - 1) * (‖H‖ * |t| + 1) := by
        gcongr
        linarith

/-- Without Hermiticity, a matrix can have one nonzero per row and a full column. -/
theorem row_not_col : ∃ A : Op 1, IsRowSparse 1 A ∧ ¬ IsColSparse 1 A := by
  classical
  refine ⟨Matrix.of fun _ y => if y = 0 then 1 else 0, fun j => ?_, fun h => ?_⟩
  · refine (Finset.card_le_card (t := {0}) ?_).trans (by simp)
    intro y hy
    have := (Finset.mem_filter.1 hy).2
    simp only [of_apply] at this
    by_contra hc
    exact this (if_neg (by simpa using hc))
  · have h0 := h 0
    have : (Finset.univ.filter fun j : Qubits 1 =>
        (Matrix.of fun (_ : Qubits 1) (y : Qubits 1) => if y = 0 then (1 : ℂ) else 0) j 0 ≠ 0) =
        Finset.univ := by
      ext j
      simp
    rw [this] at h0
    simp at h0

/-! ## Lemma 1: the hypotheses, and a counterexample without `‖H_j‖ ≤ ‖H‖` -/

/-- `X`. -/
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `Z`. -/
def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem X_herm : X.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X]

theorem Z_herm : Z.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z]

theorem X_sq : X * X = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_fin_two]

theorem Z_sq : Z * Z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_fin_two]

/-- `e^{−iθA} = cos θ − i sin θ A` for `A² = 1`. -/
theorem exp_of_involution {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = 1) (θ : ℝ) :
    expPath ((-Complex.I) • A) θ =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (-(Complex.I * (Real.sin θ : ℂ))) • A := by
  set B := (-Complex.I) • A with hB
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  let c : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ =>
    (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-(Complex.I * (Real.sin θ : ℂ))) • A
  have hc : ∀ θ, HasDerivAt c (B * c θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      have := (Real.hasDerivAt_cos θ).ofReal_comp
      rwa [Complex.ofReal_neg] at this
    have h2 : HasDerivAt (fun θ : ℝ => -(Complex.I * (Real.sin θ : ℂ)))
        (-(Complex.I * (Real.cos θ : ℂ))) θ :=
      (((Real.hasDerivAt_sin θ).ofReal_comp).const_mul Complex.I).fun_neg
    have h3 := (h1.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).fun_add (h2.smul_const A)
    refine h3.congr_deriv ?_
    simp only [hB, c, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, hA, smul_smul]
    rw [add_comm]
    congr 1 <;> congr 1
    · ring
    · linear_combination (-(Real.sin θ : ℂ)) * hI
  -- `e^{−θB} c(θ)` is constant
  have hconst : ∀ θ, expPath (-B) θ * c θ = 1 := by
    intro θ
    have hd : ∀ y, HasDerivAt (fun y => expPath (-B) y * c y) 0 y := by
      intro y
      have h2 := (hasDerivAt_expPath (-B) y).fun_mul (hc y)
      refine h2.congr_deriv ?_
      have hcomm : expPath (-B) y * B = B * expPath (-B) y := by
        simp only [expPath]
        have : Commute (y • (-B)) B := ((Commute.refl B).neg_left).smul_left y
        exact this.exp_left.eq
      rw [neg_mul, neg_mul, ← mul_assoc, hcomm, mul_assoc]
      simp
    have := is_const_of_deriv_eq_zero (f := fun y => expPath (-B) y * c y)
      (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) θ 0
    refine this.trans ?_
    simp [c, expPath_zero]
  have h : expPath B θ * expPath (-B) θ = 1 := by
    have h1 := expPath_mul_neg B θ
    have h2 : expPath B (-θ) = expPath (-B) θ := by simp [expPath]
    rwa [h2] at h1
  show expPath B θ = c θ
  calc expPath B θ = expPath B θ * (expPath (-B) θ * c θ) := by rw [hconst, mul_one]
    _ = c θ := by rw [← mul_assoc, h, one_mul]

theorem lit_eq {a b c d a' b' c' d' : ℂ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [h1, h2, h3, h4]

/-- The summands of the counterexample: `X, 2Z, −X, −2Z`, with sum `0`. -/
def cH : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![X, (2 : ℂ) • Z, -X, -((2 : ℂ) • Z)]

theorem cH_herm (j : Fin 4) : (cH j).IsHermitian := by
  fin_cases j
  · exact X_herm
  · show ((2 : ℂ) • Z).IsHermitian
    ext a b; fin_cases a <;> fin_cases b <;> simp [Z]
  · show (-X).IsHermitian
    ext a b; fin_cases a <;> fin_cases b <;> simp [X]
  · show (-((2 : ℂ) • Z)).IsHermitian
    ext a b; fin_cases a <;> fin_cases b <;> simp [Z]

theorem cH_sum : ∑ j, cH j = 0 := by
  simp [Fin.sum_univ_four, cH]

/-- **BACS Lemma 1 is false without `‖H_j‖ ≤ ‖H‖`** (issue HAMSIM-1). For `H = X + 2Z − X − 2Z = 0`,
`t = π/2`, `r = 1`, `k = 1`, we have `τ = ‖H‖t = 0`, so (6) holds and the right side of (5) is `0`; but
`S₂(−iπ/2) = −1`, so the left side is `2`. -/
theorem lemma1_false_without_norm :
    4 * (4 : ℕ) * (5 : ℝ) ^ (1 - 1) * (‖∑ j, cH j‖ * (Real.pi / 2)) / (1 : ℕ) ≤ 1 ∧
    16 / 3 * (2 * (5 : ℝ) ^ (1 - 1) * (4 : ℕ) * (‖∑ j, cH j‖ * (Real.pi / 2))) ^ (2 * 1 + 1) /
      ((1 : ℕ) : ℝ) ^ (2 * 1) ≤ 1 ∧
    5 * (2 * (5 : ℝ) ^ (1 - 1) * (4 : ℕ) * (‖∑ j, cH j‖ * (Real.pi / 2))) ^ (2 * 1 + 1) /
      ((1 : ℕ) : ℝ) ^ (2 * 1) = 0 ∧
    suzuki 1 cH (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -1 := by
  have hs : ‖∑ j, cH j‖ = 0 := by rw [cH_sum, norm_zero]
  rw [hs]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) with hc
  have hc2 : c * c = 1 / 2 := by
    rw [hc, ← Complex.ofReal_mul]
    have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith
    rw [this]; norm_num
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  -- the four exponentials
  have hexp : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (κ : ℝ), A * A = 1 →
      NormedSpace.exp ((-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / 2) • ((κ : ℂ) • A)) =
        (Real.cos (κ * (Real.pi / 4)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (-(Complex.I * (Real.sin (κ * (Real.pi / 4)) : ℂ))) • A := by
    intro A κ hA
    rw [← exp_of_involution hA (κ * (Real.pi / 4))]
    simp only [expPath]
    congr 1
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have ha : NormedSpace.exp ((-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / 2) • X) = !![c, -(Complex.I * c); -(Complex.I * c), c] := by
    have := hexp X 1 X_sq
    simp only [Complex.ofReal_one, one_smul, one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four] at this
    rw [this]
    ext a b; fin_cases a <;> fin_cases b <;> simp [X, hc]
  have hb : NormedSpace.exp ((-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / 2) • ((2 : ℂ) • Z)) = !![-Complex.I, 0; 0, Complex.I] := by
    have := hexp Z 2 Z_sq
    have e : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
    have e2 : (((2 : ℝ) : ℂ)) • Z = (2 : ℂ) • Z := by simp
    simp only [e, e2, Real.cos_pi_div_two, Real.sin_pi_div_two] at this
    rw [this]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Z]
  have ha' : NormedSpace.exp ((-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / 2) • (-X)) = !![c, Complex.I * c; Complex.I * c, c] := by
    have := hexp X (-1) X_sq
    have e : (-1 : ℝ) * (Real.pi / 4) = -(Real.pi / 4) := by ring
    simp only [e, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four] at this
    have e2 : (((-1 : ℝ) : ℂ)) • X = -X := by simp
    rw [e2] at this
    rw [this]
    ext a b; fin_cases a <;> fin_cases b <;> simp [X, hc]
  have hb' : NormedSpace.exp ((-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / 2) • (-((2 : ℂ) • Z))) = !![Complex.I, 0; 0, -Complex.I] := by
    have := hexp Z (-2) Z_sq
    have e : (-2 : ℝ) * (Real.pi / 4) = -(Real.pi / 2) := by ring
    simp only [e, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at this
    have e2 : (((-2 : ℝ) : ℂ)) • Z = -((2 : ℂ) • Z) := by
      push_cast
      simp
    rw [e2] at this
    rw [this]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Z]
  set a : Matrix (Fin 2) (Fin 2) ℂ := !![c, -(Complex.I * c); -(Complex.I * c), c] with hadef
  set b : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, Complex.I] with hbdef
  set a' : Matrix (Fin 2) (Fin 2) ℂ := !![c, Complex.I * c; Complex.I * c, c] with ha'def
  set b' : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I] with hb'def
  have hlist : (List.ofFn fun j : Fin 4 =>
      NormedSpace.exp ((-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / 2) • cH j)) = [a, b, a', b'] := by
    rw [← ha, ← hb, ← ha', ← hb']
    simp [List.ofFn_succ, cH]
  have hS : suzuki 1 cH (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) =
      (a * b * (a' * b')) * (b' * a' * (b * a)) := by
    simp only [suzuki, S2]
    rw [hlist]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hP : a * b = !![-(Complex.I * c), c; -c, Complex.I * c] := by
    rw [hadef, hbdef, Matrix.mul_fin_two]
    apply lit_eq
    · ring
    · linear_combination (-c) * hI
    · linear_combination c * hI
    · ring
  have hQ : a' * b' = !![Complex.I * c, c; -c, -(Complex.I * c)] := by
    rw [ha'def, hb'def, Matrix.mul_fin_two]
    apply lit_eq
    · ring
    · linear_combination (-c) * hI
    · linear_combination c * hI
    · ring
  have hR : b' * a' = !![Complex.I * c, -c; c, -(Complex.I * c)] := by
    rw [ha'def, hb'def, Matrix.mul_fin_two]
    apply lit_eq
    · ring
    · linear_combination c * hI
    · linear_combination (-c) * hI
    · ring
  have hS' : b * a = !![-(Complex.I * c), -c; c, Complex.I * c] := by
    rw [hadef, hbdef, Matrix.mul_fin_two]
    apply lit_eq
    · ring
    · linear_combination c * hI
    · linear_combination (-c) * hI
    · ring
  have hTop : a * b * (a' * b') = !![0, -Complex.I; -Complex.I, 0] := by
    rw [hP, hQ, Matrix.mul_fin_two]
    apply lit_eq
    · linear_combination (-(c * c)) * hI
    · linear_combination (-(2 * Complex.I)) * hc2
    · linear_combination (-(2 * Complex.I)) * hc2
    · linear_combination (-(c * c)) * hI
  have hBot : b' * a' * (b * a) = !![0, -Complex.I; -Complex.I, 0] := by
    rw [hR, hS', Matrix.mul_fin_two]
    apply lit_eq
    · linear_combination (-(c * c)) * hI
    · linear_combination (-(2 * Complex.I)) * hc2
    · linear_combination (-(2 * Complex.I)) * hc2
    · linear_combination (-(c * c)) * hI
  rw [hS, hTop, hBot, Matrix.mul_fin_two]
  ext x y
  fin_cases x <;> fin_cases y <;> simp [hI]

/-! ## The hypotheses of Lemma 1 and Theorem 1 -/

theorem XZ_ne : X * Z ≠ Z * X := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [X, Z, Matrix.mul_fin_two] at this
  norm_num at this

/-- The hypotheses of `Lemma1` and `Theorem1` hold together, for every `k ≥ 1`, with the non-commuting
summands `X, Z`: `‖X‖, ‖Z‖ ≤ ‖X + Z‖`, and the range of Theorem 1 and the conditions (6) hold at `t = 1`,
`ε = 1` and a large `r`. -/
theorem lemma1_hyps (k : ℕ) (hk : 1 ≤ k) :
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![X, Z]
    let τ := ‖∑ j, H j‖ * (1 : ℝ)
    (∀ j, (H j).IsHermitian) ∧ X * Z ≠ Z * X ∧ (∀ j, ‖H j‖ ≤ ‖∑ j, H j‖) ∧
    1 ≤ 2 * ((2 : ℕ) : ℝ) * (5 : ℝ) ^ (k - 1) * τ ∧
    ∃ r : ℕ, 1 ≤ r ∧ 4 * ((2 : ℕ) : ℝ) * (5 : ℝ) ^ (k - 1) * τ / r ≤ 1 ∧
      16 / 3 * (2 * (5 : ℝ) ^ (k - 1) * ((2 : ℕ) : ℝ) * τ) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) ≤ 1 := by
  intro H τ
  have hsum : ∑ j, H j = X + Z := by simp [H, Fin.sum_univ_two]
  have hge : (1 : ℝ) ≤ ‖X + Z‖ := by
    have := norm_entry_le (X + Z) 0 0
    simpa [X, Z] using this
  have hτ : τ = ‖X + Z‖ := by simp [τ, hsum]
  have hXu : X ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, X_herm.eq]; exact X_sq
  have hZu : Z ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Z_herm.eq]; exact Z_sq
  refine ⟨fun j => ?_, XZ_ne, fun j => ?_, ?_, ?_⟩
  · fin_cases j
    · exact X_herm
    · exact Z_herm
  · rw [hsum]
    fin_cases j
    · exact (QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup hXu).trans hge
    · exact (QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup hZu).trans hge
  · rw [hτ]
    have h5 : (1 : ℝ) ≤ 5 ^ (k - 1) := one_le_pow₀ (by norm_num)
    push_cast
    nlinarith
  · have hτ1 : 1 ≤ τ := by rw [hτ]; exact hge
    set A : ℝ := 4 * ((2 : ℕ) : ℝ) * (5 : ℝ) ^ (k - 1) * τ with hA
    set Y : ℝ := 16 / 3 * (2 * (5 : ℝ) ^ (k - 1) * ((2 : ℕ) : ℝ) * τ) ^ (2 * k + 1) with hY
    have hA0 : 0 ≤ A := by positivity
    have hY0 : 0 ≤ Y := by positivity
    refine ⟨⌈A + Y⌉₊ + 1, by omega, ?_, ?_⟩
    all_goals
      have hr1 : A + Y ≤ ((⌈A + Y⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        have := Nat.le_ceil (A + Y)
        linarith
      have hrpos : (0 : ℝ) < ((⌈A + Y⌉₊ + 1 : ℕ) : ℝ) := by positivity
    · rw [div_le_one hrpos]
      linarith
    · rw [div_le_one (by positivity)]
      have hr' : (1 : ℝ) ≤ ((⌈A + Y⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ (⌈A + Y⌉₊ : ℝ) := Nat.cast_nonneg _
        linarith
      have hpow : ((⌈A + Y⌉₊ + 1 : ℕ) : ℝ) ≤ ((⌈A + Y⌉₊ + 1 : ℕ) : ℝ) ^ (2 * k) :=
        le_self_pow₀ hr' (by omega)
      linarith

/-- The range of `Eq2` holds too, with the same non-commuting summands, at `t = 25` and every `ε`:
`1 ≤ mτ/25` with `m = 2`, `τ = 25‖X + Z‖` (added after Astra's note N4). -/
theorem eq2_hyps :
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![X, Z]
    1 ≤ ((2 : ℕ) : ℝ) * (‖∑ j, H j‖ * (25 : ℝ)) / 25 := by
  intro H
  have hsum : ∑ j, H j = X + Z := by simp [H, Fin.sum_univ_two]
  have hge : (1 : ℝ) ≤ ‖X + Z‖ := by
    have := norm_entry_le (X + Z) 0 0
    simpa [X, Z] using this
  rw [hsum]
  push_cast
  linarith

/-! ## Small values -/

theorem logStar_two : logStar 2 = 1 := by
  apply le_antisymm
  · refine Nat.sInf_le ?_
    show (Real.logb 2)^[1] ((2 : ℕ) : ℝ) < 2
    simp [Real.logb_self_eq_one]
  · exact one_le_logStar le_rfl

theorem zn_one : zn 1 = 0 := by
  have : phi^[0] (max 2 (2 ^ 1)) ≤ 6 := by norm_num
  exact Nat.le_zero.1 (Nat.sInf_le this)

end

end QCertBench.HAMSIM.Sanity
