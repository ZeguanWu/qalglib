import QCertBench.PAULI.Strings

/-!
# PAULI: the Pauli group

The elements and the order of `𝒫ₙ` (the claim `PauliGroup`), and the single-wire strings `zAt`, `xAt`.
-/

namespace QCertBench.PAULI

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {n : ℕ}

/-! ## The unitary group -/

@[simp] lemma coe_uMul (U V : UOp n) : ((U * V : UOp n) : Op n) = (U : Op n) * (V : Op n) := rfl
@[simp] lemma coe_uOne : ((1 : UOp n) : Op n) = 1 := rfl
lemma coe_uInv (U : UOp n) : ((U⁻¹ : UOp n) : Op n) = (U : Op n)ᴴ := rfl

lemma uOp_mul_conjTranspose (U : UOp n) : (U : Op n) * (U : Op n)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 U.2

lemma uOp_conjTranspose_mul (U : UOp n) : (U : Op n)ᴴ * (U : Op n) = 1 :=
  mem_unitaryGroup_iff'.1 U.2

lemma uOp_ext {U V : UOp n} (h : (U : Op n) = (V : Op n)) : U = V :=
  Subtype.ext h

lemma smul_mem_unitaryGroup {c : ℂ} (hc : ‖c‖ = 1) {A : Op n}
    (hA : A ∈ unitaryGroup (Qubits n) ℂ) : c • A ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hA]
  have h : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [h, one_smul]

/-- `W_s` as a unitary. -/
def pU (s : PauliIndex n) : UOp n :=
  ⟨pauliString s, pauliString_mem_unitaryGroup s⟩

@[simp] lemma coe_pU (s : PauliIndex n) : ((pU s : UOp n) : Op n) = pauliString s := rfl

/-! ## Phases -/

lemma norm_I_pow (k : ℕ) : ‖Complex.I ^ k‖ = 1 := by
  rw [norm_pow, Complex.norm_I, one_pow]

lemma I_pow_mod (k : ℕ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- `i^k W_s` with any natural exponent is a Pauli operator. -/
lemma isPauliOp_of_nat (k : ℕ) (s : PauliIndex n) :
    IsPauliOp ((Complex.I ^ k) • pauliString s) :=
  ⟨⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, s, by rw [I_pow_mod]⟩

lemma isPauliOp_iff (A : Op n) :
    IsPauliOp A ↔ ∃ (k : ℕ) (s : PauliIndex n), A = (Complex.I ^ k) • pauliString s :=
  ⟨fun ⟨k, s, h⟩ => ⟨k, s, h⟩, fun ⟨_, _, h⟩ => h ▸ isPauliOp_of_nat _ _⟩

lemma IsPauliOp.mul {A B : Op n} (hA : IsPauliOp A) (hB : IsPauliOp B) : IsPauliOp (A * B) := by
  obtain ⟨k, s, rfl⟩ := hA
  obtain ⟨l, t, rfl⟩ := hB
  rw [smul_mul_smul_comm, pauliString_mul, smul_smul, ← pow_add, ← pow_add]
  exact isPauliOp_of_nat _ _

lemma star_I_pow (k : ℕ) : star (Complex.I ^ k) = Complex.I ^ (3 * k) := by
  have h : star Complex.I = Complex.I ^ 3 := by
    rw [Complex.star_def, Complex.conj_I, pow_succ, Complex.I_sq]
    ring
  rw [star_pow, h, pow_mul]

lemma IsPauliOp.conjTranspose {A : Op n} (hA : IsPauliOp A) : IsPauliOp Aᴴ := by
  obtain ⟨k, s, rfl⟩ := hA
  rw [conjTranspose_smul, pauliString_conjTranspose, star_I_pow]
  exact isPauliOp_of_nat _ _

lemma IsPauliOp.smul_I_pow {A : Op n} (hA : IsPauliOp A) (k : ℕ) :
    IsPauliOp ((Complex.I ^ k) • A) := by
  obtain ⟨l, s, rfl⟩ := hA
  rw [smul_smul, ← pow_add]
  exact isPauliOp_of_nat _ _

lemma isPauliOp_pauliString (s : PauliIndex n) : IsPauliOp (pauliString s) := by
  have h := isPauliOp_of_nat 0 s
  rwa [pow_zero, one_smul] at h

lemma isPauliOp_one : IsPauliOp (1 : Op n) := by
  have h := isPauliOp_pauliString (n := n) fun _ => 0
  rwa [pauliString_zero'] at h

lemma isPauliOp_neg_iff {A : Op n} : IsPauliOp (-A) ↔ IsPauliOp A := by
  have hneg : ∀ B : Op n, -B = Complex.I ^ 2 • B := fun B => by rw [Complex.I_sq]; simp
  constructor
  · intro h
    have h' := IsPauliOp.smul_I_pow h 2
    rwa [← hneg, neg_neg] at h'
  · intro h
    rw [hneg]
    exact h.smul_I_pow 2

/-! ## The elements and the order of `𝒫ₙ` -/

lemma mem_pauliGroup_iff (U : UOp n) : U ∈ pauliGroup n ↔ IsPauliOp (U : Op n) := by
  constructor
  · intro hU
    refine Subgroup.closure_induction (p := fun (x : UOp n) _ => IsPauliOp (x : Op n)) (fun x hx => hx)
      isPauliOp_one (fun _ _ _ _ hx hy => hx.mul hy) (fun _ _ hx => hx.conjTranspose) hU
  · exact fun h => Subgroup.subset_closure h

lemma pU_mem (s : PauliIndex n) : pU s ∈ pauliGroup n :=
  (mem_pauliGroup_iff _).2 (isPauliOp_pauliString s)

lemma I_pow_inj {k l : Fin 4} (h : Complex.I ^ (k : ℕ) = Complex.I ^ (l : ℕ)) : k = l := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases k <;> fin_cases l <;> first
    | rfl
    | (exfalso; norm_num [hI3, Complex.I_sq] at hre; done)
    | (exfalso; norm_num [hI3, Complex.I_sq] at him; done)

/-- Each element of `𝒫ₙ` has a unique pair (phase, string). -/
lemma smul_pauliString_inj {k l : Fin 4} {s t : PauliIndex n}
    (h : (Complex.I ^ (k : ℕ)) • pauliString s = (Complex.I ^ (l : ℕ)) • pauliString t) :
    k = l ∧ s = t := by
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hI : ∀ m : ℕ, Complex.I ^ m ≠ 0 := fun m => pow_ne_zero _ Complex.I_ne_zero
  have htr := congrArg (fun A => (A * pauliString t).trace) h
  simp only [smul_mul_assoc, Matrix.trace_smul, pauliString_trace_mul, smul_eq_mul, ite_true] at htr
  by_cases hst : s = t
  · refine ⟨?_, hst⟩
    rw [ite_eq_left hst] at htr
    have hkl := mul_right_cancel₀ h2 htr
    exact I_pow_inj hkl
  · rw [ite_eq_right hst, mul_zero] at htr
    exact absurd htr.symm (mul_ne_zero (hI _) h2)

lemma smul_pauliString_mem (k : Fin 4) (s : PauliIndex n) :
    (Complex.I ^ (k : ℕ)) • pauliString s ∈ unitaryGroup (Qubits n) ℂ :=
  smul_mem_unitaryGroup (norm_I_pow _) (pauliString_mem_unitaryGroup s)

lemma card_pauliGroup : Nat.card (pauliGroup n) = 4 ^ (n + 1) := by
  let f : Fin 4 × PauliIndex n → pauliGroup n := fun p =>
    ⟨⟨(Complex.I ^ (p.1 : ℕ)) • pauliString p.2, smul_pauliString_mem _ _⟩,
      (mem_pauliGroup_iff _).2 ⟨p.1, p.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨k, s⟩ ⟨l, t⟩ h
      have h' := congrArg (fun U : pauliGroup n => ((U : UOp n) : Op n)) h
      obtain ⟨h1, h2⟩ := smul_pauliString_inj h'
      exact Prod.ext h1 h2
    · rintro ⟨U, hU⟩
      obtain ⟨k, s, h⟩ := (mem_pauliGroup_iff U).1 hU
      exact ⟨(k, s), Subtype.ext (Subtype.ext h.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_prod]
  simp [PauliIndex, pow_succ, mul_comm]

instance : Finite (pauliGroup n) :=
  Nat.finite_of_card_ne_zero (by rw [card_pauliGroup]; positivity)

lemma sq_smul_pauliString (k : Fin 4) (s : PauliIndex n) :
    ((Complex.I ^ (k : ℕ)) • pauliString s) * ((Complex.I ^ (k : ℕ)) • pauliString s) =
      ((-1 : ℂ) ^ (k : ℕ)) • (1 : Op n) := by
  rw [smul_mul_smul_comm, pauliString_mul_self, ← mul_pow, Complex.I_mul_I]

theorem pauliGroup_claim : PauliGroup := fun _ =>
  ⟨mem_pauliGroup_iff, card_pauliGroup, pauliString_comm, pauliString_commute_iff,
    sq_smul_pauliString⟩

/-! ## Strings on one wire -/

/-- `Z` on wire `a`, `I` elsewhere. -/
def zAt (a : Fin n) : PauliIndex n := Function.update (fun _ => 0) a 3

/-- `X` on wire `a`, `I` elsewhere. -/
def xAt (a : Fin n) : PauliIndex n := Function.update (fun _ => 0) a 1

/-- Two strings that overlap on no wire commute, and multiply to their union. -/
lemma pauliString_mul_of_disjoint {s t : PauliIndex n} (h : ∀ j, s j = 0 ∨ t j = 0) :
    pauliString s * pauliString t = pauliString fun j => if s j = 0 then t j else s j := by
  rw [pauliString_mul_prod, pauliString_eq]
  congr 1
  funext j
  by_cases hs : s j = 0
  · rw [hs, ite_eq_left rfl, pauliMat_zero, one_mul]
  · rw [ite_eq_right hs, (h j).resolve_left hs, pauliMat_zero, mul_one]

lemma pauliString_commute_of_disjoint {s t : PauliIndex n} (h : ∀ j, s j = 0 ∨ t j = 0) :
    pauliString s * pauliString t = pauliString t * pauliString s := by
  rw [pauliString_mul_prod, pauliString_mul_prod]
  congr 1
  funext j
  rcases h j with hj | hj <;> rw [hj, pauliMat_zero] <;> simp

/-- The sign of commuting `W_s` past `X` or `Z` on wire `a`. -/
lemma anticommCount_single (s : PauliIndex n) (a : Fin n) (p : Fin 4) :
    anticommCount s (Function.update (fun _ => 0) a p) = if Anticommuting (s a) p then 1 else 0 := by
  rw [anticommCount]
  have hf : (Finset.univ.filter fun j => Anticommuting (s j) ((Function.update (fun _ => 0) a p : PauliIndex n) j)) =
      if Anticommuting (s a) p then {a} else ∅ := by
    ext j
    by_cases hj : j = a
    · subst hj
      by_cases h : Anticommuting (s j) p <;> simp [h]
    · have h0 : ¬ Anticommuting (s j) 0 := fun h => h.2.1 rfl
      by_cases h : Anticommuting (s a) p <;> simp [h, h0, hj]
  rw [hf]
  split_ifs <;> simp

/-- A string that commutes with `X` and `Z` on wire `a` is `I` there. -/
lemma eq_zero_of_commute_xz {s : PauliIndex n} {a : Fin n}
    (hx : pauliString s * pauliString (xAt a) = pauliString (xAt a) * pauliString s)
    (hz : pauliString s * pauliString (zAt a) = pauliString (zAt a) * pauliString s) :
    s a = 0 := by
  have hx' := (pauliString_commute_iff s (xAt a)).1 hx
  have hz' := (pauliString_commute_iff s (zAt a)).1 hz
  rw [xAt, anticommCount_single _ _ _] at hx'
  rw [zAt, anticommCount_single _ _ _] at hz'
  by_contra h0
  generalize s a = p at *
  fin_cases p
  · exact h0 rfl
  · revert hz'
    decide
  · revert hx'
    decide
  · revert hx'
    decide

/-- A string that commutes with `Z` on wire `a` is `I` or `Z` there. -/
lemma of_commute_z {s : PauliIndex n} {a : Fin n}
    (hz : pauliString s * pauliString (zAt a) = pauliString (zAt a) * pauliString s) :
    s a = 0 ∨ s a = 3 := by
  have hz' := (pauliString_commute_iff s (zAt a)).1 hz
  rw [zAt, anticommCount_single _ _ _] at hz'
  generalize s a = p at *
  fin_cases p
  · exact Or.inl rfl
  · revert hz'
    decide
  · revert hz'
    decide
  · exact Or.inr rfl

/-- A string that anticommutes with `Z` on wire `a` is `X` or `Y` there. -/
lemma of_anticommute_z {s : PauliIndex n} {a : Fin n}
    (hz : pauliString s * pauliString (zAt a) = -(pauliString (zAt a) * pauliString s)) :
    s a = 1 ∨ s a = 2 := by
  have hc := of_commute_z (s := s) (a := a)
  by_contra hne
  have hs : s a = 0 ∨ s a = 3 := by
    generalize s a = p at *
    fin_cases p
    · exact Or.inl rfl
    · exact absurd (Or.inl rfl) hne
    · exact absurd (Or.inr rfl) hne
    · exact Or.inr rfl
  have heven : Even (anticommCount s (zAt a)) := by
    rw [zAt, anticommCount_single _ _ _]
    rcases hs with h | h <;> rw [h] <;> decide
  have h2 := (pauliString_commute_iff s (zAt a)).2 heven
  have h3 : pauliString s * pauliString (zAt a) = pauliString (zAt a) * pauliString s := h2
  rw [h3] at hz
  have h4 : (2 : ℂ) • (pauliString (zAt a) * pauliString s) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hz]
    simp
  rw [smul_eq_zero] at h4
  exact pauliString_mul_ne_zero _ _ (h4.resolve_left two_ne_zero)

end

end QCertBench.PAULI
