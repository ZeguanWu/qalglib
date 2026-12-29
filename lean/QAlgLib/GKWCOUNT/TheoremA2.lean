import QAlgLib.GKWCOUNT.LemmaA4
import QAlgLib.GKWCOUNT.LemmaA5
import QAlgLib.CTADAPTIVE.Post

/-!
# GKWCOUNT, part 2: Theorem A.2 and Lemma 4.8

GKW24 (arXiv:2411.04790v3) Theorem A.2 (p. 33) with its proof (pp. 35–36), and Lemma 4.8 (p. 25) from
Theorem A.2 by the first remark after it (p. 33).

* (91) is item `CTADAPTIVE`'s `eq60`; (92) with Items 2 and 3 is Lemma A.4 (`lemmaA4`).
* (93)–(95): `|Stab({|ψ_λ⟩|0^t⟩|0^a⟩})| = 2^{t+a} |Stab({|ψ_λ⟩})|` and
  `|Stab({|φ_λ⟩|T⟩^{⊗t}|0^a⟩})| ≥ 2^a |Stab({|φ_λ⟩})|` (part 1's `card_famStab_zeros`, and
  `card_famStab_le_tensor` for the magic states). The sizes are powers of `2` (`card_famStab_pow`,
  from part 1's normal form), so (95) reads `r_φ + c ≤ r_ψ + t`.
* (96)–(97): `Q_j` commutes with `Z` on each ancilla, so it is `I` or `Z` there
  (`string_ZI_of_comm`), and `A_c ⋯ A_1 (|ρ⟩|0^a⟩) = (M_c ⋯ M_1 |ρ⟩) ⊗ |0^a⟩`
  (`act_mProd_tensor_zero`).
* (98): Lemma A.5 (part 1's `lemmaA5`) for the states `z_λ M_c ⋯ M_1 |φ_λ⟩|T⟩^{⊗t}`, where `z_λ` is
  the factor of (92).
* Padding with dummy `P = I` (`mProd_pad`): `I + I = 2I`, and the factor goes into the `∝`.
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI QAlgLib.CTADAPTIVE
open QAlgLib.DENSITY (kron kron_apply)

noncomputable section

variable {ι : Type}

/-! ## Sizes of stabilizer groups -/

/-- The size of `Stab` of a non-empty set of states is a power of `2`, `2^r` with `r ≤ n`
(GKW24 p. 36: `r = log |Stab({|φ_λ⟩})|`), from the normal form of part 1. -/
lemma card_famStab_pow {n : ℕ} {Φ : ι → State n} (hΦ : ∀ i, ‖Φ i‖ = 1) (i₀ : ι) :
    ∃ r, r ≤ n ∧ Nat.card (famStab Φ) = 2 ^ r := by
  obtain ⟨r, C, hr, hZ, hmask⟩ := normal_form hΦ i₀
  refine ⟨r, hr, ?_⟩
  rw [← card_famStab_conj (Φ := Φ) (uC_mem C), coe_uC]
  exact card_famStab_normal hr hZ hmask

/-- `S ↦ S ⊗ I` embeds `Stab({|Φ_λ⟩})` in `Stab({|Φ_λ⟩|w_λ⟩})`. -/
lemma card_famStab_le_tensor {p q : ℕ} (Φ : ι → State p) (w : ι → State q) :
    Nat.card (famStab Φ) ≤ Nat.card (famStab fun i => tensor (Φ i) (w i)) := by
  have hmem : ∀ S : famStab Φ,
      kron ((S : UOp p) : Op p) (1 : Op q) ∈ unitaryGroup (Qubits (p + q)) ℂ :=
    fun S => kron_mem_unitaryGroup (S : UOp p).2 (one_mem _)
  have hst : ∀ S : famStab Φ,
      (⟨_, hmem S⟩ : UOp (p + q)) ∈ famStab fun i => tensor (Φ i) (w i) := by
    intro S
    refine mem_famStab.2 ⟨?_, fun i => ?_⟩
    · obtain ⟨k, s, hs⟩ := (mem_pauliGroup_iff (S : UOp p)).1 (mem_famStab.1 S.2).1
      rw [mem_pauliGroup_iff]
      refine ⟨k, Fin.append s fun _ => 0, ?_⟩
      show kron ((S : UOp p) : Op p) (1 : Op q) = _
      rw [hs, kron_smul_left, show (1 : Op q) = pauliString fun _ => 0 from pauliString_zero'.symm,
        kron_pauliString]
    · show act (kron ((S : UOp p) : Op p) (1 : Op q)) (tensor (Φ i) (w i)) = tensor (Φ i) (w i)
      rw [act_kron, (mem_famStab.1 S.2).2 i, act_one_apply]
  refine Nat.card_le_card_of_injective (fun S => ⟨⟨_, hmem S⟩, hst S⟩) ?_
  intro S S' h
  have h1 : kron ((S : UOp p) : Op p) (1 : Op q) = kron ((S' : UOp p) : Op p) (1 : Op q) :=
    congrArg (fun W : famStab (fun i => tensor (Φ i) (w i)) => ((W : UOp (p + q)) : Op (p + q))) h
  refine Subtype.ext (uOp_ext ?_)
  ext x y
  have h2 := congrFun (congrFun h1 (Fin.append x fun _ => 0)) (Fin.append y fun _ => 0)
  simp only [kron_apply, Matrix.one_apply_eq, mul_one] at h2
  exact h2

/-! ## (96)–(97) -/

/-- A Hermitian Pauli operator that commutes with `Z` on wire `w` is `I` or `Z` there (used for
(96)). -/
lemma string_ZI_of_comm {N : ℕ} {Q : HermPauli N} {w : Fin N}
    (h : Q.op * pauliString (zAt w) = pauliString (zAt w) * Q.op) :
    Q.string w = 0 ∨ Q.string w = 3 := by
  have hcomm := pauliString_comm Q.string (zAt w)
  have hn : anticommCount Q.string (zAt w) = if Anticommuting (Q.string w) 3 then 1 else 0 := by
    rw [zAt, anticommCount_single]
  have hA : ¬ Anticommuting (Q.string w) 3 := by
    intro hA
    rw [hn, ite_eq_left hA, pow_one, neg_one_smul] at hcomm
    refine anticomm_ne_comm (herm_mul_self Q) (pauliString_mul_self _) ?_ h
    show (-1 : ℂ) ^ (Q.sign : ℕ) • pauliString Q.string * pauliString (zAt w) =
      -(pauliString (zAt w) * ((-1 : ℂ) ^ (Q.sign : ℕ) • pauliString Q.string))
    rw [smul_mul_assoc, hcomm, mul_smul_comm, smul_neg]
  revert hA
  generalize Q.string w = x
  revert x
  decide

/-- `P_j` of (96): the first `p` wires of `Q_j = P_j ⊗ Z(v_j)`. -/
def restrictHerm {p q : ℕ} (Q : HermPauli (p + q)) : HermPauli p :=
  ⟨Q.sign, fun j => Q.string (Fin.castAdd q j)⟩

/-- `Q (|u⟩|0^q⟩) = (P|u⟩) ⊗ |0^q⟩` when `Q = P ⊗ Z(v)`. -/
lemma act_herm_tensor_zero {p q : ℕ} (Q : HermPauli (p + q))
    (hQ : ∀ k : Fin q, Q.string (Fin.natAdd p k) = 0 ∨ Q.string (Fin.natAdd p k) = 3) (u : State p) :
    act Q.op (tensor u (ketZero q)) = tensor (act (restrictHerm Q).op u) (ketZero q) := by
  have hs : pauliString Q.string = kron (pauliString fun j => Q.string (Fin.castAdd q j))
      (pauliString fun k => Q.string (Fin.natAdd p k)) := by
    rw [kron_pauliString, Fin.append_castAdd_natAdd]
  have hr : (restrictHerm Q).op =
      (-1 : ℂ) ^ (Q.sign : ℕ) • pauliString fun j => Q.string (Fin.castAdd q j) := rfl
  rw [hr, HermPauli.op, act_smul_apply, act_smul_apply, hs, act_kron,
    act_string_ketZero (s := fun k => Q.string (Fin.natAdd p k)) hQ, tensor_smul_left]

/-- **(97)**: `A_j (|u⟩|0^q⟩) = (M_j|u⟩) ⊗ |0^q⟩`. -/
lemma act_one_add_herm_tensor_zero {p q : ℕ} (Q : HermPauli (p + q))
    (hQ : ∀ k : Fin q, Q.string (Fin.natAdd p k) = 0 ∨ Q.string (Fin.natAdd p k) = 3) (u : State p) :
    act (1 + Q.op) (tensor u (ketZero q)) = tensor (act (1 + (restrictHerm Q).op) u) (ketZero q) := by
  rw [act_add, act_add, _root_.add_apply, _root_.add_apply, act_one_apply, act_one_apply,
    act_herm_tensor_zero Q hQ, tensor_add_left]

/-- (97) for the product: `A_c ⋯ A_1 (|u⟩|0^q⟩) = (M_c ⋯ M_1 |u⟩) ⊗ |0^q⟩`. -/
lemma act_mProd_tensor_zero {p q : ℕ} : ∀ (c : ℕ) (Q : Fin c → HermPauli (p + q)),
    (∀ j k, (Q j).string (Fin.natAdd p k) = 0 ∨ (Q j).string (Fin.natAdd p k) = 3) →
    ∀ u : State p, act (mProd c Q) (tensor u (ketZero q)) =
      tensor (act (mProd c fun j => restrictHerm (Q j)) u) (ketZero q)
  | 0, _, _, u => by
    show act 1 (tensor u (ketZero q)) = tensor (act 1 u) (ketZero q)
    rw [act_one_apply, act_one_apply]
  | c + 1, Q, hQ, u => by
    show act ((1 + (Q (Fin.last c)).op) * mProd c fun j => Q j.castSucc) (tensor u (ketZero q)) =
      tensor (act ((1 + (restrictHerm (Q (Fin.last c))).op) *
        mProd c fun j => restrictHerm (Q j.castSucc)) u) (ketZero q)
    rw [act_mul_apply, act_mul_apply,
      act_mProd_tensor_zero c (fun j => Q j.castSucc) (fun j => hQ _) u,
      act_one_add_herm_tensor_zero _ (hQ _)]

/-! ## Padding with `P = I` -/

/-- The Hermitian Pauli operator `I`. -/
def idHerm (N : ℕ) : HermPauli N := ⟨0, fun _ => 0⟩

lemma idHerm_op (N : ℕ) : (idHerm N).op = 1 := by
  show (-1 : ℂ) ^ ((0 : Fin 2) : ℕ) • pauliString (fun _ : Fin N => (0 : Fin 4)) = 1
  rw [pauliString_zero', Fin.val_zero, pow_zero, one_smul]

/-- **Padding with dummy `P = I`** (GKW24 p. 36): `d` more factors `I + I = 2I`. -/
lemma mProd_pad {N c : ℕ} (P : Fin c → HermPauli N) :
    ∀ d : ℕ, ∃ P' : Fin (c + d) → HermPauli N, mProd (c + d) P' = (2 : ℂ) ^ d • mProd c P
  | 0 => ⟨P, by rw [pow_zero, one_smul]; rfl⟩
  | d + 1 => by
    obtain ⟨P', h⟩ := mProd_pad P d
    refine ⟨Fin.snoc P' (idHerm N), ?_⟩
    show mProd (c + d + 1) (Fin.snoc P' (idHerm N)) = _
    rw [mProd_snoc, h, idHerm_op, mul_smul_comm, one_add_one_eq_two, two_mul, ← two_smul ℂ,
      smul_smul, pow_succ]

lemma logb_two_pow (k : ℕ) : Real.logb 2 (((2 ^ k : ℕ) : ℝ)) = k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ## Theorem A.2 -/

/-- **GKW24 Theorem A.2** (p. 33; proof pp. 35–36). -/
theorem theoremA2 : TheoremA2 := by
  intro n t a 𝒞 ι φ ψ hφ hψ hmaps
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · -- the empty set: both groups are the Pauli group, so `c = t`, and only padding is left
    have hst : stabFam φ = stabFam ψ := by
      rw [stabFam, stabFam, iInf_of_empty, iInf_of_empty]
    refine ⟨t, 1, fun _ => idHerm (n + t), one_mem _, ?_, fun i => isEmptyElim i⟩
    rw [hst]
    ring
  · -- (91): item `CTADAPTIVE`'s `eq60`
    obtain ⟨C, R, h91⟩ := eq60 n t a 𝒞.numPost 𝒞 rfl
    have hT : ∀ i, ‖tensor (φ i) (magic t)‖ = 1 := fun i => by
      rw [norm_tensor, hφ i, norm_magic, one_mul]
    have hψ0 : ∀ i, ‖tensor (ψ i) (ketZero t)‖ = 1 := fun i => by
      rw [norm_tensor, hψ i, ketZero_norm, one_mul]
    have hρ : ∀ i, ‖tensor (tensor (φ i) (magic t)) (ketZero a)‖ = 1 := fun i => by
      rw [norm_tensor, hT i, ketZero_norm, one_mul]
    have hτ : ∀ i, ‖tensor (tensor (ψ i) (ketZero t)) (ketZero a)‖ = 1 := fun i => by
      rw [norm_tensor, hψ0 i, ketZero_norm, one_mul]
    -- (92), with Items 2 and 3: Lemma A.4
    obtain ⟨c, C', Q, -, hC', h92, hI2, hI3⟩ := lemmaA4 (n + t + a) 𝒞.numPost
      (fun i => tensor (tensor (φ i) (magic t)) (ketZero a))
      (fun i => tensor (tensor (ψ i) (ketZero t)) (ketZero a)) C R hρ hτ
      (fun i => h91 (φ i) (ψ i) (hφ i) (hψ i) (hmaps i))
    -- (93)–(95), with `|Stab({|φ_λ⟩})| = 2^{r_φ}` and `|Stab({|ψ_λ⟩})| = 2^{r_ψ}`
    obtain ⟨rφ, -, hrφ⟩ := card_famStab_pow hφ i₀
    obtain ⟨rψ, -, hrψ⟩ := card_famStab_pow hψ i₀
    have hzφ : Nat.card (famStab fun i => tensor (tensor (φ i) (magic t)) (ketZero a)) =
        Nat.card (famStab fun i => tensor (φ i) (magic t)) * 2 ^ a :=
      card_famStab_zeros (i₀ := i₀) hT a
    have hzψ : Nat.card (famStab fun i => tensor (tensor (ψ i) (ketZero t)) (ketZero a)) =
        Nat.card (famStab fun i => tensor (ψ i) (ketZero t)) * 2 ^ a :=
      card_famStab_zeros (i₀ := i₀) hψ0 a
    have hzψ' : Nat.card (famStab fun i => tensor (ψ i) (ketZero t)) = Nat.card (famStab ψ) * 2 ^ t :=
      card_famStab_zeros (i₀ := i₀) hψ t
    have hTφ : Nat.card (famStab φ) ≤ Nat.card (famStab fun i => tensor (φ i) (magic t)) :=
      card_famStab_le_tensor φ fun _ => magic t
    have hle : rφ + c ≤ rψ + t := by
      have h1 : 2 ^ (rφ + c) * 2 ^ a ≤ 2 ^ (rψ + t) * 2 ^ a := by
        calc 2 ^ (rφ + c) * 2 ^ a = Nat.card (famStab φ) * 2 ^ a * 2 ^ c := by rw [hrφ]; ring
          _ ≤ Nat.card (famStab fun i => tensor (φ i) (magic t)) * 2 ^ a * 2 ^ c :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hTφ)
          _ = Nat.card (stabFam fun i => tensor (tensor (φ i) (magic t)) (ketZero a)) * 2 ^ c := by
            rw [stabFam_eq, hzφ]
          _ ≤ Nat.card (stabFam fun i => tensor (tensor (ψ i) (ketZero t)) (ketZero a)) := hI3
          _ = 2 ^ (rψ + t) * 2 ^ a := by
            rw [stabFam_eq, hzψ, hzψ', hrψ]
            ring
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (Nat.le_of_mul_le_mul_right h1 (by positivity))
    -- (96): every `Q_j` is `I` or `Z` on the ancillas
    have hZI : ∀ (j : Fin c) (k : Fin a), (Q j).string (Fin.natAdd (n + t) k) = 0 ∨
        (Q j).string (Fin.natAdd (n + t) k) = 3 := by
      intro j k
      refine string_ZI_of_comm ((hI2 j).2 (pU (zAt (Fin.natAdd (n + t) k)))
        (Subgroup.mem_sup_left (mem_famStab.2 ⟨pU_mem _, fun i => ?_⟩)))
      exact act_zAt_natAdd_tensor (tensor (φ i) (magic t)) k
    -- (97)
    choose z hz using h92
    have h97 : ∀ i, tensor (tensor (ψ i) (ketZero t)) (ketZero a) =
        act (C' : Op (n + t + a)) (tensor (z i • act (mProd c fun j => restrictHerm (Q j))
          (tensor (φ i) (magic t))) (ketZero a)) := by
      intro i
      rw [hz i, act_mul_apply, act_mProd_tensor_zero c Q hZI, tensor_smul_left, map_smul]
    -- (98): Lemma A.5
    have hφ' : ∀ i, ‖z i • act (mProd c fun j => restrictHerm (Q j)) (tensor (φ i) (magic t))‖ = 1 := by
      intro i
      have h1 := congrArg norm (h97 i)
      rw [hτ i, uOp_act_norm, norm_tensor, ketZero_norm, mul_one] at h1
      exact h1.symm
    obtain ⟨C₁, hC₁, h98⟩ := lemmaA5 (n + t) a
      (fun i => z i • act (mProd c fun j => restrictHerm (Q j)) (tensor (φ i) (magic t)))
      (fun i => tensor (ψ i) (ketZero t)) C' hC' hφ' hψ0 h97
    -- padding with `P = I` up to `c + d = t − r_φ + r_ψ` factors
    obtain ⟨P', hP'⟩ := mProd_pad (fun j => restrictHerm (Q j)) (rψ + t - (rφ + c))
    refine ⟨c + (rψ + t - (rφ + c)), C₁, P', hC₁, ?_, fun i => ?_⟩
    · rw [stabFam_eq, stabFam_eq, hrφ, hrψ, logb_two_pow, logb_two_pow, Nat.cast_add,
        Nat.cast_sub hle]
      push_cast
      ring
    · refine ⟨z i * ((2 : ℂ) ^ (rψ + t - (rφ + c)))⁻¹, ?_⟩
      have h2 : (2 : ℂ) ^ (rψ + t - (rφ + c)) ≠ 0 := pow_ne_zero _ two_ne_zero
      show tensor (ψ i) (ketZero t) = _
      rw [h98 i, map_smul, hP', mul_smul_comm, act_smul_apply, smul_smul, mul_assoc,
        inv_mul_cancel₀ h2, mul_one, act_mul_apply]

/-! ## Lemma 4.8 -/

/-- **GKW24 Lemma 4.8** (p. 25), from Theorem A.2 by the first remark after it (p. 33):
`|Stab(|0^n⟩)| = 2^n ≥ |Stab(|φ⟩)|`, so `c ≤ t`, and dummy `P = I` pad the product to `t`
factors. -/
theorem lemma48 : Lemma48 := by
  intro n t a 𝒞 φ hφ hmaps
  obtain ⟨c, C, P, hC, hc, h⟩ := theoremA2 n t a 𝒞 (fun _ : Unit => ket (0 : Qubits n))
    (fun _ => φ) (fun _ => norm_ket _) (fun _ => hφ) (fun _ => hmaps)
  obtain ⟨r, hr, hcard⟩ := card_famStab_pow (Φ := fun _ : Unit => φ) (fun _ => hφ) ()
  have h0 : Nat.card (stabFam fun _ : Unit => ket (0 : Qubits n)) = 2 ^ n := by
    rw [stabFam_eq, famStab_unit]
    exact (measRun_card (MeasRun.init (n := n))).2
  have hct : c + n = t + r := by
    rw [h0, stabFam_eq, hcard, logb_two_pow, logb_two_pow] at hc
    have h1 : (c : ℝ) + n = t + r := by linarith
    exact_mod_cast h1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ t by omega)
  obtain ⟨P', hP'⟩ := mProd_pad P d
  obtain ⟨z, hz⟩ := h ()
  refine ⟨C, P', hC, z * ((2 : ℂ) ^ d)⁻¹, ?_⟩
  rw [hz, hP', mul_smul_comm, act_smul_apply, smul_smul, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]

end

end QAlgLib.GKWCOUNT
