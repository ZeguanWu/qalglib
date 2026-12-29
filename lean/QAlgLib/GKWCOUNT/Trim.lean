import QAlgLib.GKWCOUNT.FactA6

/-!
# GKWCOUNT, part 1: the proof of Lemma A.5 (GKW24 §A.1, pp. 36–37)

GKW24 Lemma A.5: if `|ψ_λ⟩|0^m⟩ = C'(|φ_λ⟩|0^m⟩)` for every `λ`, with `C'` Clifford, then
`|ψ_λ⟩ = C|φ_λ⟩` for every `λ`, with one `n`-qubit Clifford `C`. The proof follows GKW24 pp. 36–37:

* (100): the normal form of `Stab({|ψ_λ⟩})` (`normal_form`, route P1): a Clifford circuit `C_ψ` such
  that every element of `Stab({C_ψ|ψ_λ⟩})` is a string of `Z`s on the first `r` wires, and each of these
  `Z_j` fixes every `C_ψ|ψ_λ⟩`.
* (101): `C'' = (C_ψ ⊗ I_m) C'`, so `C''(|φ_λ⟩|0^m⟩) = (C_ψ|ψ_λ⟩)|0^m⟩`.
* (102): `C''` conjugates `Z` on the last wire into `Stab({C_ψ|ψ_λ⟩|0^m⟩})`, so to a string `Z(u)` of
  `Z`s on the first `r` wires and the ancillas (`famStab_zeros_char`).
* (103)–(105): the CNOT circuit `D` of `gather` sends `Z(u)` back to `Z` on the last wire, so
  `C''' = D C''` commutes with it, and `D` fixes `C_ψ|ψ_λ⟩|0^m⟩` (`cnotCtrl_fixes`).
* (106)–(107): Fact A.6 (`factA6`) writes `C''' = C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|` with `C₀` Clifford, and
  `C₀` maps `|φ_λ⟩|0^{m−1}⟩` to `(C_ψ|ψ_λ⟩)|0^{m−1}⟩`.
* (108): induction on `m` (`trim`) gives an `n`-qubit Clifford `C̃` with `C̃|φ_λ⟩ = C_ψ|ψ_λ⟩`, and
  `C = C_ψ† C̃` (`lemmaA5`).

GKW24 also puts `Stab({|φ_λ⟩})` in normal form, by a Clifford `C_φ` in (99), and notes that both groups
have `2^r` elements. The argument for (102) uses only the `ψ` side, so the proof below takes `C_φ = I`;
the trimming (102)–(108) is unchanged (`items/GKWCOUNT/AUDIT.md`). The `Z`s of the normal form are on
the first `r` wires and the ancillas are last, so the wires that carry `|0⟩` are the first `r` and the
last `m` (GKW24: the last `r + m`).
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open QAlgLib.DENSITY (kron kron_mul_kron kron_conjTranspose)

noncomputable section

variable {n : ℕ} {ι : Type}

/-! ## `Z` on one wire of a joined register -/

lemma zAt_castAdd {p q : ℕ} (a : Fin p) :
    zAt (Fin.castAdd q a) = Fin.append (zAt a) (fun _ : Fin q => (0 : Fin 4)) := by
  funext j
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [Fin.append_left]
    by_cases h : j' = a
    · rw [h, zAt, zAt, Function.update_self, Function.update_self]
    · have h' : Fin.castAdd q j' ≠ Fin.castAdd q a := fun e =>
        h (Fin.ext (by simpa using congrArg Fin.val e))
      rw [zAt, zAt, Function.update_of_ne h', Function.update_of_ne h]
  · rw [Fin.append_right]
    have h' : Fin.natAdd p j' ≠ Fin.castAdd q a := fun e => by
      have h1 := congrArg Fin.val e
      have h2 := a.isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
    rw [zAt, Function.update_of_ne h']

lemma zAt_natAdd {p q : ℕ} (a : Fin q) :
    zAt (Fin.natAdd p a) = Fin.append (fun _ : Fin p => (0 : Fin 4)) (zAt a) := by
  funext j
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [Fin.append_left]
    have h' : Fin.castAdd q j' ≠ Fin.natAdd p a := fun e => by
      have h1 := congrArg Fin.val e
      have h2 := j'.isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
    rw [zAt, Function.update_of_ne h']
  · rw [Fin.append_right]
    by_cases h : j' = a
    · rw [h, zAt, zAt, Function.update_self, Function.update_self]
    · have h' : Fin.natAdd p j' ≠ Fin.natAdd p a := fun e =>
        h (Fin.ext (by simpa using congrArg Fin.val e))
      rw [zAt, zAt, Function.update_of_ne h', Function.update_of_ne h]

/-- `Z` on a wire of the first register fixes `|u⟩|0^q⟩` when it fixes `|u⟩`. -/
lemma act_zAt_castAdd_tensor {p q : ℕ} {u : State p} {a : Fin p}
    (h : act (pauliString (zAt a)) u = u) :
    act (pauliString (zAt (Fin.castAdd q a))) (tensor u (ketZero q)) = tensor u (ketZero q) := by
  rw [zAt_castAdd, ← kron_pauliString, act_kron, h, pauliString_zero', act_one_apply]

/-- `Z` on an ancilla fixes `|u⟩|0^q⟩`. -/
lemma act_zAt_natAdd_tensor {p q : ℕ} (u : State p) (a : Fin q) :
    act (pauliString (zAt (Fin.natAdd p a))) (tensor u (ketZero q)) = tensor u (ketZero q) := by
  rw [zAt_natAdd, ← kron_pauliString, act_kron, pauliString_zero', act_one_apply,
    act_string_ketZero (zAt_ZI a)]

/-! ## `|0⟩`s -/

lemma ketZero_succ (m : ℕ) : tensor (ketZero m) (ketZero 1) = ketZero (m + 1) := by
  rw [ketZero, ketZero, ketZero, tensor_ket]
  congr 1
  funext j
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> simp

lemma tensor_ketZero_zero (u : State n) : tensor u (ketZero 0) = u := by
  ext z
  have h1 : ketZero 0 (fun j => z (Fin.natAdd n j)) = 1 := by
    rw [ketZero, ket_apply, ite_eq_left (funext fun j => j.elim0)]
  exact (congrArg (fun t => u (fun i => z (Fin.castAdd 0 i)) * t) h1).trans (mul_one _)

/-- `C ⊗ I` is Clifford when `C` is. -/
lemma kron_clifford_one {p q : ℕ} {V : UOp p} (hV : V ∈ cliffordGroup p) :
    (⟨kron (V : Op p) (1 : Op q), kron_mem_unitaryGroup V.2 (one_mem _)⟩ : UOp (p + q)) ∈
      cliffordGroup (p + q) := by
  refine mem_cliffordGroup_of_strings fun w => ?_
  show IsPauliOp (kron (V : Op p) (1 : Op q) * pauliString w * (kron (V : Op p) (1 : Op q))ᴴ)
  obtain ⟨c, t, hc, ht⟩ := clifford_conj_string hV (fun j => w (Fin.castAdd q j))
  have hw : pauliString w = kron (pauliString fun j => w (Fin.castAdd q j))
      (pauliString fun j => w (Fin.natAdd p j)) := by
    rw [kron_pauliString, Fin.append_castAdd_natAdd]
  rw [hw, kron_conjTranspose, kron_mul_kron, kron_mul_kron, conjTranspose_one, one_mul, mul_one, ht,
    kron_smul_left, kron_pauliString]
  exact isPauliOp_sign_smul hc _

/-! ## The string `Z(u)` of (102) -/

/-- `Z(u)` for `u = (maskStr r b, zStr v)` is a string of `I`s and `Z`s. -/
lemma append_mask_ZI (r : ℕ) (b : Fin n → Fin 2) {k : ℕ} (v : Fin k → Fin 2) :
    ∀ j, Fin.append (maskStr r b) (zStr v) j = 0 ∨ Fin.append (maskStr r b) (zStr v) j = 3 := by
  intro j
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rw [Fin.append_left]
    unfold maskStr
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [Fin.append_right]
    exact zStr_ZI v j'

/-- `Z(u)` acts only on the first `r` wires and the ancillas. -/
lemma append_mask_support (r : ℕ) (b : Fin n → Fin 2) {k : ℕ} (v : Fin k → Fin 2) :
    ∀ j : Fin (n + k), Fin.append (maskStr r b) (zStr v) j ≠ 0 → (j : ℕ) < r ∨ n ≤ (j : ℕ) := by
  intro j
  refine Fin.addCases (fun j' hj => ?_) (fun j' _ => ?_) j
  · left
    rw [Fin.append_left] at hj
    unfold maskStr at hj
    split_ifs at hj with h
    · simpa using h.1
    · exact absurd rfl hj
  · right
    simp

/-! ## Trimming the ancillas, (102)–(108) -/

/-- **Trimming the ancillas** (GKW24 pp. 36–37, (102)–(108)). If `η` is in normal form (every element
of `Stab({|η_λ⟩})` is a string of `Z`s on the first `r` wires, each of which fixes every `|η_λ⟩`) and a
Clifford `C` on `n + m` qubits maps `|ξ_λ⟩|0^m⟩` to `|η_λ⟩|0^m⟩`, then an `n`-qubit Clifford maps
`|ξ_λ⟩` to `|η_λ⟩`. Each step removes the last ancilla: (102)–(105) make `C` commute with `Z` on the
last wire, and Fact A.6 gives (106)–(107). -/
lemma trim {ξ η : ι → State n} (i₀ : ι) (hη : ∀ i, ‖η i‖ = 1) {r : ℕ}
    (hZ : ∀ j : Fin n, (j : ℕ) < r → ∀ i, act (pauliString (zAt j)) (η i) = η i)
    (hmask : ∀ U ∈ famStab η, ∃ b : Fin n → Fin 2, (U : Op n) = pauliString (maskStr r b)) :
    ∀ (m : ℕ) (C : UOp (n + m)), C ∈ cliffordGroup (n + m) →
      (∀ i, tensor (η i) (ketZero m) = act (C : Op (n + m)) (tensor (ξ i) (ketZero m))) →
      ∃ C₀ ∈ cliffordGroup n, ∀ i, η i = act (C₀ : Op n) (ξ i) := by
  intro m
  induction m with
  | zero =>
    intro C hC h
    refine ⟨C, hC, fun i => ?_⟩
    have h1 := h i
    rw [tensor_ketZero_zero, tensor_ketZero_zero] at h1
    exact h1
  | succ m ih =>
    intro C hC h
    -- (102): `Z` on the last wire fixes every `|ξ_λ⟩|0^{m+1}⟩`, so `C Z C†` lies in
    -- `Stab({|η_λ⟩|0^{m+1}⟩})`
    have hZL : pU (zAt (Fin.natAdd n (Fin.last m))) ∈ famStab (fun i => tensor (ξ i) (ketZero (m + 1))) :=
      mem_famStab.2 ⟨pU_mem _, fun i => act_zAt_natAdd_tensor (ξ i) (Fin.last m)⟩
    have hmem : C * pU (zAt (Fin.natAdd n (Fin.last m))) * C⁻¹ ∈
        famStab (fun i => tensor (η i) (ketZero (m + 1))) := by
      have h1 := conj_mem_famStab hC hZL
      have hfam : (fun i => act (C : Op (n + (m + 1))) (tensor (ξ i) (ketZero (m + 1)))) =
          fun i => tensor (η i) (ketZero (m + 1)) := funext fun i => (h i).symm
      rw [hfam] at h1
      exact h1
    obtain ⟨S, v, hS, hSv⟩ := famStab_zeros_char (i₀ := i₀) hη hmem
    obtain ⟨b, hb⟩ := hmask S hS
    have hCu : (C : Op (n + (m + 1))) * pauliString (zAt (Fin.natAdd n (Fin.last m))) *
        (C : Op (n + (m + 1)))ᴴ = pauliString (Fin.append (maskStr r b) (zStr v)) := by
      have h1 := hSv
      rw [coe_uMul, coe_uMul, coe_uInv, coe_pU, hb, kron_pauliString] at h1
      exact h1
    -- `Z(u) ≠ I`, since `Z` on the last wire is not `I`
    have hne : ∃ j, Fin.append (maskStr r b) (zStr v) j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : Fin.append (maskStr r b) (zStr v) = fun _ => 0 := funext hcon
      have h1 : (C : Op (n + (m + 1))) * pauliString (zAt (Fin.natAdd n (Fin.last m))) *
          (C : Op (n + (m + 1)))ᴴ = 1 := by
        rw [hCu, h0, pauliString_zero']
      have h2 : pauliString (zAt (Fin.natAdd n (Fin.last m))) = (1 : Op (n + (m + 1))) := by
        calc pauliString (zAt (Fin.natAdd n (Fin.last m)))
            = (C : Op (n + (m + 1)))ᴴ * ((C : Op (n + (m + 1))) *
                pauliString (zAt (Fin.natAdd n (Fin.last m))) * (C : Op (n + (m + 1)))ᴴ) *
                (C : Op (n + (m + 1))) := by
              rw [← mul_assoc, ← mul_assoc, uOp_conjTranspose_mul, one_mul, mul_assoc,
                uOp_conjTranspose_mul, mul_one]
          _ = 1 := by rw [h1, mul_one, uOp_conjTranspose_mul]
      obtain ⟨j, hj⟩ := zAt_ne_zero (Fin.natAdd n (Fin.last m))
      exact hj (congrFun (linearIndependent_pauliString.injective (h2.trans pauliString_zero'.symm)) j)
    -- (103): the CNOT circuit `D`, with its controls on the wires that carry `|0⟩`
    obtain ⟨D, hDW, hDmaps⟩ := gather (W := fun a : Fin (n + (m + 1)) => (a : ℕ) < r ∨ n ≤ (a : ℕ))
      (L := Fin.natAdd n (Fin.last m)) (Or.inr (Nat.le_add_right n m)) _ (append_mask_ZI r b v)
      (append_mask_support r b v) hne
    have hD' : cliffordOp D * pauliString (Fin.append (maskStr r b) (zStr v)) * (cliffordOp D)ᴴ =
        (1 : ℂ) • pauliString (zAt (Fin.natAdd n (Fin.last m))) := hDmaps
    -- every `Z_a` on a wire that carries `|0⟩` fixes `|η_λ⟩|0^{m+1}⟩`
    have hv : ∀ i (a : Fin (n + (m + 1))), ((a : ℕ) < r ∨ n ≤ (a : ℕ)) →
        act (pauliString (zAt a)) (tensor (η i) (ketZero (m + 1))) = tensor (η i) (ketZero (m + 1)) := by
      intro i a
      refine Fin.addCases (fun a' ha => ?_) (fun a' _ => act_zAt_natAdd_tensor (η i) a') a
      have ha' : (a' : ℕ) < r := by
        rcases ha with h1 | h1
        · simpa using h1
        · have h2 := a'.isLt
          simp only [Fin.val_castAdd] at h1
          omega
      exact act_zAt_castAdd_tensor (hZ a' ha' i)
    -- `C''' = D C''`
    obtain ⟨X, hX⟩ : ∃ X : UOp (n + (m + 1)), X = uC D * C := ⟨_, rfl⟩
    have hXc : X ∈ cliffordGroup (n + (m + 1)) := by
      rw [hX]
      exact mul_mem (uC_mem D) hC
    -- (103)–(104): `C'''` commutes with `Z` on the last wire
    have hconj : (X : Op (n + (m + 1))) * pauliString (zAt (Fin.natAdd n (Fin.last m))) *
        (X : Op (n + (m + 1)))ᴴ = pauliString (zAt (Fin.natAdd n (Fin.last m))) := by
      calc (X : Op (n + (m + 1))) * pauliString (zAt (Fin.natAdd n (Fin.last m))) *
            (X : Op (n + (m + 1)))ᴴ
          = cliffordOp D * ((C : Op (n + (m + 1))) * pauliString (zAt (Fin.natAdd n (Fin.last m))) *
              (C : Op (n + (m + 1)))ᴴ) * (cliffordOp D)ᴴ := by
            rw [hX]
            simp only [coe_uMul, coe_uC, conjTranspose_mul, mul_assoc]
        _ = pauliString (zAt (Fin.natAdd n (Fin.last m))) := by rw [hCu, hD', one_smul]
    have hcomm : (X : Op (n + (m + 1))) * pauliString (zAt (Fin.natAdd n (Fin.last m))) =
        pauliString (zAt (Fin.natAdd n (Fin.last m))) * (X : Op (n + (m + 1))) := by
      calc (X : Op (n + (m + 1))) * pauliString (zAt (Fin.natAdd n (Fin.last m)))
          = (X : Op (n + (m + 1))) * pauliString (zAt (Fin.natAdd n (Fin.last m))) *
              ((X : Op (n + (m + 1)))ᴴ * (X : Op (n + (m + 1)))) := by
            rw [uOp_conjTranspose_mul, mul_one]
        _ = pauliString (zAt (Fin.natAdd n (Fin.last m))) * (X : Op (n + (m + 1))) := by
            rw [← mul_assoc, hconj]
    -- (105): `C'''` still maps `|ξ_λ⟩|0^{m+1}⟩` to `|η_λ⟩|0^{m+1}⟩`
    have hfix : ∀ i, tensor (η i) (ketZero (m + 1)) =
        act (X : Op (n + (m + 1))) (tensor (ξ i) (ketZero (m + 1))) := by
      intro i
      rw [hX, coe_uMul, act_mul_apply, ← h i, coe_uC]
      exact (cnotCtrl_fixes (hv i) D hDW).symm
    -- (106): Fact A.6
    obtain ⟨C₀, hC₀, C₁, hblock⟩ := factA6 (n + m) X hXc hcomm
    -- (107): `C₀` maps `|ξ_λ⟩|0^m⟩` to `|η_λ⟩|0^m⟩`
    have key : ∀ i, tensor (tensor (η i) (ketZero m)) (ketZero 1) =
        tensor (act (C₀ : Op (n + m)) (tensor (ξ i) (ketZero m))) (ketZero 1) := by
      intro i
      rw [← act_blockLast_zero (C₀ : Op (n + m)) C₁, ← hblock, tensor_assoc_one, tensor_assoc_one,
        ketZero_succ]
      exact hfix i
    exact ih C₀ hC₀ fun i => tensor_ketZero_cancel (key i)

end

end QAlgLib.GKWCOUNT
