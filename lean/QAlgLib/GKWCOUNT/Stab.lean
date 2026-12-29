import QAlgLib.GKWCOUNT.Statement
import QAlgLib.PAULI.Theorem1
import QAlgLib.QPE.Run
import QAlgLib.DENSITY.Basic

/-!
# GKWCOUNT, part 1: stabilizer groups of sets of states

GKW24 Definition A.1 (p. 32) for a set of states: `famStab Φ`, the Pauli operators that fix every state
of the family `Φ`. The facts about these groups that the proof of Lemma A.5 (§A.1, pp. 36–37) uses:
* a Clifford unitary `V` sends `Stab({|φ_λ⟩})` into `Stab({V|φ_λ⟩})` by conjugation, so the two groups
  have the same size (`card_famStab_conj`);
* `Stab({|φ_λ⟩|0^k⟩})` consists of the operators `S ⊗ Z(v)` with `S ∈ Stab({|φ_λ⟩})` and `v ∈ {0,1}^k`
  (`famStab_zeros_char`), so it has `2^k` times as many elements (`card_famStab_zeros`).

Local steps: GKW24 uses both facts without proof ("By (90), we also have `log |Stab({|ψ_λ⟩})| = r`";
"`Stab(|φ'_λ⟩|0^{r+m}⟩)` … equals the Pauli `Z` group on the last `r + m` qubits", p. 36).
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open QAlgLib.DENSITY (kron kron_apply kron_mul_kron kron_conjTranspose kron_one_one)
open scoped Kronecker

noncomputable section

variable {n : ℕ} {ι : Type}

/-! ## The group -/

/-- **GKW24 Definition A.1** (p. 32), for a set of states: `Stab({|τ_λ⟩})`, the Pauli operators `P` with
`P|τ_λ⟩ = |τ_λ⟩` for every `λ`. -/
def famStab (Φ : ι → State n) : Subgroup (UOp n) :=
  pauliGroup n ⊓ ⨅ i, stabGroup (Φ i)

lemma mem_famStab {Φ : ι → State n} {U : UOp n} :
    U ∈ famStab Φ ↔ U ∈ pauliGroup n ∧ ∀ i, act (U : Op n) (Φ i) = Φ i := by
  simp only [famStab, Subgroup.mem_inf, Subgroup.mem_iInf, mem_stabGroup]

lemma famStab_le_pauliGroup (Φ : ι → State n) : famStab Φ ≤ pauliGroup n := inf_le_left

lemma famStab_le_stab (Φ : ι → State n) (i : ι) : famStab Φ ≤ pauliStabilizer (Φ i) :=
  fun _ hU => mem_pauliStabilizer.2 ⟨(mem_famStab.1 hU).1, (mem_famStab.1 hU).2 i⟩

instance (Φ : ι → State n) : Finite (famStab Φ) := finite_of_le (famStab_le_pauliGroup Φ)

/-- One state: `famStab` is item PAULI's `pauliStabilizer`. -/
lemma famStab_unit (φ : State n) : famStab (fun _ : Unit => φ) = pauliStabilizer φ := by
  ext U
  rw [mem_famStab, mem_pauliStabilizer]
  exact ⟨fun h => ⟨h.1, h.2 ()⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- Each element is a string with a sign `±1` (GKW24 p. 36: `Stab({|φ_λ⟩})` "is a commutative subgroup of
the Pauli group and does not contain `−I`"; here from one state of the family). -/
lemma famStab_phase {Φ : ι → State n} {i₀ : ι} (h₀ : ‖Φ i₀‖ = 1) {U : UOp n} (hU : U ∈ famStab Φ) :
    ∃ (b : Fin 2) (s : PauliIndex n), (U : Op n) = ((-1 : ℂ) ^ (b : ℕ)) • pauliString s :=
  stab_phase h₀ (famStab_le_stab Φ i₀ hU)

lemma famStab_ne_neg {Φ : ι → State n} {i₀ : ι} (h₀ : ‖Φ i₀‖ = 1) {U : UOp n} (hU : U ∈ famStab Φ) :
    (U : Op n) ≠ -1 :=
  stab_neg h₀ U (famStab_le_stab Φ i₀ hU)

lemma famStab_commute {Φ : ι → State n} {i₀ : ι} (h₀ : ‖Φ i₀‖ = 1) {U V : UOp n}
    (hU : U ∈ famStab Φ) (hV : V ∈ famStab Φ) : U * V = V * U :=
  stab_commute h₀ (famStab_le_stab Φ i₀ hU) (famStab_le_stab Φ i₀ hV)

/-! ## Conjugation by a Clifford unitary -/

lemma act_inv_act (V : UOp n) (φ : State n) : act ((V⁻¹ : UOp n) : Op n) (act (V : Op n) φ) = φ := by
  rw [← act_mul_apply, coe_uInv, uOp_conjTranspose_mul, act_one_apply]

lemma conj_mem_famStab {Φ : ι → State n} {V : UOp n} (hV : V ∈ cliffordGroup n) {U : UOp n}
    (hU : U ∈ famStab Φ) : V * U * V⁻¹ ∈ famStab (fun i => act (V : Op n) (Φ i)) := by
  refine mem_famStab.2 ⟨(mem_cliffordGroup_iff V).1 hV _ (mem_famStab.1 hU).1, fun i => ?_⟩
  show act ((V : Op n) * (U : Op n) * (V : Op n)ᴴ) (act (V : Op n) (Φ i)) = act (V : Op n) (Φ i)
  rw [← act_mul_apply, mul_assoc, mul_assoc, uOp_conjTranspose_mul, mul_one, act_mul_apply,
    (mem_famStab.1 hU).2 i]

lemma card_famStab_le_conj {Φ : ι → State n} {V : UOp n} (hV : V ∈ cliffordGroup n) :
    Nat.card (famStab Φ) ≤ Nat.card (famStab (fun i => act (V : Op n) (Φ i))) := by
  refine Nat.card_le_card_of_injective (fun g => ⟨_, conj_mem_famStab hV g.2⟩) ?_
  intro g g' h
  have h' : V * (g : UOp n) * V⁻¹ = V * (g' : UOp n) * V⁻¹ := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h'))

/-- A Clifford unitary keeps the size of `Stab`. -/
lemma card_famStab_conj {Φ : ι → State n} {V : UOp n} (hV : V ∈ cliffordGroup n) :
    Nat.card (famStab (fun i => act (V : Op n) (Φ i))) = Nat.card (famStab Φ) := by
  refine le_antisymm ?_ (card_famStab_le_conj hV)
  have h := card_famStab_le_conj (Φ := fun i => act (V : Op n) (Φ i)) (inv_mem hV)
  simp only [act_inv_act] at h
  exact h

/-! ## Operators on joined registers -/

/-! `A ⊗ B` is item DENSITY's `kron` (`QAlgLib.DENSITY.kron`, with `kron_apply`, `kron_mul_kron`,
`kron_conjTranspose` and `kron_one_one`); the lemmas below are the ones this item adds. -/

lemma act_kron {p q : ℕ} (A : Op p) (B : Op q) (u : State p) (v : State q) :
    act (kron A B) (tensor u v) = tensor (act A u) (act B v) :=
  act_reindex_kronecker A B u v

lemma kron_smul_left {p q : ℕ} (c : ℂ) (A : Op p) (B : Op q) : kron (c • A) B = c • kron A B := by
  ext x y
  simp only [kron, reindex_apply, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    mul_assoc]

lemma kron_pauliString {p q : ℕ} (s : PauliIndex p) (t : PauliIndex q) :
    kron (pauliString s) (pauliString t) = pauliString (Fin.append s t) :=
  (pauliString_append s t).symm

lemma kron_mem_unitaryGroup {p q : ℕ} {A : Op p} {B : Op q} (hA : A ∈ unitaryGroup (Qubits p) ℂ)
    (hB : B ∈ unitaryGroup (Qubits q) ℂ) : kron A B ∈ unitaryGroup (Qubits (p + q)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, kron_conjTranspose, kron_mul_kron,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hA,
    mem_unitaryGroup_iff.1 hB, kron_one_one]

/-! ## Adding `|0⟩`s -/

/-- `Z(v)`: `Z` on the wires where `v` is `1`, `I` elsewhere. -/
def zStr {k : ℕ} (v : Fin k → Fin 2) : PauliIndex k :=
  fun j => if v j = 1 then 3 else 0

lemma zStr_ZI {k : ℕ} (v : Fin k → Fin 2) : ∀ j, zStr v j = 0 ∨ zStr v j = 3 := by
  intro j
  unfold zStr
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma zStr_injective {k : ℕ} : Function.Injective (zStr (k := k)) := by
  intro v v' h
  funext j
  have h1 := congrFun h j
  unfold zStr at h1
  rcases fin2_cases (v j) with hv | hv <;> rcases fin2_cases (v' j) with hv' | hv' <;>
    simp [hv, hv'] at h1 ⊢

lemma zStr_of_ZI {k : ℕ} {t : PauliIndex k} (ht : ∀ j, t j = 0 ∨ t j = 3) :
    zStr (fun j => if t j = 3 then 1 else 0) = t := by
  funext j
  unfold zStr
  rcases ht j with h | h <;> simp [h]

lemma ketZero_zero (k : ℕ) : ketZero k (fun _ => 0) = 1 := by
  rw [ketZero, ket_apply, ite_eq_left rfl]

/-- A string of `I`, `Z` has `1` at `(0…0, 0…0)`. -/
lemma pauliString_zero_apply {k : ℕ} {t : PauliIndex k} (ht : ∀ j, t j = 0 ∨ t j = 3) :
    pauliString t (fun _ => 0) (fun _ => 0) = 1 := by
  rw [pauliString_diag ht, ite_eq_left rfl]
  exact Finset.prod_eq_one fun j _ => by simp

lemma tensor_ketZero_cancel {k : ℕ} {u u' : State n} (h : tensor u (ketZero k) = tensor u' (ketZero k)) :
    u = u' := by
  ext y
  have h1 := congrArg (fun z : State (n + k) => z (Fin.append y (fun _ => 0))) h
  simp only [QPE.tensor_apply_append, ketZero_zero, mul_one] at h1
  exact h1

/-- `S ⊗ Z(v)` fixes `|φ_λ⟩|0^k⟩` when `S` fixes `|φ_λ⟩`. -/
lemma kron_mem_famStab {Φ : ι → State n} {S : UOp n} (hS : S ∈ famStab Φ) {k : ℕ} (v : Fin k → Fin 2)
    (hU : kron (S : Op n) (pauliString (zStr v)) ∈ unitaryGroup (Qubits (n + k)) ℂ) :
    (⟨_, hU⟩ : UOp (n + k)) ∈ famStab (fun i => tensor (Φ i) (ketZero k)) := by
  refine mem_famStab.2 ⟨?_, fun i => ?_⟩
  · obtain ⟨a, s, hs⟩ := (mem_pauliGroup_iff S).1 (mem_famStab.1 hS).1
    rw [mem_pauliGroup_iff]
    refine ⟨a, Fin.append s (zStr v), ?_⟩
    show kron (S : Op n) (pauliString (zStr v)) = _
    rw [hs, kron_smul_left, kron_pauliString]
  · show act (kron (S : Op n) (pauliString (zStr v))) (tensor (Φ i) (ketZero k)) = tensor (Φ i) (ketZero k)
    rw [act_kron, (mem_famStab.1 hS).2 i, act_string_ketZero (zStr_ZI v)]

/-- **Adding `|0⟩`s** (GKW24 p. 36, used for (102)): every element of `Stab({|φ_λ⟩|0^k⟩})` is
`S ⊗ Z(v)` with `S ∈ Stab({|φ_λ⟩})`. -/
lemma famStab_zeros_char {Φ : ι → State n} {i₀ : ι} (hΦ : ∀ i, ‖Φ i‖ = 1) {k : ℕ} {U : UOp (n + k)}
    (hU : U ∈ famStab (fun i => tensor (Φ i) (ketZero k))) :
    ∃ (S : UOp n) (v : Fin k → Fin 2), S ∈ famStab Φ ∧
      (U : Op (n + k)) = kron (S : Op n) (pauliString (zStr v)) := by
  classical
  have h₀ : ‖tensor (Φ i₀) (ketZero k)‖ = 1 := by rw [norm_tensor, hΦ, ketZero_norm, one_mul]
  obtain ⟨b, w, hw⟩ := famStab_phase (Φ := fun i => tensor (Φ i) (ketZero k)) (i₀ := i₀) h₀ hU
  set s : PauliIndex n := fun j => w (Fin.castAdd k j) with hs
  set t : PauliIndex k := fun j => w (Fin.natAdd n j) with ht
  have hwst : pauliString w = kron (pauliString s) (pauliString t) := by
    rw [kron_pauliString, hs, ht, Fin.append_castAdd_natAdd]
  have hact : ∀ i, ((-1 : ℂ) ^ (b : ℕ)) • tensor (act (pauliString s) (Φ i))
      (act (pauliString t) (ketZero k)) = tensor (Φ i) (ketZero k) := by
    intro i
    have h1 := (mem_famStab.1 hU).2 i
    rwa [hw, hwst, act_smul_apply, act_kron] at h1
  -- `t` is a string of `I` and `Z`: otherwise `|φ_λ⟩|0^k⟩` would be `0` on `|y⟩|0^k⟩` for all `y`
  have htZ : ∀ j, t j = 0 ∨ t j = 3 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj0, hj3⟩ := hcon
    have h00 : act (pauliString t) (ketZero k) (fun _ => 0) = 0 := by
      rw [ketZero, act_ket]
      show pauliString t (fun _ => 0) (fun _ => 0) = 0
      simp only [pauliString, Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      generalize t j = p at hj0 hj3
      fin_cases p <;> simp_all [pauliMat, pauliXMat, pauliYMat]
    apply ne_zero_of_norm (hΦ i₀)
    ext y
    have h1 := congrArg (fun z : State (n + k) => z (Fin.append y (fun _ => 0))) (hact i₀)
    simp only [PiLp.smul_apply, QPE.tensor_apply_append, h00, mul_zero, smul_zero, ketZero_zero,
      mul_one] at h1
    rw [← h1]
    rfl
  have hPt : act (pauliString t) (ketZero k) = ketZero k := act_string_ketZero htZ
  have hSu : ((-1 : ℂ) ^ (b : ℕ)) • pauliString s ∈ unitaryGroup (Qubits n) ℂ :=
    smul_mem_unitaryGroup (by simp) (pauliString_mem_unitaryGroup s)
  refine ⟨⟨_, hSu⟩, fun j => if t j = 3 then 1 else 0, mem_famStab.2 ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [mem_pauliGroup_iff]
    exact isPauliOp_sign_smul (neg_one_pow_eq_or ℂ _) s
  · show act (((-1 : ℂ) ^ (b : ℕ)) • pauliString s) (Φ i) = Φ i
    have h2 := hact i
    rw [hPt, ← tensor_smul_left] at h2
    rw [act_smul_apply]
    exact tensor_ketZero_cancel h2
  · show (U : Op (n + k)) = kron (((-1 : ℂ) ^ (b : ℕ)) • pauliString s) (pauliString (zStr _))
    rw [zStr_of_ZI htZ, kron_smul_left, ← hwst, hw]

/-- **The size of `Stab({|φ_λ⟩|0^k⟩})`**: `2^k |Stab({|φ_λ⟩})|`. -/
lemma card_famStab_zeros {Φ : ι → State n} {i₀ : ι} (hΦ : ∀ i, ‖Φ i‖ = 1) (k : ℕ) :
    Nat.card (famStab (fun i => tensor (Φ i) (ketZero k))) = Nat.card (famStab Φ) * 2 ^ k := by
  classical
  have hmem : ∀ (S : famStab Φ) (v : Fin k → Fin 2),
      kron ((S : UOp n) : Op n) (pauliString (zStr v)) ∈ unitaryGroup (Qubits (n + k)) ℂ :=
    fun S v => kron_mem_unitaryGroup (S : UOp n).2 (pauliString_mem_unitaryGroup _)
  let f : famStab Φ × (Fin k → Fin 2) → famStab (fun i => tensor (Φ i) (ketZero k)) :=
    fun p => ⟨⟨_, hmem p.1 p.2⟩, kron_mem_famStab p.1.2 p.2 _⟩
  have hinj : Function.Injective f := by
    rintro ⟨S, v⟩ ⟨S', v'⟩ h
    have h1 : kron ((S : UOp n) : Op n) (pauliString (zStr v)) =
        kron ((S' : UOp n) : Op n) (pauliString (zStr v')) :=
      congrArg (fun W : famStab (fun i => tensor (Φ i) (ketZero k)) => ((W : UOp (n + k)) : Op (n + k))) h
    have hS : ((S : UOp n) : Op n) = ((S' : UOp n) : Op n) := by
      ext x y
      have h2 := congrFun (congrFun h1 (Fin.append x (fun _ => 0))) (Fin.append y (fun _ => 0))
      rwa [kron_apply, kron_apply, pauliString_zero_apply (zStr_ZI v),
        pauliString_zero_apply (zStr_ZI v'), mul_one, mul_one] at h2
    have hv : v = v' := by
      obtain ⟨x, y, hxy⟩ : ∃ x y, ((S : UOp n) : Op n) x y ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ((S : UOp n) : Op n) = 0 := by
          ext x y
          exact hall x y
        have h3 := uOp_mul_conjTranspose (S : UOp n)
        rw [h0, zero_mul] at h3
        exact zero_ne_one h3
      apply zStr_injective
      apply linearIndependent_pauliString.injective
      ext z w
      have h2 := congrFun (congrFun h1 (Fin.append x z)) (Fin.append y w)
      rw [kron_apply, kron_apply] at h2
      rw [hS] at h2 hxy
      exact mul_left_cancel₀ hxy h2
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext (uOp_ext hS), hv⟩
  have hsurj : Function.Surjective f := by
    intro U
    obtain ⟨S, v, hS, hU⟩ := famStab_zeros_char (i₀ := i₀) hΦ U.2
    exact ⟨⟨⟨S, hS⟩, v⟩, Subtype.ext (uOp_ext hU.symm)⟩
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin k → Fin 2), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end

end QAlgLib.GKWCOUNT
