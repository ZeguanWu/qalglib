import QCertBench.DYSONSIM.Realize
import QCertBench.OAA2D.Basic

/-!
# DYSONSIM: the compression gadget, LW18 Lemma 13

Registers: one control qubit `g`, the counters `b` and `c`, and the wires `A + S` of the unitaries `V_j`
(`A` their ancillas, `S` the rest). The label `|l⟩_b|c⟩_c` is `Fin.append l c`.

* `decP`: `ADD†`, the decrement modulo `2^n` on labels; `toNat_decP_iter`;
* `permT`: `g ⊕= p(l, c)`, the computed control of `CC-U_k` (p. 26: "a single duplication of the control
  registers");
* `permA`: `ADD_ca` of (B4), a permutation of the labels;
* `stepZ V`: one step of Fig. 2, `ADD_ca (CC-V)`, and `act_stepZ`, its action;
* `Bad j`: failed branches, on which `c` is not `0` and has been decremented at most `j` times. They need
  no control on `c` to stay failed (issue DSIM-11);
* `run_good`: the induction along Fig. 2 and (B5);
* `inner_run`: **Lemma 13 (B2)**, as matrix elements.
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped InnerProductSpace

noncomputable section

/-! ## The decrement -/

section Dec

variable {n : ℕ}

lemma mod_dec {N a : ℕ} (ha : a < N) : ((a + N - 1) % N + 1) % N = a := by
  rw [Nat.mod_add_mod]
  have : a + N - 1 + 1 = a + N := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma mod_inc {N a : ℕ} (ha : a < N) : ((a + 1) % N + N - 1) % N = a := by
  have hN : 0 < N := by omega
  by_cases h : a + 1 < N
  · rw [Nat.mod_eq_of_lt h]
    have : a + 1 + N - 1 = a + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have : a + 1 = N := by omega
    rw [this, Nat.mod_self]
    have h2 : 0 + N - 1 = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

/-- The labels as numbers. -/
def natEquiv (n : ℕ) : Qubits n ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun x => ⟨toNat x, toNat_lt x⟩)
    ⟨fun x y h => toNat_bijOn.injOn (Set.mem_univ x) (Set.mem_univ y) (congrArg Fin.val h),
      fun m => by
        obtain ⟨x, -, hx⟩ := (toNat_bijOn (n := n)).surjOn m.isLt
        exact ⟨x, Fin.ext hx⟩⟩

@[simp] lemma natEquiv_val (x : Qubits n) : (natEquiv n x : ℕ) = toNat x :=
  rfl

/-- The label of a number. -/
def labelOf (n m : ℕ) (hm : m < 2 ^ n) : Qubits n :=
  (natEquiv n).symm ⟨m, hm⟩

@[simp] lemma toNat_labelOf {m : ℕ} (hm : m < 2 ^ n) : toNat (labelOf n m hm) = m := by
  rw [labelOf, ← natEquiv_val, Equiv.apply_symm_apply]

lemma toNat_inj {x y : Qubits n} (h : toNat x = toNat y) : x = y :=
  toNat_bijOn.injOn (Set.mem_univ x) (Set.mem_univ y) h

lemma toNat_zero : toNat (0 : Qubits n) = 0 := by
  show (∑ ℓ : Fin n, (((0 : Qubits n) ℓ : Fin 2) : ℕ) * 2 ^ (n - 1 - (ℓ : ℕ))) = 0
  simp

/-- `|l⟩ ↦ |l − 1 mod 2^n⟩`: `ADD†` of (B4). -/
def decP (n : ℕ) : Equiv.Perm (Qubits n) where
  toFun x := labelOf n ((toNat x + 2 ^ n - 1) % 2 ^ n) (Nat.mod_lt _ (by positivity))
  invFun x := labelOf n ((toNat x + 1) % 2 ^ n) (Nat.mod_lt _ (by positivity))
  left_inv x := by
    apply toNat_inj
    simp only [toNat_labelOf]
    exact mod_dec (toNat_lt x)
  right_inv x := by
    apply toNat_inj
    simp only [toNat_labelOf]
    exact mod_inc (toNat_lt x)

lemma toNat_decP (x : Qubits n) : toNat (decP n x) = (toNat x + 2 ^ n - 1) % 2 ^ n :=
  toNat_labelOf _

/-- The decrement, iterated up to `2^n` times. -/
lemma toNat_decP_iter (x : Qubits n) {i : ℕ} (hi : i ≤ 2 ^ n) :
    toNat ((decP n)^[i] x) = (toNat x + 2 ^ n - i) % 2 ^ n := by
  induction i with
  | zero =>
    have : toNat x + 2 ^ n - 0 = toNat x + 2 ^ n := rfl
    rw [Function.iterate_zero, id, this, Nat.add_mod_right, Nat.mod_eq_of_lt (toNat_lt x)]
  | succ i ih =>
    rw [Function.iterate_succ_apply', toNat_decP, ih (by omega)]
    have h : (toNat x + 2 ^ n - i) % 2 ^ n + 2 ^ n - 1 = (toNat x + 2 ^ n - i) % 2 ^ n + (2 ^ n - 1) := by
      have : 0 < 2 ^ n := by positivity
      omega
    rw [h, Nat.mod_add_mod]
    have h2 : toNat x + 2 ^ n - i + (2 ^ n - 1) = toNat x + 2 ^ n - (i + 1) + 2 ^ n := by
      have := toNat_lt x
      have : 0 < 2 ^ n := by positivity
      omega
    rw [h2, Nat.add_mod_right]

end Dec

/-! ## Registers -/

variable {nb nc A S : ℕ}

/-- The tuple of a label. -/
abbrev Tup (nb nc A S : ℕ) : Type :=
  Qubits 1 × ((Qubits nb × Qubits nc) × (Qubits A × Qubits S))

/-- The label of a tuple. -/
def tupEquiv (nb nc A S : ℕ) : Tup nb nc A S ≃ Qubits (1 + ((nb + nc) + (A + S))) :=
  (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Fin.appendEquiv nb nc) (Fin.appendEquiv A S) |>.trans
      (Fin.appendEquiv (nb + nc) (A + S)))).trans (Fin.appendEquiv 1 _)

lemma tupEquiv_apply (g : Qubits 1) (l : Qubits nb) (c : Qubits nc) (α : Qubits A) (y : Qubits S) :
    tupEquiv nb nc A S (g, ((l, c), (α, y))) =
      Fin.append g (Fin.append (Fin.append l c) (Fin.append α y)) :=
  rfl

/-- A permutation of the tuples, as a permutation of the labels. -/
def liftPerm (ρ : Equiv.Perm (Tup nb nc A S)) : Equiv.Perm (Qubits (1 + ((nb + nc) + (A + S)))) :=
  (tupEquiv nb nc A S).symm.trans (ρ.trans (tupEquiv nb nc A S))

/-- `|b⟩_g |l⟩_b |c⟩_c |φ⟩`. -/
def J (b : Fin 2) (l : Qubits nb) (c : Qubits nc) (φ : State (A + S)) :
    State (1 + ((nb + nc) + (A + S))) :=
  tensor (ket ![b]) (tensor (ket (Fin.append l c)) φ)

lemma J_ket (b : Fin 2) (l : Qubits nb) (c : Qubits nc) (α : Qubits A) (y : Qubits S) :
    J b l c (ket (Fin.append α y)) = ket (tupEquiv nb nc A S (![b], ((l, c), (α, y)))) := by
  rw [J, tensor_ket, tensor_ket, tupEquiv_apply]

lemma J_add (b : Fin 2) (l : Qubits nb) (c : Qubits nc) (φ χ : State (A + S)) :
    J b l c (φ + χ) = J b l c φ + J b l c χ := by
  ext z
  simp [J, tensor_apply, mul_add]

lemma J_smul (b : Fin 2) (l : Qubits nb) (c : Qubits nc) (a : ℂ) (φ : State (A + S)) :
    J b l c (a • φ) = a • J b l c φ := by
  rw [J, tensor_smul_right, tensor_smul_right]
  rfl

lemma J_zero (b : Fin 2) (l : Qubits nb) (c : Qubits nc) :
    J b l c (0 : State (A + S)) = 0 := by
  ext z
  simp [J, tensor_apply]

/-- `|b⟩|l⟩|c⟩` as a linear map of `φ`. -/
def Jmap (b : Fin 2) (l : Qubits nb) (c : Qubits nc) :
    State (A + S) →ₗ[ℂ] State (1 + ((nb + nc) + (A + S))) where
  toFun := J b l c
  map_add' := J_add b l c
  map_smul' := J_smul b l c

/-- Two linear maps of `φ` that agree on the basis `|α⟩|y⟩` agree. -/
lemma linear_ext_ket {E : Type*} [AddCommGroup E] [Module ℂ E] {L₁ L₂ : State (A + S) →ₗ[ℂ] E}
    (h : ∀ α y, L₁ (ket (Fin.append α y)) = L₂ (ket (Fin.append α y))) (φ : State (A + S)) :
    L₁ φ = L₂ φ := by
  rw [← UNCOMPUTE.sum_smul_ket φ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, map_smul]
  obtain ⟨⟨α, y⟩, rfl⟩ := (Fin.appendEquiv A S).surjective z
  rw [show Fin.appendEquiv A S (α, y) = Fin.append α y from rfl, h]

/-- A permutation that keeps `φ` as a spectator. -/
lemma act_liftPerm_J {ρ : Equiv.Perm (Tup nb nc A S)} {b b' : Fin 2} {l l' : Qubits nb} {c c' : Qubits nc}
    (h : ∀ α y, ρ (![b], ((l, c), (α, y))) = (![b'], ((l', c'), (α, y)))) (φ : State (A + S)) :
    act (permOp (liftPerm ρ)) (J b l c φ) = J b' l' c' φ := by
  have key := linear_ext_ket (L₁ := (act (permOp (liftPerm ρ))).toLinearMap ∘ₗ Jmap b l c)
    (L₂ := Jmap b' l' c') (fun α y => by
      show act (permOp (liftPerm ρ)) (J b l c (ket (Fin.append α y))) = J b' l' c' (ket (Fin.append α y))
      rw [J_ket, J_ket, act_permOp_ket]
      congr 1
      show tupEquiv _ _ _ _ (ρ ((tupEquiv _ _ _ _).symm _)) = _
      rw [Equiv.symm_apply_apply, h]) φ
  exact key

/-! ## The computed control and `ADD_ca` -/

/-- `g ⊕= p(l, c)`. -/
def permT (p : Qubits nb → Qubits nc → Bool) : Equiv.Perm (Tup nb nc A S) :=
  Function.Involutive.toPerm
    (fun t => (![t.1 0 + if p t.2.1.1 t.2.1.2 then 1 else 0], t.2))
    (by
      intro t
      obtain ⟨g, r⟩ := t
      have hadd : ∀ a b : Fin 2, a + b + b = a := by decide
      refine Prod.ext ?_ rfl
      show ![(![g 0 + _] : Qubits 1) 0 + _] = g
      funext i
      rw [Subsingleton.elim i 0]
      exact hadd _ _)

/-- `ADD_ca` of (B4): decrement `l_b` if the `A` register is `0`, and `l_c` otherwise. -/
def permA (db : Equiv.Perm (Qubits nb)) (dc : Equiv.Perm (Qubits nc)) : Equiv.Perm (Tup nb nc A S) where
  toFun t := (t.1, ((if t.2.2.1 = 0 then db t.2.1.1 else t.2.1.1,
    if t.2.2.1 = 0 then t.2.1.2 else dc t.2.1.2), t.2.2))
  invFun t := (t.1, ((if t.2.2.1 = 0 then db.symm t.2.1.1 else t.2.1.1,
    if t.2.2.1 = 0 then t.2.1.2 else dc.symm t.2.1.2), t.2.2))
  left_inv t := by
    obtain ⟨g, ⟨l, c⟩, α, y⟩ := t
    by_cases h : α = 0 <;> simp [h]
  right_inv t := by
    obtain ⟨g, ⟨l, c⟩, α, y⟩ := t
    by_cases h : α = 0 <;> simp [h]

/-- A permutation of `b` alone: the final `ADD_b^K`. -/
def permB (ρ : Equiv.Perm (Qubits nb)) : Equiv.Perm (Tup nb nc A S) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.prodCongr ρ (Equiv.refl _)) (Equiv.refl _))

lemma act_permT (p : Qubits nb → Qubits nc → Bool) (b : Fin 2) (l : Qubits nb) (c : Qubits nc)
    (φ : State (A + S)) :
    act (permOp (liftPerm (permT p))) (J b l c φ) =
      J (b + if p l c then 1 else 0) l c φ :=
  act_liftPerm_J (fun _ _ => rfl) φ

lemma act_permB (ρ : Equiv.Perm (Qubits nb)) (b : Fin 2) (l : Qubits nb) (c : Qubits nc)
    (φ : State (A + S)) :
    act (permOp (liftPerm (permB (nc := nc) (A := A) (S := S) ρ))) (J b l c φ) = J b (ρ l) c φ :=
  act_liftPerm_J (fun _ _ => rfl) φ

lemma act_zeroProj_ket (α : Qubits A) (y : Qubits S) :
    act (zeroProj A S) (ket (Fin.append α y)) =
      if α = 0 then ket (Fin.append α y) else 0 := by
  rw [← tensor_ket, OAA2D.act_zeroProj]
  by_cases h : α = 0
  · subst h
    rw [OAA2D.down_tensor, if_pos rfl]
  · have hd : OAA2D.down (tensor (ket α) (ket y)) = (0 : State S) := by
      ext x
      simp only [QUBITIZATION.mv_apply, PiLp.zero_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z = Fin.append 0 x
      · subst hz
        have : (Fin.append (0 : Qubits A) x : Qubits (A + S)) ≠ Fin.append α y := fun hc => h (by
          funext i
          have := congrFun hc (Fin.castAdd S i)
          rw [Fin.append_left, Fin.append_left] at this
          exact this.symm)
        rw [tensor_ket, ket_apply, if_neg this, mul_zero]
      · have : (zeroIn A S)ᴴ x z = 0 := by
          rw [conjTranspose_apply, zeroIn_apply, if_neg hz]
          simp
        show (zeroIn A S)ᴴ x z * _ = 0
        rw [this, zero_mul]
    rw [hd, if_neg h]
    ext z
    simp [tensor_apply]

/-- **`ADD_ca` on `|b⟩|l⟩|c⟩|φ⟩`**: the part of `φ` with `A = 0` decrements `l`, the rest decrements `c`. -/
lemma act_permA (db : Equiv.Perm (Qubits nb)) (dc : Equiv.Perm (Qubits nc)) (b : Fin 2) (l : Qubits nb)
    (c : Qubits nc) (φ : State (A + S)) :
    act (permOp (liftPerm (permA (A := A) (S := S) db dc))) (J b l c φ) =
      J b (db l) c (act (zeroProj A S) φ) + J b l (dc c) (φ - act (zeroProj A S) φ) := by
  let L₁ : State (A + S) →ₗ[ℂ] State (1 + ((nb + nc) + (A + S))) :=
    (act (permOp (liftPerm (permA (A := A) (S := S) db dc)))).toLinearMap ∘ₗ Jmap b l c
  let L₂ : State (A + S) →ₗ[ℂ] State (1 + ((nb + nc) + (A + S))) :=
    (Jmap b (db l) c) ∘ₗ (act (zeroProj A S)).toLinearMap +
      (Jmap b l (dc c)) ∘ₗ (LinearMap.id - (act (zeroProj A S)).toLinearMap)
  have key : L₁ φ = L₂ φ := linear_ext_ket (fun α y => by
    show act (permOp (liftPerm (permA (A := A) (S := S) db dc))) (J b l c (ket (Fin.append α y))) =
      J b (db l) c (act (zeroProj A S) (ket (Fin.append α y))) +
        J b l (dc c) (ket (Fin.append α y) - act (zeroProj A S) (ket (Fin.append α y)))
    rw [act_zeroProj_ket]
    by_cases h : α = 0
    · rw [if_pos h, sub_self, J_zero, add_zero, J_ket, J_ket, act_permOp_ket]
      congr 1
      show tupEquiv _ _ _ _ (permA db dc ((tupEquiv _ _ _ _).symm _)) = _
      rw [Equiv.symm_apply_apply]
      simp [permA, h]
    · rw [if_neg h, sub_zero, J_zero, zero_add, J_ket, J_ket, act_permOp_ket]
      congr 1
      show tupEquiv _ _ _ _ (permA db dc ((tupEquiv _ _ _ _).symm _)) = _
      rw [Equiv.symm_apply_apply]
      simp [permA, h]) φ
  exact key

/-! ## One step of Fig. 2 -/

/-- One step of Fig. 2 for the unitary `V`: `ADD_ca (CC-V)`, with `CC-V` from the computed control. -/
def stepZ (p : Qubits nb → Qubits nc → Bool) (db : Equiv.Perm (Qubits nb)) (dc : Equiv.Perm (Qubits nc))
    (V : Op (A + S)) : Op (1 + ((nb + nc) + (A + S))) :=
  permOp (liftPerm (permA db dc)) * permOp (liftPerm (permT p)) *
    controlled (embed (Fin.natAddEmb (nb + nc)) V) * permOp (liftPerm (permT p))

/-- What `CC-V` does to `φ`. -/
def ccW (p : Bool) (V : Op (A + S)) (φ : State (A + S)) : State (A + S) :=
  if p then act V φ else φ

/-- **One step of Fig. 2.** -/
theorem act_stepZ (p : Qubits nb → Qubits nc → Bool) (db : Equiv.Perm (Qubits nb))
    (dc : Equiv.Perm (Qubits nc)) (V : Op (A + S)) (l : Qubits nb) (c : Qubits nc) (φ : State (A + S)) :
    act (stepZ p db dc V) (J 0 l c φ) =
      J 0 (db l) c (act (zeroProj A S) (ccW (p l c) V φ)) +
        J 0 l (dc c) (ccW (p l c) V φ - act (zeroProj A S) (ccW (p l c) V φ)) := by
  have hctrl : act (controlled (embed (Fin.natAddEmb (nb + nc)) V))
      (J (0 + if p l c then 1 else 0) l c φ) =
      J (0 + if p l c then 1 else 0) l c (ccW (p l c) V φ) := by
    rw [J, act_controlled_tensor, J]
    congr 1
    by_cases h : p l c
    · simp only [h, if_true, ccW]
      show act (embed (Fin.natAddEmb (nb + nc)) V ^ ((0 + 1 : Fin 2) : ℕ)) _ = _
      simp only [zero_add, Fin.val_one, pow_one]
      rw [AE.act_embed_natAdd]
    · simp only [h, ccW]
      simp [act_one]
  rw [stepZ, AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, act_permT, hctrl, act_permT]
  have hb : (0 + (if p l c then (1 : Fin 2) else 0) + if p l c then 1 else 0) = 0 := by
    by_cases h : p l c <;> simp [h]
  rw [hb, act_permA]

/-! ## Failed branches -/

/-- The value of `c` on a branch that failed in the first `j` steps: not `0`, and at most `j` below `2^n`. -/
def BadC (n j : ℕ) (c : Qubits n) : Prop :=
  toNat c ≠ 0 ∧ 2 ^ n ≤ toNat c + j

/-- The failed branches after `j` steps. -/
def Bad (nb nc A S j : ℕ) : Submodule ℂ (State (1 + ((nb + nc) + (A + S)))) :=
  Submodule.span ℂ {v | ∃ (l : Qubits nb) (c : Qubits nc) (ξ : State (A + S)), BadC nc j c ∧ v = J 0 l c ξ}

lemma J_mem_Bad {j : ℕ} (l : Qubits nb) {c : Qubits nc} (ξ : State (A + S)) (h : BadC nc j c) :
    J 0 l c ξ ∈ Bad nb nc A S j :=
  Submodule.subset_span ⟨l, c, ξ, h, rfl⟩

lemma BadC_mono {n j : ℕ} {c : Qubits n} (h : BadC n j c) : BadC n (j + 1) c :=
  ⟨h.1, by have := h.2; omega⟩

lemma BadC_dec {n j : ℕ} {c : Qubits n} (hj : j + 1 < 2 ^ n) (h : BadC n j c) :
    BadC n (j + 1) (decP n c) := by
  have hlt := toNat_lt c
  have ht : toNat (decP n c) = toNat c - 1 := by
    rw [toNat_decP]
    have e : toNat c + 2 ^ n - 1 = toNat c - 1 + 2 ^ n := by
      have := h.1
      omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h1 := h.1
  have h2 := h.2
  refine ⟨?_, ?_⟩
  · rw [ht]
    omega
  · rw [ht]
    omega

lemma BadC_dec_zero {n j : ℕ} (hj : j + 1 < 2 ^ n) : BadC n (j + 1) (decP n 0) := by
  have h0 : 0 < 2 ^ n := by positivity
  have ht : toNat (decP n (0 : Qubits n)) = 2 ^ n - 1 := by
    rw [toNat_decP, toNat_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩ <;> rw [ht] <;> omega

section Run

variable (p : Qubits nb → Qubits nc → Bool) (db : Equiv.Perm (Qubits nb)) (V : ℕ → Op (A + S))

/-- A step keeps failed branches failed: `c` only goes down. -/
lemma stepZ_Bad {j : ℕ} (hj : j + 1 < 2 ^ nc) {v : State (1 + ((nb + nc) + (A + S)))}
    (hv : v ∈ Bad nb nc A S j) (W : Op (A + S)) :
    act (stepZ p db (decP nc) W) v ∈ Bad nb nc A S (j + 1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, c, ξ, hc, rfl⟩ := hv
    rw [act_stepZ]
    exact Submodule.add_mem _ (J_mem_Bad _ _ (BadC_mono hc)) (J_mem_Bad _ _ (BadC_dec hj hc))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- The steps, in time order. -/
def Zprod : ℕ → Op (1 + ((nb + nc) + (A + S)))
  | 0 => 1
  | j + 1 => stepZ p db (decP nc) (V j) * Zprod j

/-- `H_{min(j,m)} ⋯ H_1 χ`, with `H_{i+1} = block (V i)`: the product of (B2) after `j` steps, when the
control is on exactly for the first `m` steps. -/
def pH (m : ℕ) (χ : State S) : ℕ → State S
  | 0 => χ
  | j + 1 => if j < m then act (block (V j)) (pH m χ j) else pH m χ j

/-- **The induction along Fig. 2 and (B5).** The control is on for the first `m` steps of the branch without
failures. After `j` steps that branch is `|l − j⟩_b |0⟩_c |0⟩_a (H_{min(j,m)} ⋯ H_1 χ)`, and the rest has failed. -/
theorem run_good (L : Qubits nb) (m K : ℕ) (hK : K < 2 ^ nc)
    (hp : ∀ j < K, p (db^[j] L) 0 = decide (j < m)) (χ : State S) :
    ∀ j ≤ K, ∃ bad ∈ Bad nb nc A S j,
      act (Zprod p db V j) (J 0 L 0 (tensor (ket 0) χ)) =
        J 0 (db^[j] L) 0 (tensor (ket 0) (pH V m χ j)) + bad := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    simp [Zprod, pH, act_one]
  | succ j ih =>
    intro hj
    obtain ⟨bad, hbad, h⟩ := ih (by omega)
    have hj2 : j + 1 < 2 ^ nc := by omega
    have hZ : act (Zprod p db V (j + 1)) (J 0 L 0 (tensor (ket 0) χ)) =
        act (stepZ p db (decP nc) (V j)) (J 0 (db^[j] L) 0 (tensor (ket 0) (pH V m χ j))) +
          act (stepZ p db (decP nc) (V j)) bad := by
      show act (stepZ p db (decP nc) (V j) * Zprod p db V j) _ = _
      rw [AA.act_mul_apply, h, map_add]
    have hbad' := stepZ_Bad p db hj2 hbad (V j)
    rw [hZ, act_stepZ, hp j (by omega)]
    set χj := pH V m χ j with hχj
    set W := ccW (decide (j < m)) (V j) (tensor (ket 0) χj) with hW
    have hP : act (zeroProj A S) W = tensor (ket 0) (pH V m χ (j + 1)) := by
      show _ = tensor (ket 0) (if j < m then act (block (V j)) (pH V m χ j) else pH V m χ j)
      by_cases hc : j < m
      · simp only [hW, ccW, hc, decide_true, if_true]
        rw [OAA2D.act_zeroProj, ← OAA2D.act_block]
      · simp only [hW, ccW, hc, decide_false, if_false, Bool.false_eq_true]
        rw [OAA2D.act_zeroProj, OAA2D.down_tensor]
    rw [hP, Function.iterate_succ_apply']
    refine ⟨J 0 (db^[j] L) (decP nc 0) (W - tensor (ket 0) (pH V m χ (j + 1))) + _,
      Submodule.add_mem _ (J_mem_Bad _ _ (BadC_dec_zero hj2)) hbad', ?_⟩
    exact add_assoc _ _ _

/-- A failed branch is orthogonal to `c = 0`. -/
lemma inner_J_Bad {j : ℕ} (l' : Qubits nb) (ξ' : State (A + S)) {v : State (1 + ((nb + nc) + (A + S)))}
    (hv : v ∈ Bad nb nc A S j) : ⟪J 0 l' (0 : Qubits nc) ξ', v⟫_ℂ = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, c, ξ, hc, rfl⟩ := hv
    have : (Fin.append l' (0 : Qubits nc) : Qubits (nb + nc)) ≠ Fin.append l c := fun h => hc.1 (by
      have : (0 : Qubits nc) = c := by
        funext i
        have := congrFun h (Fin.natAdd nb i)
        rwa [Fin.append_right, Fin.append_right] at this
      rw [← this, toNat_zero])
    rw [J, J, QUBITIZATION.inner_tensor, QUBITIZATION.inner_tensor, UNCOMPUTE.inner_ket_ket,
      UNCOMPUTE.inner_ket_ket, if_neg this]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- `permB` keeps failed branches failed. -/
lemma permB_Bad {j : ℕ} (ρ : Equiv.Perm (Qubits nb)) {v : State (1 + ((nb + nc) + (A + S)))}
    (hv : v ∈ Bad nb nc A S j) :
    act (permOp (liftPerm (permB (nc := nc) (A := A) (S := S) ρ))) v ∈ Bad nb nc A S j := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, c, ξ, hc, rfl⟩ := hv
    rw [act_permB]
    exact J_mem_Bad _ _ hc
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- `DYS_K`: the steps of Fig. 2, then `ADD_b^K`. -/
def dysOp (K : ℕ) : Op (1 + ((nb + nc) + (A + S))) :=
  permOp (liftPerm (permB ((db ^ K)⁻¹))) * Zprod p db V K

/-- **LW18 Lemma 13, (B2)**, as matrix elements of `DYS_K`: on `|L⟩_b`, whose control is on for `m` steps,
`(⟨L'|⟨0|_c⟨0|_a) DYS_K (|L⟩|0⟩_c|0⟩_a) = δ_{LL'} H_{min(K,m)} ⋯ H_1`. -/
theorem inner_run (L L' : Qubits nb) (m K : ℕ) (hK : K < 2 ^ nc)
    (hp : ∀ j < K, p (db^[j] L) 0 = decide (j < m)) (χ' χ : State S) :
    ⟪J 0 L' (0 : Qubits nc) (tensor (ket 0) χ'),
        act (dysOp p db V K) (J 0 L 0 (tensor (ket 0) χ))⟫_ℂ =
      (if L' = L then 1 else 0) * ⟪χ', pH V m χ K⟫_ℂ := by
  obtain ⟨bad, hbad, h⟩ := run_good p db V L m K hK hp χ K le_rfl
  rw [dysOp, AA.act_mul_apply, h, map_add, act_permB, inner_add_right,
    inner_J_Bad L' _ (permB_Bad _ hbad), add_zero]
  have hL : (db ^ K)⁻¹ (db^[K] L) = L := by
    rw [Equiv.Perm.iterate_eq_pow]
    simp
  rw [hL, J, J, QUBITIZATION.inner_tensor, QUBITIZATION.inner_tensor, QUBITIZATION.inner_tensor,
    UNCOMPUTE.inner_ket_ket, UNCOMPUTE.inner_ket_ket, UNCOMPUTE.inner_ket_ket, if_pos rfl, if_pos rfl]
  by_cases hL' : L' = L
  · subst hL'
    simp
  · have : (Fin.append L' (0 : Qubits nc) : Qubits (nb + nc)) ≠ Fin.append L 0 := fun hc => hL' (by
      funext i
      have := congrFun hc (Fin.castAdd nc i)
      rwa [Fin.append_left, Fin.append_left] at this)
    simp [this, hL']

end Run

end

end QCertBench.DYSONSIM
