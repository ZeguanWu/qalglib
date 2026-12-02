import QCertBench.LATTICEUNIV.Statement
import QCertBench.VREG.Sites

/-!
# LATTICEUNIV: composing deterministic LOCC protocols

Item UNIVRESOURCE's protocols, composed:
* `ends_smul`, `ends_of_smul`: a protocol that ends in `|φ⟩` from `|ψ⟩` also does from `c|ψ⟩`, and ends in `|φ⟩` when
  it ends in `c|φ⟩`.
* `graft P Q`: `Q` after every branch of `P`; valid, of the `σ_y`/`σ_z` form, and of depth at most the sum when `P`
  and `Q` are.
* `liftP e P`: a protocol on the qubits `Fin n` run on the qubits `e(Fin n)` of `Fin N`; it ends in `pad e φ` from
  `pad e χ` when `P` ends in `φ` from `χ` (`pad_onSite`: `A^{e a} (pad e χ) = pad e (A^a χ)`).
* `pad_pad`: `pad e₁ (pad e₂ φ) = pad (e₂.trans e₁) φ`, so `≥_LOCC` is transitive, with the depths added
  (`compose`).
* `unode`, `uchain`: one-outcome nodes applying a local unitary, one site after another.
-/

namespace QCertBench.LATTICEUNIV

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.UNIVRESOURCE

noncomputable section

section General

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Scalars -/

theorem ends_smul : ∀ (P : Protocol V) (ψ φ : VState V), P.Ends ψ φ → ∀ c : ℂ, P.Ends (c • ψ) φ
  | .done, _, _, ⟨c', h⟩, c => ⟨c * c', by rw [h, smul_smul]⟩
  | .meas _ _ _ next, ψ, φ, h, c => fun j => by
      rw [map_smul]
      exact ends_smul (next j) _ φ (h j) c

theorem ends_of_smul : ∀ (P : Protocol V) (ψ φ : VState V) (c : ℂ), P.Ends ψ (c • φ) → P.Ends ψ φ
  | .done, _, _, c, ⟨c', h⟩ => ⟨c' * c, by rw [h, smul_smul]⟩
  | .meas _ _ _ next, _, φ, c, h => fun j => ends_of_smul (next j) _ φ c (h j)

/-! ## Grafting -/

/-- `Q` after every branch of `P`. -/
def graft : Protocol V → Protocol V → Protocol V
  | .done, Q => Q
  | .meas a k M next, Q => .meas a k M fun j => graft (next j) Q

omit [Fintype V] [DecidableEq V] in
theorem valid_graft : ∀ P Q : Protocol V, P.Valid → Q.Valid → (graft P Q).Valid
  | .done, _, _, hQ => hQ
  | .meas _ _ _ next, Q, ⟨hM, hn⟩, hQ => ⟨hM, fun j => valid_graft (next j) Q (hn j) hQ⟩

omit [Fintype V] [DecidableEq V] in
theorem pauli_graft : ∀ P Q : Protocol V, IsPauliYZ P → IsPauliYZ Q → IsPauliYZ (graft P Q)
  | .done, _, _, hQ => hQ
  | .meas _ _ _ next, Q, ⟨hM, hn⟩, hQ => ⟨hM, fun j => pauli_graft (next j) Q (hn j) hQ⟩

theorem ends_graft : ∀ (P Q : Protocol V) (ψ χ φ : VState V), P.Ends ψ χ → Q.Ends χ φ →
    (graft P Q).Ends ψ φ
  | .done, Q, _, χ, φ, ⟨c, h⟩, hQ => by
      show Q.Ends _ φ
      rw [h]
      exact ends_smul Q χ φ hQ c
  | .meas _ _ _ next, Q, _, χ, φ, h, hQ => fun j => ends_graft (next j) Q _ χ φ (h j) hQ

omit [Fintype V] [DecidableEq V] in
theorem depth_graft : ∀ P Q : Protocol V, pdepth (graft P Q) ≤ pdepth P + pdepth Q
  | .done, Q => by simp [graft, pdepth]
  | .meas _ _ _ next, Q => by
      simp only [graft, pdepth]
      have : (Finset.univ.sup fun j => pdepth (graft (next j) Q)) ≤
          (Finset.univ.sup fun j => pdepth (next j)) + pdepth Q :=
        Finset.sup_le fun j _ => (depth_graft (next j) Q).trans
          (Nat.add_le_add_right (Finset.le_sup (f := fun j => pdepth (next j)) (Finset.mem_univ j)) _)
      omega

/-! ## One-outcome nodes -/

/-- A one-outcome node: the local unitary `U` on the qubit `a`, then `P`. -/
def unode (a : V) (U : Matrix (Fin 2) (Fin 2) ℂ) (P : Protocol V) : Protocol V :=
  .meas a 1 (fun _ => U) fun _ => P

/-- The local unitaries `U b` on the qubits of `l`, one after another, then `P`. -/
def uchain (U : V → Matrix (Fin 2) (Fin 2) ℂ) : List V → Protocol V → Protocol V
  | [], P => P
  | b :: l, P => unode b (U b) (uchain U l P)

lemma isMeasurement_unitary {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    LOCC.IsMeasurement (fun _ : Fin 1 => U) := by
  unfold LOCC.IsMeasurement
  rw [Fin.sum_univ_one]
  exact (Matrix.mem_unitaryGroup_iff').1 hU

omit [Fintype V] [DecidableEq V] in
theorem valid_uchain (U : V → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ b, U b ∈ unitaryGroup (Fin 2) ℂ) :
    ∀ (l : List V) (P : Protocol V), P.Valid → (uchain U l P).Valid
  | [], _, hP => hP
  | b :: l, P, hP => ⟨isMeasurement_unitary (hU b), fun _ => valid_uchain U hU l P hP⟩

omit [Fintype V] [DecidableEq V] in
theorem pauli_uchain (U : V → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ b, U b ∈ unitaryGroup (Fin 2) ℂ) :
    ∀ (l : List V) (P : Protocol V), IsPauliYZ P → IsPauliYZ (uchain U l P)
  | [], _, hP => hP
  | b :: l, P, hP => ⟨Or.inr ⟨rfl, fun _ => hU b⟩, fun _ => pauli_uchain U hU l P hP⟩

omit [Fintype V] [DecidableEq V] in
theorem depth_uchain (U : V → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (l : List V) (P : Protocol V), pdepth (uchain U l P) = l.length + pdepth P
  | [], P => by simp [uchain]
  | b :: l, P => by
      simp only [uchain, unode, pdepth, Finset.univ_unique, Finset.sup_singleton,
        depth_uchain U l P, List.length_cons]
      omega

/-- **The chain acts by the tensor product of its unitaries**: `uchain U l P` ends in `|φ⟩` from `|ψ⟩` when `P` ends
in `|φ⟩` from `(⊗_{b∈l} U_b)|ψ⟩`. -/
theorem ends_uchain (U : V → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (l : List V), l.Nodup → ∀ (P : Protocol V) (ψ φ : VState V),
      P.Ends (vact (siteProd fun b => if b ∈ l then U b else 1) ψ) φ → (uchain U l P).Ends ψ φ
  | [], _, P, ψ, φ, h => by
      simp only [List.not_mem_nil, ite_false, siteProd_one, vact_one_apply] at h
      exact h
  | b :: l, hl, P, ψ, φ, h => fun _ => by
      refine ends_uchain U l (List.nodup_cons.1 hl).2 P _ φ ?_
      rw [← vact_mul_apply, onSite_eq_siteProd, siteProd_mul]
      convert h using 3
      refine siteProd_congr fun c => ?_
      by_cases hc : c = b
      · subst hc
        simp [(List.nodup_cons.1 hl).1]
      · simp [hc]

end General

/-! ## Lifting along an output set -/

section Lift

variable {n N : ℕ}

/-- A protocol on the qubits `Fin n`, run on the qubits `e(Fin n)` of `Fin N`. -/
def liftP {V W : Type} (e : V ↪ W) : Protocol V → Protocol W
  | .done => .done
  | .meas a k M next => .meas (e a) k M fun j => liftP e (next j)

theorem valid_liftP {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (e : V ↪ W) :
    ∀ P : Protocol V, P.Valid → (liftP e P).Valid
  | .done, _ => trivial
  | .meas _ _ _ next, ⟨hM, hn⟩ => ⟨hM, fun j => valid_liftP e (next j) (hn j)⟩

theorem pauli_liftP {V W : Type} (e : V ↪ W) : ∀ P : Protocol V, IsPauliYZ P → IsPauliYZ (liftP e P)
  | .done, _ => trivial
  | .meas _ _ _ next, ⟨hM, hn⟩ => ⟨hM, fun j => pauli_liftP e (next j) (hn j)⟩

theorem depth_liftP {V W : Type} (e : V ↪ W) : ∀ P : Protocol V, pdepth (liftP e P) = pdepth P
  | .done => rfl
  | .meas _ _ _ next => by
      simp only [liftP, pdepth, depth_liftP e]

lemma pad_apply (e : Fin n ↪ Fin N) (φ : State n) (x : Qubits N) :
    pad e φ x = if ∀ j, (∀ i, e i ≠ j) → x j = 0 then φ (x ∘ e) else 0 :=
  rfl

lemma pad_smul (e : Fin n ↪ Fin N) (c : ℂ) (φ : State n) : pad e (c • φ) = c • pad e φ := by
  ext x
  simp only [pad_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `A^b ψ` at `x`: `Σ_t A(x_b, t) ψ(x[b ↦ t])`. -/
lemma vact_onSite_apply {V : Type} [Fintype V] [DecidableEq V] (b : V) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : VState V) (x : VQubits V) :
    vact (onSite b A) ψ x = ∑ t : Fin 2, A (x b) t * ψ (Function.update x b t) := by
  rw [vact_apply]
  have hinj : Function.Injective fun t : Fin 2 => Function.update x b t := fun t t' h => by
    simpa using congrFun h b
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun t : Fin 2 => Function.update x b t)),
    Finset.sum_image fun t _ t' _ h => hinj h]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [onSite_apply, ite_eq_left fun c hc => by rw [Function.update_of_ne hc], Function.update_self]
  · intro y _ hy
    rw [onSite_apply, ite_eq_right ?_, zero_mul]
    intro h
    refine hy (Finset.mem_image.2 ⟨y b, Finset.mem_univ _, funext fun c => ?_⟩)
    by_cases hc : c = b
    · subst hc
      simp
    · rw [Function.update_of_ne hc, h c hc]

/-- **`A^{e a}` on `|χ⟩_A|0⟩_Ā`**: `A^{e a} (pad e χ) = pad e (A^a χ)`. -/
theorem pad_onSite (e : Fin n ↪ Fin N) (a : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) (χ : State n) :
    vact (onSite (e a) A) (pad e χ) = pad e (vact (onSite a A) χ) := by
  ext x
  rw [vact_onSite_apply, pad_apply]
  have hcomp : ∀ t : Fin 2, Function.update x (e a) t ∘ e = Function.update (x ∘ e) a t := by
    intro t
    funext i
    by_cases hi : i = a
    · subst hi
      simp
    · simp [Function.update_of_ne hi, Function.update_of_ne (e.injective.ne hi)]
  have hcond : ∀ t : Fin 2, (∀ j, (∀ i, e i ≠ j) → Function.update x (e a) t j = 0) ↔
      (∀ j, (∀ i, e i ≠ j) → x j = 0) := by
    intro t
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [Function.update_of_ne fun h => hj a h.symm]
  simp_rw [pad_apply, hcond, hcomp]
  split_ifs with h
  · rw [vact_onSite_apply]
    rfl
  · simp

/-- **`pad` composes**: `pad e₁ (pad e₂ φ) = pad (e₂.trans e₁) φ`. -/
theorem pad_pad {m : ℕ} (e₁ : Fin m ↪ Fin N) (e₂ : Fin n ↪ Fin m) (φ : State n) :
    pad e₁ (pad e₂ φ) = pad (e₂.trans e₁) φ := by
  ext x
  simp only [pad_apply, Function.Embedding.trans_apply]
  by_cases h3 : ∀ j, (∀ i, e₁ (e₂ i) ≠ j) → x j = 0
  · have h1 : ∀ j, (∀ i, e₁ i ≠ j) → x j = 0 := fun j hj => h3 j fun i => hj (e₂ i)
    have h2 : ∀ j, (∀ i, e₂ i ≠ j) → (x ∘ e₁) j = 0 := fun j hj =>
      h3 (e₁ j) fun i hi => hj i (e₁.injective hi)
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
    rfl
  · rw [ite_eq_right h3]
    split_ifs with h1 h2
    · exfalso
      refine h3 fun j hj => ?_
      by_cases hr : ∃ i, e₁ i = j
      · obtain ⟨i, rfl⟩ := hr
        exact h2 i fun i' hi' => hj i' (congrArg e₁ hi')
      · exact h1 j fun i hi => hr ⟨i, hi⟩
    · rfl
    · rfl

theorem ends_liftP (e : Fin n ↪ Fin N) :
    ∀ (P : Protocol (Fin n)) (χ φ : State n), P.Ends χ φ → (liftP e P).Ends (pad e χ) (pad e φ)
  | .done, _, φ, ⟨c, h⟩ => ⟨c, by rw [h, pad_smul]⟩
  | .meas a _ M next, χ, φ, h => fun j => by
      show (liftP e (next j)).Ends (vact (onSite (e a) (M j)) (pad e χ)) (pad e φ)
      rw [pad_onSite]
      exact ends_liftP e (next j) _ φ (h j)

/-- **Composition**: if `|ψ⟩` ends in `|χ⟩` on the output set `e₁` by `P₁` and `|χ⟩` ends in `|φ⟩` on `e₂` by `P₂`,
then `|ψ⟩` ends in `|φ⟩` on `e₂.trans e₁` by `P₁` followed by `P₂` on the qubits `e₁`, of depth at most the sum, valid
and of the `σ_y`/`σ_z` form when both are. -/
theorem compose {m : ℕ} (ψ : State N) (χ : State m) (φ : State n) (e₁ : Fin m ↪ Fin N) (e₂ : Fin n ↪ Fin m)
    (P₁ : Protocol (Fin N)) (P₂ : Protocol (Fin m)) (h₁ : P₁.Ends ψ (pad e₁ χ)) (h₂ : P₂.Ends χ (pad e₂ φ)) :
    let P := graft P₁ (liftP e₁ P₂)
    P.Ends ψ (pad (e₂.trans e₁) φ) ∧ (P₁.Valid → P₂.Valid → P.Valid) ∧
      (IsPauliYZ P₁ → IsPauliYZ P₂ → IsPauliYZ P) ∧ pdepth P ≤ pdepth P₁ + pdepth P₂ := by
  refine ⟨?_, fun v₁ v₂ => valid_graft _ _ v₁ (valid_liftP e₁ P₂ v₂),
    fun p₁ p₂ => pauli_graft _ _ p₁ (pauli_liftP e₁ P₂ p₂), ?_⟩
  · rw [← pad_pad]
    exact ends_graft P₁ _ ψ _ _ h₁ (ends_liftP e₁ P₂ χ _ h₂)
  · exact (depth_graft _ _).trans (by rw [depth_liftP])

end Lift

end

end QCertBench.LATTICEUNIV
