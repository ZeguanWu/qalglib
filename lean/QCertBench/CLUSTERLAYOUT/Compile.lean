import QCertBench.CLUSTERLAYOUT.Layers
import QCertBench.EXACTUNIV.Euler

/-!
# CLUSTERLAYOUT: a circuit of EXACTUNIV's gates as layers

* A single-qubit gate (`R_φ` or `R_y(θ)`) is one rotation layer: by EXACTUNIV's X–Z–X form,
  `U = e^{iα} U_x[β] U_z[γ] U_x[δ] = e^{iα} U_Rot[δ, γ, β]`, the phase `e^{iα}` left out.
* `CNOT(c, t)` with `|c − t| = 1` is one CNOT layer. Farther apart, the target is carried next to
  the control and back by swaps of neighbouring lanes, each three CNOT layers
  (`SWAP = CNOT(a, b) CNOT(b, a) CNOT(a, b)`): `6(|c − t| − 1) + 1` layers.
* A circuit `K` on `N` qubits takes at most `7 N |K|` layers, and one padding layer goes first.
-/

namespace QCertBench.CLUSTERLAYOUT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.CLUSTERGATES QCertBench.CLUSTER2DUNIV
  QCertBench.EXACTUNIV

noncomputable section

/-! ## Swaps of two qubits -/

@[simp] lemma sitePair_apply_zero {V : Type*} (a b : V) (h : a ≠ b) : sitePair a b h 0 = a :=
  rfl

@[simp] lemma sitePair_apply_one {V : Type*} (a b : V) (h : a ≠ b) : sitePair a b h 1 = b :=
  rfl

section Swap

variable {n : ℕ} (a b : Fin n) (h : a ≠ b)

lemma swap_key (x y : Qubits n) :
    (Agree (sitePair a b h) x y ∧ x ∘ sitePair a b h = swapLabel (y ∘ sitePair a b h)) ↔
      x = y ∘ Equiv.swap a b := by
  constructor
  · rintro ⟨hA, hS⟩
    funext j
    by_cases hja : j = a
    · subst hja
      simpa [swapLabel] using congrFun hS 0
    · by_cases hjb : j = b
      · subst hjb
        simpa [swapLabel] using congrFun hS 1
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]
        refine hA j fun i hi => ?_
        fin_cases i
        · exact hja hi.symm
        · exact hjb hi.symm
  · rintro rfl
    refine ⟨fun j hj => ?_, ?_⟩
    · have hja : j ≠ a := fun e => hj 0 (by simp [e])
      have hjb : j ≠ b := fun e => hj 1 (by simp [e])
      simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    · funext i
      fin_cases i <;> simp [swapLabel]

/-- The swap of the qubits `a, b`: entry `(x, y)` is `1` exactly when `x` is `y` with the bits at
`a, b` exchanged. -/
lemma embed_swap_apply (x y : Qubits n) :
    embed (sitePair a b h) swapMat x y = if x = y ∘ Equiv.swap a b then 1 else 0 := by
  rw [embed_apply, swapMat_apply]
  by_cases hk : x = y ∘ Equiv.swap a b
  · obtain ⟨hA, hS⟩ := (swap_key a b h x y).2 hk
    rw [ite_eq_left hA, ite_eq_left hS, ite_eq_left hk]
  · rw [ite_eq_right hk]
    by_cases hA : Agree (sitePair a b h) x y
    · rw [ite_eq_left hA, ite_eq_right fun hS => hk ((swap_key a b h x y).1 ⟨hA, hS⟩)]
    · rw [ite_eq_right hA]

lemma comp_swap_iff (x y : Qubits n) : x = y ∘ Equiv.swap a b ↔ y = x ∘ Equiv.swap a b := by
  constructor <;> rintro rfl <;> funext j <;> simp

lemma agree_swap {k : ℕ} (w : Fin k ↪ Fin n) (x y : Qubits n) :
    Agree w (x ∘ Equiv.swap a b) (y ∘ Equiv.swap a b) ↔
      Agree (w.trans (Equiv.swap a b).toEmbedding) x y := by
  constructor
  · intro hA j hj
    have := hA (Equiv.swap a b j) fun i hi => hj i (by
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hi, Equiv.swap_apply_self])
    simpa using this
  · intro hA j hj
    exact hA (Equiv.swap a b j) fun i hi => hj i ((Equiv.swap a b).injective hi)

/-- **Conjugating by a swap relabels the wires.** -/
lemma swap_conj {k : ℕ} (w : Fin k ↪ Fin n) (U : Op k) :
    embed (sitePair a b h) swapMat * embed w U * embed (sitePair a b h) swapMat =
      embed (w.trans (Equiv.swap a b).toEmbedding) U := by
  ext x y
  have h1 : ∀ z, (embed (sitePair a b h) swapMat * embed w U) x z =
      embed w U (x ∘ Equiv.swap a b) z := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ Equiv.swap a b)]
    · rw [embed_swap_apply, ite_eq_left ((comp_swap_iff a b _ _).2 rfl), one_mul]
    · intro u _ hu
      rw [embed_swap_apply, ite_eq_right fun e => hu ((comp_swap_iff a b _ _).1 e), zero_mul]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ Equiv.swap a b)]
  · rw [h1, embed_swap_apply, ite_eq_left rfl, mul_one, embed_apply, embed_apply]
    by_cases hA : Agree (w.trans (Equiv.swap a b).toEmbedding) x y
    · rw [ite_eq_left ((agree_swap a b w x y).2 hA), ite_eq_left hA]
      rfl
    · rw [ite_eq_right fun h' => hA ((agree_swap a b w x y).1 h'), ite_eq_right hA]
  · intro z _ hz
    rw [embed_swap_apply, ite_eq_right hz, mul_zero]
  · simp

lemma op2_ext {A B : Op 2} (hAB : ∀ a b : Fin 2, act A (ket ![a, b]) = act B (ket ![a, b])) :
    A = B := by
  ext x y
  have hy : y = ![y 0, y 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hy]
  have := congrArg (fun v => v x) (hAB (y 0) (y 1))
  rw [act_ket, act_ket] at this
  exact this

/-- `CNOT · SWAP · CNOT · SWAP · CNOT = SWAP` on two qubits. -/
lemma cnot_swap3 :
    Gate.CNOT.mat * swapMat * Gate.CNOT.mat * swapMat * Gate.CNOT.mat = swapMat := by
  have hC : ∀ a b : Fin 2, act Gate.CNOT.mat (ket ![a, b]) = ket ![a, a + b] :=
    gate_actions.2.2.2.2.1
  have hS : ∀ a b : Fin 2, act swapMat (ket ![a, b]) = ket ![b, a] := gate_actions.2.2.2.2.2
  have hab : ∀ a b : Fin 2, (![a + b + a, a + b + a + (a + b)] : Fin 2 → Fin 2) = ![b, a] := by
    decide
  apply op2_ext
  intro a b
  simp only [act_mul]
  show act Gate.CNOT.mat (act swapMat (act Gate.CNOT.mat (act swapMat
    (act Gate.CNOT.mat (ket ![a, b]))))) = act swapMat (ket ![a, b])
  rw [hC, hS, hC, hS, hC, hS, hab]

/-- **A swap from three CNOTs**: `CNOT(a, b) CNOT(b, a) CNOT(a, b) = SWAP(a, b)`. -/
lemma swap_of_cnots :
    symOp (.cnot a b h) * symOp (.cnot b a h.symm) * symOp (.cnot a b h) =
      embed (sitePair a b h) swapMat := by
  have e : symOp (.cnot b a h.symm) = embed (sitePair a b h) swapMat * symOp (.cnot a b h) *
      embed (sitePair a b h) swapMat := by
    rw [symOp, symOp, swap_conj]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [e, symOp]
  simp only [← embed_mul, ← Matrix.mul_assoc, cnot_swap3]

/-- Conjugating a CNOT by a swap moves its qubits. -/
lemma swap_conj_cnot (c t : Fin n) (hct : c ≠ t) (c' t' : Fin n) (hc : Equiv.swap a b c = c')
    (ht : Equiv.swap a b t = t') (hct' : c' ≠ t') :
    embed (sitePair a b h) swapMat * symOp (.cnot c t hct) * embed (sitePair a b h) swapMat =
      symOp (.cnot c' t' hct') := by
  rw [symOp, swap_conj, symOp]
  congr 1
  ext i
  fin_cases i <;> simp [hc, ht]

end Swap

/-! ## The gates of the layers -/

lemma specsOp_append {N : ℕ} (A B : List (Spec N)) : specsOp (A ++ B) = specsOp B * specsOp A := by
  induction A with
  | nil => simp [specsOp]
  | cons M A ih => rw [List.cons_append, specsOp, specsOp, ih, Matrix.mul_assoc]

lemma spec_pad_op {N : ℕ} (hN : 0 + Cell.pad.w ≤ N) : (⟨0, .pad, hN⟩ : Spec N).op = 1 :=
  embed_one _

lemma spec_rot_op {N : ℕ} (q : Fin N) (ξ η ζ : ℝ) (hq : (q : ℕ) + (Cell.rot ξ η ζ).w ≤ N) :
    (⟨q, .rot ξ η ζ, hq⟩ : Spec N).op = symOp (.rot q ξ η ζ) := by
  show embed (lane q 1 N hq) (symOp (Sym.rot (0 : Fin 1) ξ η ζ)) = _
  rw [symOp, symOp, ← embed_trans']
  congr 1

lemma spec_cnot_op {N : ℕ} (p : ℕ) (hp : p + 2 ≤ N) :
    (⟨p, .cnot, hp⟩ : Spec N).op = symOp (.cnot ⟨p, by omega⟩ ⟨p + 1, hp⟩
      (by simp only [ne_eq, Fin.mk.injEq]; omega)) := by
  show embed (lane p 2 N hp) (symOp (Sym.cnot (0 : Fin 2) 1 zero_ne_one_fin2)) = _
  rw [symOp, symOp, ← embed_trans']
  congr 1
  ext i
  fin_cases i <;> simp

lemma spec_cnotRev_op {N : ℕ} (p : ℕ) (hp : p + 2 ≤ N) :
    (⟨p, .cnotRev, hp⟩ : Spec N).op = symOp (.cnot ⟨p + 1, hp⟩ ⟨p, by omega⟩
      (by simp only [ne_eq, Fin.mk.injEq]; omega)) := by
  show embed (lane p 2 N hp) (symOp (Sym.cnot (1 : Fin 2) 0 one_ne_zero_fin2)) = _
  rw [symOp, symOp, ← embed_trans']
  congr 1
  ext i
  fin_cases i <;> simp

/-- The swap of the lanes `p, p + 1`: three CNOT layers. -/
def swapSpecs {N : ℕ} (p : ℕ) (hp : p + 2 ≤ N) : List (Spec N) :=
  [⟨p, .cnot, hp⟩, ⟨p, .cnotRev, hp⟩, ⟨p, .cnot, hp⟩]

lemma swapSpecs_op {N : ℕ} (p : ℕ) (hp : p + 2 ≤ N) :
    specsOp (swapSpecs p hp) = embed (sitePair ⟨p, by omega⟩ ⟨p + 1, hp⟩
      (by simp only [ne_eq, Fin.mk.injEq]; omega)) swapMat := by
  rw [← swap_of_cnots]
  simp only [swapSpecs, specsOp, one_mul, spec_cnot_op, spec_cnotRev_op]

lemma symOp_cnot_congr {N : ℕ} {c t c' t' : Fin N} (hc : c = c') (ht : t = t') (h : c ≠ t)
    (h' : c' ≠ t') : symOp (.cnot c t h) = symOp (.cnot c' t' h') := by
  subst hc ht
  rfl

/-- **The control below the target**: `CNOT(c, c + d + 1)` in `6d + 1` layers. -/
lemma cnot_up {N : ℕ} (c : ℕ) : ∀ (d : ℕ) (hd : c + d + 2 ≤ N), ∃ A : List (Spec N),
    A.length = 6 * d + 1 ∧ specsOp A = symOp (.cnot ⟨c, by omega⟩ ⟨c + d + 1, by omega⟩
      (by simp only [ne_eq, Fin.mk.injEq]; omega))
  | 0, hd => ⟨[⟨c, .cnot, by show c + 2 ≤ N; omega⟩], rfl, by
      simp only [specsOp, one_mul]
      exact spec_cnot_op c (by omega)⟩
  | d + 1, hd => by
    obtain ⟨A, hA, hop⟩ := cnot_up (N := N) c d (by omega)
    have hp : c + d + 1 + 2 ≤ N := by omega
    refine ⟨swapSpecs (c + d + 1) hp ++ A ++ swapSpecs (c + d + 1) hp, ?_, ?_⟩
    · simp only [List.length_append, swapSpecs, List.length_cons, List.length_nil, hA]
      ring
    · rw [specsOp_append, specsOp_append, hop, swapSpecs_op, ← Matrix.mul_assoc]
      exact swap_conj_cnot _ _ _ _ _ _ _ _
        (Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
          (by simp only [ne_eq, Fin.mk.injEq]; omega))
        (by rw [Equiv.swap_apply_left]; simp only [Fin.mk.injEq]; omega) _

/-- **The control above the target**: `CNOT(t + d + 1, t)` in `6d + 1` layers. -/
lemma cnot_down {N : ℕ} : ∀ (d t : ℕ) (hd : t + d + 2 ≤ N), ∃ A : List (Spec N),
    A.length = 6 * d + 1 ∧ specsOp A = symOp (.cnot ⟨t + d + 1, by omega⟩ ⟨t, by omega⟩
      (by simp only [ne_eq, Fin.mk.injEq]; omega))
  | 0, t, hd => ⟨[⟨t, .cnotRev, by show t + 2 ≤ N; omega⟩], rfl, by
      simp only [specsOp, one_mul]
      exact spec_cnotRev_op t (by omega)⟩
  | d + 1, t, hd => by
    obtain ⟨A, hA, hop⟩ := cnot_down (N := N) d (t + 1) (by omega)
    have hp : t + 2 ≤ N := by omega
    refine ⟨swapSpecs t hp ++ A ++ swapSpecs t hp, ?_, ?_⟩
    · simp only [List.length_append, swapSpecs, List.length_cons, List.length_nil, hA]
      ring
    · rw [specsOp_append, specsOp_append, hop, swapSpecs_op, ← Matrix.mul_assoc]
      exact swap_conj_cnot _ _ _ _ _ _ _ _
        (by
          rw [Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
            (by simp only [ne_eq, Fin.mk.injEq]; omega)]
          simp only [Fin.mk.injEq]
          omega)
        (Equiv.swap_apply_right _ _) _

/-- **A CNOT between any two lanes** in at most `7N` layers. -/
lemma cnot_specs {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    ∃ A : List (Spec N), A.length ≤ 7 * N ∧ specsOp A = symOp (.cnot c t hct) := by
  have hc := c.2
  have ht := t.2
  rcases lt_or_gt_of_ne (fun e => hct (Fin.ext e)) with hlt | hgt
  · obtain ⟨A, hA, hop⟩ := cnot_up (N := N) c.1 (t.1 - c.1 - 1) (by omega)
    refine ⟨A, by omega, ?_⟩
    rw [hop]
    exact symOp_cnot_congr (Fin.ext rfl) (Fin.ext (by dsimp only; omega)) _ _
  · obtain ⟨A, hA, hop⟩ := cnot_down (N := N) (c.1 - t.1 - 1) t.1 (by omega)
    refine ⟨A, by omega, ?_⟩
    rw [hop]
    exact symOp_cnot_congr (Fin.ext (by dsimp only; omega)) (Fin.ext rfl) _ _

/-! ## Single-qubit gates -/

lemma op1_smul' (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : op1 (c • A) = c • op1 A := by
  ext x y
  rfl

lemma rxMat_eq (θ : ℝ) : rxMat θ = uxMat θ :=
  rfl

lemma rzMat_eq (θ : ℝ) : rzMat θ = uzMat θ := by
  simp only [rzMat, uzMat, Complex.ofReal_div, Complex.ofReal_ofNat]

lemma phaseMat_unitary (φ : ℝ) : phaseMat φ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseMat_conjTranspose,
    phaseMat_mul_neg]

lemma ryMat_unitary (θ : ℝ) : ryMat θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ryMat_conjTranspose,
    ryMat_mul_neg]

/-- **A single-qubit unitary is one rotation layer**, up to a phase (EXACTUNIV's X–Z–X form). -/
lemma oneQ_spec {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ unitaryGroup (Fin 2) ℂ)
    (w : Fin 1 ↪ Fin N) : ∃ (S : Spec N) (c : ℂ), c ≠ 0 ∧ S.op = c • embed w (op1 M) := by
  obtain ⟨α, β, γ, δ, hα⟩ := (otherAxes M hM).2
  have hq : ((w 0 : Fin N) : ℕ) + (Cell.rot δ γ β).w ≤ N := (w 0).2
  refine ⟨⟨w 0, .rot δ γ β, hq⟩, Complex.exp (-(α : ℂ) * Complex.I), Complex.exp_ne_zero _, ?_⟩
  rw [hα, op1_smul', embed_smul, smul_smul, ← Complex.exp_add, neg_mul, neg_add_cancel,
    Complex.exp_zero, one_smul, spec_rot_op, symOp, uRot, rxMat_eq, rxMat_eq, rzMat_eq]
  congr 1
  ext j
  fin_cases j
  rfl

/-- **One instruction** in at most `7N` layers, up to a phase. -/
lemma instr_specs {N : ℕ} : ∀ i : Instr UnivGate N, ∃ (A : List (Spec N)) (c : ℂ), c ≠ 0 ∧
    A.length ≤ 7 * N ∧ specsOp A = c • Instr.eval univMat i
  | ⟨.phase φ, w⟩ => by
    obtain ⟨S, c, hc, h⟩ := oneQ_spec (phaseMat φ) (phaseMat_unitary φ) w
    have := (w 0).2
    exact ⟨[S], c, hc, by simp only [List.length_cons, List.length_nil]; omega, by
      rw [specsOp, specsOp, one_mul, h]
      rfl⟩
  | ⟨.Ry θ, w⟩ => by
    obtain ⟨S, c, hc, h⟩ := oneQ_spec (ryMat θ) (ryMat_unitary θ) w
    have := (w 0).2
    exact ⟨[S], c, hc, by simp only [List.length_cons, List.length_nil]; omega, by
      rw [specsOp, specsOp, one_mul, h]
      rfl⟩
  | ⟨.CNOT, w⟩ => by
    have h01 : w 0 ≠ w 1 := w.injective.ne (by decide)
    obtain ⟨A, hA, h⟩ := cnot_specs (w 0) (w 1) h01
    refine ⟨A, 1, one_ne_zero, hA, ?_⟩
    rw [h, one_smul, symOp]
    show embed (sitePair (w 0) (w 1) h01) Gate.CNOT.mat = embed w Gate.CNOT.mat
    congr 1
    ext j
    fin_cases j <;> rfl

/-- **A circuit** in at most `7 N |K|` layers, up to a phase. -/
lemma circuit_specs {N : ℕ} (K : Circuit UnivGate N) :
    ∃ (A : List (Spec N)) (c : ℂ), c ≠ 0 ∧ A.length ≤ 7 * N * K.length ∧
      specsOp A = c • Circuit.eval univMat K := by
  induction K with
  | nil => exact ⟨[], 1, one_ne_zero, by simp, by simp [specsOp, Circuit.eval]⟩
  | cons i K ih =>
    obtain ⟨A, c, hc, hA, h⟩ := ih
    obtain ⟨B, c', hc', hB, h'⟩ := instr_specs i
    refine ⟨B ++ A, c * c', mul_ne_zero hc hc', ?_, ?_⟩
    · rw [List.length_append, List.length_cons, mul_add, mul_one]
      omega
    · rw [specsOp_append, h, h', Circuit.eval, smul_mul_smul_comm]

/-- **The layers of a circuit**: a padding layer, then the layers of its instructions. -/
lemma layers_of_circuit {N : ℕ} (hN : 1 ≤ N) (K : Circuit UnivGate N) :
    ∃ (M : Spec N) (A : List (Spec N)) (c : ℂ), c ≠ 0 ∧ A.length + 1 ≤ 1 + 7 * N * K.length ∧
      specsOp (M :: A) = c • Circuit.eval univMat K := by
  obtain ⟨A, c, hc, hA, h⟩ := circuit_specs K
  refine ⟨⟨0, .pad, hN⟩, A, c, hc, by omega, ?_⟩
  rw [specsOp, h, show (⟨0, .pad, hN⟩ : Spec N).op = 1 from embed_one _, mul_one]

end

end QCertBench.CLUSTERLAYOUT
