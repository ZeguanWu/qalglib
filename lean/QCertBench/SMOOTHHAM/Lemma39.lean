import QCertBench.SMOOTHHAM.Block
import QCertBench.LCUEXACT.Main
import QCertBench.LCUEXACT.Sanity

/-!
# SMOOTHHAM: AGGW17 Lemma 39 with a block-encoded `V`, and the rotation of Theorem 40

For coefficients `c_m` on the signed labels `m = m(x)` of the `N = J + 1` index qubits, with `‖c‖₁ = ∑_x |c_{m(x)}|`:
* `A|0⟩ = ∑_x √(|c_{m(x)}|/‖c‖₁) |x⟩` (LCUEXACT's `exists_prepare`), `P = ∑_x |x⟩⟨x| ⊗ (c_{m(x)}/|c_{m(x)}|) I`;
* `P W` is LCUEXACT's SELECT for the unitaries `(c_m/|c_m|) e^{imγH}` (`select_eq`), so the block of
  `(A† ⊗ I) P W (A ⊗ I)` is `∑_x c_{m(x)} e^{im(x)γH}/‖c‖₁` (AGGW17 Lemma 38, LCUEXACT);
* with `V` in place of `W`, the block over `V`'s ancillas of `(I ⊗ (A† ⊗ I)P) V (I ⊗ A ⊗ I)` is
  `(A† ⊗ I) P block(V) (A ⊗ I)`, within `‖block(V) − W‖ ≤ η` of the exact one (Lemma 39's chain);
* the rotation `Rot = [[q, √(1 − q²)], [−√(1 − q²), q]]` with `q = ‖c‖₁/B` multiplies the block by `q` (p. 53).

So `B · block(Ũ)` is within `‖c‖₁ η ≤ B η` of `∑_x c_{m(x)} e^{im(x)γH}` (`lemma39`). For `‖c‖₁ = 0`, `q = 0` and
the block is `0` (AGGW17's trivial case).
-/

namespace QCertBench.SMOOTHHAM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DENSITY
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## `e^{itH}` is unitary -/

lemma expI_mem {s : ℕ} (A : Op s) (hA : A.IsHermitian) (t : ℝ) :
    expI t A ∈ unitaryGroup (Qubits s) ℂ := by
  rw [expI, mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul,
    hA.eq]
  have hstar : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [Complex.conj_ofReal]
  rw [hstar, ← Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left _ |>.smul_right _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-! ## Block-diagonal operators on the index register -/

/-- `∑_x |x⟩⟨x| ⊗ Y_x` on `N + s` qubits. -/
def bdiag {N s : ℕ} (Y : Qubits N → Op s) : Op (N + s) :=
  ∑ x, kron (proj x) (Y x)

lemma sum_kron {m n : ℕ} {ι : Type*} (t : Finset ι) (A : ι → Op m) (B : Op n) :
    ∑ i ∈ t, kron (A i) B = kron (∑ i ∈ t, A i) B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [kron]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    simp only [kron, Matrix.add_kronecker, Matrix.reindex_apply, Matrix.submatrix_add]
    rfl

lemma bdiag_mul {N s : ℕ} (X Y : Qubits N → Op s) :
    bdiag X * bdiag Y = bdiag fun x => X x * Y x := by
  simp only [bdiag, Finset.sum_mul_sum, kron_mul_kron]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun x' _ hx' => by
    rw [proj_mul_proj_of_ne (Ne.symm hx')]
    simp [kron]) (by simp), proj_mul_self]

lemma bdiag_one {N s : ℕ} : bdiag (fun _ : Qubits N => (1 : Op s)) = 1 := by
  rw [bdiag, sum_kron, sum_proj, kron_one_one]

lemma bdiag_conjTranspose {N s : ℕ} (Y : Qubits N → Op s) :
    (bdiag Y)ᴴ = bdiag fun x => (Y x)ᴴ := by
  simp only [bdiag, conjTranspose_sum, kron_conjTranspose, proj_conjTranspose]

lemma bdiag_mem {N s : ℕ} {Y : Qubits N → Op s} (hY : ∀ x, Y x ∈ unitaryGroup (Qubits s) ℂ) :
    bdiag Y ∈ unitaryGroup (Qubits (N + s)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, bdiag_conjTranspose, bdiag_mul]
  have h : (fun x => Y x * (Y x)ᴴ) = fun _ => (1 : Op s) := by
    funext x
    have := mem_unitaryGroup_iff.1 (hY x)
    rwa [star_eq_conjTranspose] at this
  rw [h, bdiag_one]

lemma ctrlSim_eq {J s : ℕ} (γ : ℝ) (H : Op s) :
    ctrlSim J γ H = bdiag fun x => expI ((signedVal x : ℝ) * γ) H :=
  rfl

/-! ## Phases -/

/-- The phase `z/|z|` of `z`, and `1` for `z = 0`. -/
def ph (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

lemma norm_ph (z : ℂ) : ‖ph z‖ = 1 := by
  unfold ph
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

lemma norm_mul_ph (z : ℂ) : (‖z‖ : ℂ) * ph z = z := by
  unfold ph
  split_ifs with h
  · simp [h]
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]

lemma ph_smul_mem {s : ℕ} (z : ℂ) {U : Op s} (hU : U ∈ unitaryGroup (Qubits s) ℂ) :
    ph z • U ∈ unitaryGroup (Qubits s) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hU]
  have h : ph z * star (ph z) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ph]
    simp
  rw [h, one_smul]

/-! ## Signed labels -/

/-- The signed value of the label with integer `i`: `i` for `i < 2^J`, `i − 2^{J+1}` otherwise. -/
def sv (J i : ℕ) : ℤ :=
  if i < 2 ^ J then i else (i : ℤ) - 2 ^ (J + 1)

lemma toNat_succ {J : ℕ} (x : Qubits (J + 1)) :
    toNat x = (x 0 : ℕ) * 2 ^ J + toNat (fun i : Fin J => x i.succ) := by
  unfold CIRCUIT.toNat
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  simp only [Fin.val_succ]
  omega

lemma sv_toNat {J : ℕ} (x : Qubits (J + 1)) : sv J (toNat x) = signedVal x := by
  have h := toNat_succ x
  have ht := toNat_lt (fun i : Fin J => x i.succ)
  have hb : (x 0 : ℕ) = 0 ∨ (x 0 : ℕ) = 1 := by omega
  rw [sv, signedVal]
  rcases hb with hb | hb
  · rw [hb, zero_mul, zero_add] at h
    rw [ite_eq_left (by omega), hb]
    simp
  · rw [hb, one_mul] at h
    rw [ite_eq_right (by omega), hb]
    push_cast
    ring

/-- A sum over the labels `x` of `G(m(x))` is the sum of `G` over `m ∈ [−2^J, 2^J)`. -/
lemma sum_signedVal {J : ℕ} {M : Type*} [AddCommMonoid M] (G : ℤ → M) :
    ∑ x : Qubits (J + 1), G (signedVal x) = ∑ m ∈ Finset.Ico (-(2 ^ J : ℤ)) (2 ^ J), G m := by
  simp_rw [← sv_toNat]
  rw [LCUEXACT.sum_toNat_range (fun i => G (sv J i))]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 2 ^ J := ⟨_, rfl⟩
  have h2 : 2 ^ (J + 1) = 2 * p := by rw [hp, pow_succ, mul_comm]
  have hpz : (2 : ℤ) ^ J = p := by rw [hp]; push_cast; rfl
  have h2z : (2 : ℤ) ^ (J + 1) = 2 * p := by rw [pow_succ, hpz, mul_comm]
  have hsv : ∀ i, sv J i = if i < p then (i : ℤ) else (i : ℤ) - 2 * p := by
    intro i
    rw [sv, h2z, ← hp]
  rw [h2, hpz]
  refine Finset.sum_nbij' (fun i => sv J i)
    (fun m => if 0 ≤ m then m.toNat else (m + 2 * p).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ico, hsv]
    split_ifs <;> omega
  · intro m hm
    simp only [Finset.mem_Ico] at hm
    simp only [Finset.mem_range]
    split_ifs <;> omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [hsv]
    split_ifs <;> omega
  · intro m hm
    simp only [Finset.mem_Ico] at hm
    simp only [hsv]
    split_ifs <;> omega
  · intro i _
    rfl

/-! ## Wires and unitaries -/

/-- A gate on wires of wires (item AE's `embed_trans`, repeated so that this item does not import AE). -/
lemma embed_trans' {k l w : ℕ} (e : Fin k ↪ Fin l) (f : Fin l ↪ Fin w) (A : Op k) :
    embed (e.trans f) A = embed f (embed e A) := by
  ext x y
  rw [embed_apply, embed_apply, embed_apply]
  have hiff : Agree (e.trans f) x y ↔ Agree f x y ∧ Agree e (x ∘ f) (y ∘ f) := by
    constructor
    · intro h
      refine ⟨fun j hj => h j fun i hi => hj (e i) hi, fun j hj => ?_⟩
      exact h (f j) fun i hi => hj i (f.injective hi)
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjr : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hjr
        exact h2 i fun i' hi' => hj i' (by rw [Function.Embedding.trans_apply, hi'])
      · exact h1 j fun i hi => hjr ⟨i, hi⟩
  by_cases h : Agree (e.trans f) x y
  · obtain ⟨h1, h2⟩ := hiff.1 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : Agree f x y
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hiff.2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

lemma conjTranspose_mem {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    Uᴴ ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  have := mem_unitaryGroup_iff'.1 hU
  rwa [star_eq_conjTranspose] at this

/-! ## The rotation -/

/-- `Rot = [[q, √(1 − q²)], [−√(1 − q²), q]]` (AGGW17 p. 53). -/
def rotMat (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q : ℂ), (Real.sqrt (1 - q ^ 2) : ℂ); -(Real.sqrt (1 - q ^ 2) : ℂ), (q : ℂ)]

lemma rotMat_unitary {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : rotMat q * (rotMat q)ᴴ = 1 := by
  have hs : Real.sqrt (1 - q ^ 2) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc : ((q : ℂ) * q + (Real.sqrt (1 - q ^ 2) : ℂ) * (Real.sqrt (1 - q ^ 2) : ℂ)) = 1 := by
    have : q * q + Real.sqrt (1 - q ^ 2) * Real.sqrt (1 - q ^ 2) = 1 := by nlinarith [hs]
    exact_mod_cast this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
    first | linear_combination hc | ring

/-- The rotation qubit. -/
def rot (q : ℝ) : Op 1 :=
  op1 (rotMat q)

lemma rot_mem {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : rot q ∈ unitaryGroup (Qubits 1) ℂ :=
  op1_mem_unitaryGroup (rotMat_unitary h0 h1)

lemma rot_zero_zero (q : ℝ) : rot q 0 0 = q :=
  rfl

/-! ## The circuit -/

/-- `V`'s wires in the circuit: after the rotation qubit. -/
def wV (a N s : ℕ) : Fin (a + (N + s)) ↪ Fin ((1 + (a + N)) + s) :=
  (Fin.natAddEmb 1).trans (regroup a N s)

/-- `Y₂ · (V on wV) · Y₁` is the regrouped `(R ⊗ Q)(I ⊗ V)(I ⊗ E)`. -/
lemma circuit_eq {a N s : ℕ} (R : Op 1) (Q E V : Op (a + (N + s))) :
    embed (regroup a N s) (kron R Q) * embed (wV a N s) V * embed (regroup a N s) (kron 1 E) =
      embed (regroup a N s) (kron R (Q * V * E)) := by
  rw [wV, embed_trans', embed_natAddEmb_eq_kron, ← embed_mul, ← embed_mul, kron_mul_kron, kron_mul_kron,
    Matrix.mul_one, Matrix.mul_one]

/-- **The block of the circuit** (Lemma 39's chain with the rotation): `R₀₀ (A† ⊗ I) P block(V) (A ⊗ I)`. -/
lemma block_circuit {a N s : ℕ} (R : Op 1) (X Z : Op (N + s)) (V : Op (a + (N + s))) :
    block (a := 1 + (a + N)) (s := s)
        (embed (regroup a N s) (kron R (kron (1 : Op a) X)) * embed (wV a N s) V *
          embed (regroup a N s) (kron 1 (kron (1 : Op a) Z))) =
      R 0 0 • block (a := N) (s := s) (X * block (a := a) (s := N + s) V * Z) := by
  rw [circuit_eq, block_regroup, block_kron_left, block_smul, block_smul, block_kron_one]

/-- The unitaries `(c_m/|c_m|) e^{imγH}` of the labels, by integer. -/
def lcuU (J : ℕ) (γ : ℝ) {s : ℕ} (H : Op s) (c : ℤ → ℂ) (i : Fin (2 ^ (J + 1))) : Op s :=
  ph (c (sv J i)) • expI ((sv J i : ℝ) * γ) H

/-- The weights `|c_m|` of the labels, by integer. -/
def lcuW (J : ℕ) (c : ℤ → ℂ) (i : Fin (2 ^ (J + 1))) : ℝ :=
  ‖c (sv J i)‖

/-- The phase operator `P = ∑_x |x⟩⟨x| ⊗ (c_{m(x)}/|c_{m(x)}|) I`. -/
def phaseOp (J s : ℕ) (c : ℤ → ℂ) : Op ((J + 1) + s) :=
  bdiag fun x => ph (c (signedVal x)) • (1 : Op s)

lemma phaseOp_mem (J s : ℕ) (c : ℤ → ℂ) : phaseOp J s c ∈ unitaryGroup (Qubits ((J + 1) + s)) ℂ :=
  bdiag_mem fun _ => ph_smul_mem _ (one_mem _)

/-- `P W` is LCUEXACT's SELECT. -/
lemma select_eq {J s : ℕ} (γ : ℝ) (H : Op s) (c : ℤ → ℂ) :
    LCUEXACT.select (J + 1) (lcuU J γ H c) = phaseOp J s c * ctrlSim J γ H := by
  rw [phaseOp, ctrlSim_eq, bdiag_mul]
  have h : ∀ x : Qubits (J + 1), LCUEXACT.selOp (lcuU J γ H c) x =
      ph (c (signedVal x)) • (1 : Op s) * expI ((signedVal x : ℝ) * γ) H := by
    intro x
    rw [LCUEXACT.selOp, dite_eq_left (toNat_lt x), lcuU, Matrix.smul_mul, Matrix.one_mul]
    simp only [sv_toNat]
  ext i j
  simp only [LCUEXACT.select, bdiag, kron, ← h, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sum_apply]

/-- `∑_i |c_i| (c_i/|c_i|) e^{i m_i γ H} = ∑_x c_{m(x)} e^{im(x)γH}`. -/
lemma lcu_eq {J s : ℕ} (γ : ℝ) (H : Op s) (c : ℤ → ℂ) :
    LCUEXACT.lcu (lcuW J c) (lcuU J γ H c) =
      ∑ x : Qubits (J + 1), c (signedVal x) • expI ((signedVal x : ℝ) * γ) H := by
  rw [LCUEXACT.lcu]
  have h := LCUEXACT.sum_labels (b := J + 1) (le_refl _)
    (fun i : Fin (2 ^ (J + 1)) => ((lcuW J c i : ℝ) : ℂ) • lcuU J γ H c i)
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dite_eq_left (toNat_lt x), lcuW, lcuU, smul_smul, norm_mul_ph]
  simp only [sv_toNat]

lemma normOne_eq {J : ℕ} (c : ℤ → ℂ) :
    LCUEXACT.normOne (lcuW J c) = ∑ x : Qubits (J + 1), ‖c (signedVal x)‖ := by
  rw [LCUEXACT.normOne]
  have h := LCUEXACT.sum_labels (b := J + 1) (le_refl _) (fun i : Fin (2 ^ (J + 1)) => |lcuW J c i|)
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dite_eq_left (toNat_lt x), lcuW, abs_norm]
  simp only [sv_toNat]

/-- **AGGW17 Lemma 39 with a block-encoded `V`, and Theorem 40's rotation.** For coefficients `c` with
`∑_x |c_{m(x)}| ≤ B`, fixed unitaries `Y₁, Y₂` such that for every Hermitian `H` and every `(1, a, η)`-block-encoding
`V` of `W`, `‖∑_x c_{m(x)} e^{im(x)γH} − B · block(Y₂ (V on wV) Y₁)‖ ≤ B η`. -/
theorem lemma39 (a s J : ℕ) (γ : ℝ) (c : ℤ → ℂ) {B : ℝ} (hB : 0 < B)
    (hc : ∑ x : Qubits (J + 1), ‖c (signedVal x)‖ ≤ B) :
    ∃ Y₁ Y₂ : Op ((1 + (a + (J + 1))) + s),
      Y₁ ∈ unitaryGroup (Qubits ((1 + (a + (J + 1))) + s)) ℂ ∧
      Y₂ ∈ unitaryGroup (Qubits ((1 + (a + (J + 1))) + s)) ℂ ∧
      ∀ (H : Op s) (V : Op (a + ((J + 1) + s))) (η : ℝ), H.IsHermitian →
        IsBlockEncoding 1 a η (ctrlSim J γ H) V →
        ‖(∑ x : Qubits (J + 1), c (signedVal x) • expI ((signedVal x : ℝ) * γ) H) -
            (B : ℂ) • block (a := 1 + (a + (J + 1))) (s := s) (Y₂ * embed (wV a (J + 1) s) V * Y₁)‖ ≤
          B * η := by
  set S := ∑ x : Qubits (J + 1), ‖c (signedVal x)‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hq0 : 0 ≤ S / B := div_nonneg hS0 hB.le
  have hq1 : S / B ≤ 1 := (div_le_one hB).2 hc
  by_cases hSz : S = 0
  · -- the trivial case: every coefficient is `0`, and the block is `0`
    have hc0 : ∀ x : Qubits (J + 1), c (signedVal x) = 0 := fun x =>
      norm_eq_zero.1 (le_antisymm ((Finset.single_le_sum (fun y _ => norm_nonneg (c (signedVal y)))
        (Finset.mem_univ x)).trans hSz.le) (norm_nonneg _))
    refine ⟨embed (regroup a (J + 1) s) (kron 1 (kron (1 : Op a) 1)),
      embed (regroup a (J + 1) s) (kron (rot (S / B)) (kron (1 : Op a) 1)),
      embed_mem_unitaryGroup _ (kron_mem (one_mem _) (kron_mem (one_mem _) (one_mem _))),
      embed_mem_unitaryGroup _ (kron_mem (rot_mem hq0 hq1) (kron_mem (one_mem _) (one_mem _))), ?_⟩
    intro H V η _ hV
    rw [block_circuit, rot_zero_zero, hSz, zero_div, Complex.ofReal_zero, zero_smul, smul_zero, sub_zero]
    simp only [hc0, zero_smul, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg hB.le hV.2.2.1
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
    have hw0 : lcuW J c ≠ 0 := by
      intro h
      apply hSz
      rw [hS, ← normOne_eq, h]
      simp [LCUEXACT.normOne]
    obtain ⟨A, hA, hAk⟩ := LCUEXACT.exists_prepare (b := J + 1) (le_refl _)
      (fun i => norm_nonneg _) hw0
    set X : Op ((J + 1) + s) := kron Aᴴ (1 : Op s) * phaseOp J s c with hX
    set Z : Op ((J + 1) + s) := kron A (1 : Op s) with hZ
    have hXm : X ∈ unitaryGroup (Qubits ((J + 1) + s)) ℂ :=
      mul_mem (kron_mem (conjTranspose_mem hA) (one_mem _)) (phaseOp_mem J s c)
    have hZm : Z ∈ unitaryGroup (Qubits ((J + 1) + s)) ℂ := kron_mem hA (one_mem _)
    refine ⟨embed (regroup a (J + 1) s) (kron 1 (kron (1 : Op a) Z)),
      embed (regroup a (J + 1) s) (kron (rot (S / B)) (kron (1 : Op a) X)),
      embed_mem_unitaryGroup _ (kron_mem (one_mem _) (kron_mem (one_mem _) hZm)),
      embed_mem_unitaryGroup _ (kron_mem (rot_mem hq0 hq1) (kron_mem (one_mem _) hXm)), ?_⟩
    intro H V η hH hV
    -- the exact block (LCUEXACT)
    have hU : ∀ i, lcuU J γ H c i ∈ unitaryGroup (Qubits s) ℂ := fun i =>
      ph_smul_mem _ (expI_mem H hH _)
    have hlcu := (LCUEXACT.statement.1 (2 ^ (J + 1)) (J + 1) s (lcuW J c) (lcuU J γ H c) A (le_refl _)
      (fun i => norm_nonneg _) hw0 hU hA hAk).1
    rw [LCUEXACT.lcuOp, embed_castAddEmb_eq_kron, embed_castAddEmb_eq_kron, select_eq, lcu_eq, normOne_eq,
      ← hS] at hlcu
    have hexact : block (a := J + 1) (s := s) (X * ctrlSim J γ H * Z) =
        ((S : ℂ))⁻¹ • ∑ x : Qubits (J + 1), c (signedVal x) • expI ((signedVal x : ℝ) * γ) H := by
      rw [hX, hZ, ← hlcu, Matrix.mul_assoc (kron Aᴴ 1)]
    rw [block_circuit, rot_zero_zero]
    have hsum : (∑ x : Qubits (J + 1), c (signedVal x) • expI ((signedVal x : ℝ) * γ) H) =
        (S : ℂ) • block (a := J + 1) (s := s) (X * ctrlSim J γ H * Z) := by
      rw [hexact, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hSz), one_smul]
    have hBq : (B : ℂ) • (((S / B : ℝ) : ℂ) • block (a := J + 1) (s := s) (X * block V * Z)) =
        (S : ℂ) • block (a := J + 1) (s := s) (X * block V * Z) := by
      have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB.ne'
      rw [smul_smul]
      congr 1
      push_cast
      field_simp
    rw [hBq, hsum, ← smul_sub, ← block_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hS0]
    have hW : ‖ctrlSim J γ H - block V‖ ≤ η := by
      have := hV.2.2.2
      rwa [Complex.ofReal_one, one_smul] at this
    have h1 : ‖block (a := J + 1) (s := s) (X * (ctrlSim J γ H - block V) * Z)‖ ≤ η :=
      calc _ ≤ ‖X * (ctrlSim J γ H - block V) * Z‖ := norm_block_le_norm _
        _ ≤ ‖X‖ * ‖ctrlSim J γ H - block V‖ * ‖Z‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * η * 1 :=
          mul_le_mul (mul_le_mul (norm_le_one_of_mem hXm) hW (norm_nonneg _) zero_le_one)
            (norm_le_one_of_mem hZm) (norm_nonneg _) (by have := hV.2.2.1; positivity)
        _ = η := by ring
    calc S * ‖block (a := J + 1) (s := s) (X * (ctrlSim J γ H - block V) * Z)‖ ≤ S * η :=
          mul_le_mul_of_nonneg_left h1 hS0
      _ ≤ B * η := mul_le_mul_of_nonneg_right hc hV.2.2.1

end

end QCertBench.SMOOTHHAM
