import QCertBench.HUBBARDMBQC.Pieces

/-!
# HUBBARDMBQC: gluing the pieces of a panel on four wires

* `frame_glue`: item KITAEVCHAIN's `Gluing` (through item KITAEVGEN's `glue_spec`) for a piece in frame
  form: if the panel so far realizes `frm a b · G · F_0` and the piece placed on its wires is
  `frm a' b' · G_4 · (frm a b)†`, the glued pattern realizes `frm a' b' · (G_4 G) · F_0`;
* `emb1`, `emb2`, `emb3`: the frame forms of the pieces (`legF`, `chainF`, `zzF`, `zzzF`) placed on the
  four wires;
* the idle start, the identifications `hMerge` on a piece, and the measurement directions of panel V.
-/

namespace QCertBench.HUBBARDMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.KITAEVGEN QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Gluing a piece in frame form -/

lemma frm_mul_conjTranspose (a b : ℕ → Fin 2) : frm 4 a b * (frm 4 a b)ᴴ = 1 := by
  rw [pw_conjTranspose, pw_mul, ← pw_one]
  exact pw_congr fun k _ => pz_mul_conjTranspose _ _

/-- **Gluing a piece in frame form** on the wires `σ` of the four. -/
theorem frame_glue {k : ℕ} (σ : Fin k ↪ Fin 4) {A : OPat (Site 2) 4} {B : OPat (Site 2) k}
    {CA CB : Finset (Site 2)} {EA EB : Finset (Sym2 (Site 2))} {inA outA : Fin 4 → Site 2}
    {inB outB : Fin k → Site 2} (hA : OSpec A CA EA inA outA) (hB : OSpec B CB EB inB outB)
    {r : Site 2 → EuclideanSpace ℝ (Fin 3)} {s : Site 2 → Fin 2} {UB : Op k} {G G4 F0 : Op 4}
    {a b a' b' : ℕ → Fin 2} (hrA : A.Realizes r s (frm 4 a b * G * F0)) (hrB : B.Realizes r s UB)
    (hio : ∀ i, outA (σ i) = inB i) (hov : ∀ a ∈ CB, a ∈ CA → ∃ i, inB i = a)
    (hBE : ∀ i i', s(inB i, inB i') ∉ EB) (out' : Fin 4 → Site 2)
    (h1 : ∀ i, out' (σ i) = outB i) (h2 : ∀ j, (¬ ∃ i, σ i = j) → out' j = outA j)
    (hU : embed σ UB = frm 4 a' b' * G4 * (frm 4 a b)ᴴ) :
    ∃ P : OPat (Site 2) 4, OSpec P (CA ∪ CB) (EA ∪ EB) inA out' ∧
      P.Realizes r s (frm 4 a' b' * (G4 * G) * F0) := by
  obtain ⟨P, hP, hR⟩ := glue_spec σ hA hB hio (fun a ha hb => hov a hb ha) hBE out' h1 h2 hrA hrB
  refine ⟨P, hP, realizes_congr ?_ hR⟩
  rw [hU]
  have hu : (frm 4 a b)ᴴ * frm 4 a b = 1 := frm_conjTranspose_mul a b
  calc frm 4 a' b' * G4 * (frm 4 a b)ᴴ * (frm 4 a b * G * F0)
      = frm 4 a' b' * G4 * ((frm 4 a b)ᴴ * frm 4 a b) * G * F0 := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ## The pieces' frame forms on the four wires -/

lemma op1_eq_prodOp (A : M2) : op1 A = prodOp fun _ : Fin 1 => A := by
  ext x y
  simp [op1, prodOp_apply]

/-- **A one-wire piece on wire `w`**. -/
lemma emb1 (w : Fin 4) (A : M2) (a b a' b' : ℕ → Fin 2)
    (hoff : ∀ j : Fin 4, j ≠ w → a' j = a j ∧ b' j = b j) :
    embed (PAULI.wire w) (op1 (pz (a' w) (b' w) * A * (pz (a w) (b w))ᴴ)) =
      frm 4 a' b' * onW 4 w A * (frm 4 a b)ᴴ := by
  have h : op1 (pz (a' w) (b' w) * A * (pz (a w) (b w))ᴴ) =
      fk (PAULI.wire w) a' b' * op1 A * (fk (PAULI.wire w) a b)ᴴ := by
    rw [op1_mul, op1_mul, op1_conjTranspose, fk, fk, op1_eq_prodOp (pz _ _), op1_eq_prodOp (pz _ _)]
    rfl
  rw [h]
  exact emb_frame _ _ _ (emb_onW w A) (fun F hF => comm_onW w A F fun k hk => by
      rw [show k = w from Fin.ext hk]; exact hF 0) a b a' b'
    fun j hj => hoff j fun h => hj 0 h.symm

/-- **The `R_zzz` pattern on the wires `σ`** (the consecutive wires `i, i + 1, i + 2` in some order). -/
lemma emb3 (σ : Fin 3 ↪ Fin 4) (i : ℕ) (hi : i + 2 < 4)
    (hσ : ∀ j : Fin 4, (∃ k, σ k = j) ↔ ((j : ℕ) = i ∨ (j : ℕ) = i + 1 ∨ (j : ℕ) = i + 2))
    (E F : Fin 3 → Fin 2) (a b a' b' : ℕ → Fin 2) (ha : ∀ k, a' (σ k) = E k + a (σ k))
    (hb : ∀ k, b' (σ k) = F k + b (σ k))
    (hoff : ∀ j : Fin 4, (∀ k, σ k ≠ j) → a' j = a j ∧ b' j = b j) (φ : ℝ) :
    embed σ (zxProd (fun k => E k + a (σ k)) (fun k => F k + b (σ k)) * rzzz φ *
        (zxProd (fun k => a (σ k)) (fun k => b (σ k)))ᴴ) =
      frm 4 a' b' * rzzzW 4 i φ * (frm 4 a b)ᴴ := by
  have h : zxProd (fun k => E k + a (σ k)) (fun k => F k + b (σ k)) = fk σ a' b' := by
    show siteProd _ = prodOp _
    congr 1
    funext k
    rw [ha, hb]
    rfl
  rw [h]
  exact emb_frame σ _ _ (emb_rzzz σ i hi hσ φ) (fun F hF => comm_rzzzW i φ F fun k hk => by
      obtain ⟨k', rfl⟩ := (hσ k).2 hk
      exact hF k') a b a' b' hoff

/-- **The `R_zz` pattern on the wires `i, i + 1`**. -/
lemma emb2 (i : ℕ) (hi : i + 1 < 4) (E F : Fin 2 → Fin 2) (a b a' b' : ℕ → Fin 2)
    (ha : ∀ k, a' (pairW 4 (i + 1) (by omega) hi k) = E k + a (pairW 4 (i + 1) (by omega) hi k))
    (hb : ∀ k, b' (pairW 4 (i + 1) (by omega) hi k) = F k + b (pairW 4 (i + 1) (by omega) hi k))
    (hoff : ∀ j : Fin 4, (j : ℕ) ≠ i → (j : ℕ) ≠ i + 1 → a' j = a j ∧ b' j = b j) (θ : ℝ) :
    embed (pairW 4 (i + 1) (by omega) hi)
        (zxProd (fun k => E k + a (pairW 4 (i + 1) (by omega) hi k))
            (fun k => F k + b (pairW 4 (i + 1) (by omega) hi k)) * rzz θ *
          (zxProd (fun k => a (pairW 4 (i + 1) (by omega) hi k))
            (fun k => b (pairW 4 (i + 1) (by omega) hi k)))ᴴ) =
      frm 4 a' b' * rzzW 4 i θ * (frm 4 a b)ᴴ := by
  have h : zxProd (fun k => E k + a (pairW 4 (i + 1) (by omega) hi k))
      (fun k => F k + b (pairW 4 (i + 1) (by omega) hi k)) = fk (pairW 4 (i + 1) (by omega) hi) a' b' := by
    show siteProd _ = prodOp _
    congr 1
    funext k
    rw [ha, hb]
    rfl
  rw [h]
  refine emb_frame _ _ _ (emb_rzz i hi θ) (fun F hF => comm_rzzW i θ F fun k hk => ?_) a b a' b'
    fun j hj => hoff j (fun h => hj 0 (Fin.ext (by rw [pairW_zero, h]; omega)))
      (fun h => hj 1 (Fin.ext (by rw [pairW_one, h])))
  rcases hk with hk | hk
  · have := hF 0
    rwa [show pairW 4 (i + 1) (by omega) hi 0 = k from Fin.ext (by rw [pairW_zero, hk]; omega)] at this
  · have := hF 1
    rwa [show pairW 4 (i + 1) (by omega) hi 1 = k from Fin.ext (by rw [pairW_one, hk])] at this

/-! ## The idle start -/

/-- The four inputs of a panel as idle wires. -/
def w4 : Fin 4 ↪ Site 2 :=
  ⟨hIn, fun i j h => by revert i j; decide⟩

lemma idle4Spec : OSpec (OPat.idle w4) (Finset.univ.map w4) ∅ hIn hIn :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Pieces placed by `hMerge` -/

lemma hMerge_injOn {C : Finset (Site 2)} (h : ∀ p ∈ C, ∀ q ∈ C, hMerge p = hMerge q → p = q) :
    Set.InjOn hMerge C :=
  fun p hp q hq hpq => h p hp q hq hpq

/-- **No edge between two inputs, after the placement by `hMerge`**: read on the drawn piece. -/
lemma hBE_map {k : ℕ} {C : Finset (Site 2)} (hinj : Set.InjOn hMerge C) {inB : Fin k → Site 2}
    (hin : ∀ i, inB i ∈ C) (h : ∀ i i', s(inB i, inB i') ∉ latEdges C) :
    ∀ i i', s(hMerge (inB i), hMerge (inB i')) ∉ (latEdges C).image (Sym2.map hMerge) := by
  intro i i' hm
  obtain ⟨e, he, heq⟩ := Finset.mem_image.1 hm
  have hs := Finset.mem_sym2_iff.1 (latEdges_sub C he)
  induction e using Sym2.ind with
  | h c d =>
    have hc := hs c (Sym2.mem_mk_left c d)
    have hd := hs d (Sym2.mem_mk_right c d)
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hinj hc (hin i) h1, hinj hd (hin i') h2] at he
      exact h i i' he
    · rw [hinj hc (hin i') h1, hinj hd (hin i) h2, Sym2.eq_swap] at he
      exact h i i' he

/-- **Shared qubits with a piece placed by `hMerge`**, read on the drawn piece. -/
lemma hov_map {k : ℕ} {C CA : Finset (Site 2)} {inB : Fin k → Site 2}
    (h : ∀ x ∈ C, hMerge x ∈ CA → ∃ i, hMerge (inB i) = hMerge x) :
    ∀ a ∈ C.image hMerge, a ∈ CA → ∃ i, hMerge (inB i) = a := by
  intro a ha hA
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  exact h x hx hA

/-! ## The qubits and edges of the glued panel

The panel's lattice edges are those of its pieces (`latEdges_union`: every lattice edge between a piece
and the pieces before it joins a shared qubit), and `hMerge` moves only the qubits of the pieces at the
end of a red arrow (`image_fix`, `image_fixE`). -/

lemma latEdges_mono {A B : Finset (Site 2)} (h : A ⊆ B) : latEdges A ⊆ latEdges B := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨hpp, hg⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpp
  exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h h1, h h2⟩, hg⟩, rfl⟩

/-- **The lattice edges of a union** are the parts' lattice edges, when every lattice edge between the
parts lies inside one of them. -/
lemma latEdges_union {A B : Finset (Site 2)}
    (h : ∀ x ∈ A, ∀ y ∈ B, (y - x ∈ gamma 2 ∨ x - y ∈ gamma 2) → x ∈ B ∨ y ∈ A) :
    latEdges (A ∪ B) = latEdges A ∪ latEdges B := by
  refine Finset.Subset.antisymm (fun e he => ?_)
    (Finset.union_subset (latEdges_mono Finset.subset_union_left)
      (latEdges_mono Finset.subset_union_right))
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨hpp, hg⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpp
  have inA : p.1 ∈ A → p.2 ∈ A → s(p.1, p.2) ∈ latEdges A ∪ latEdges B := fun a b =>
    Finset.mem_union_left _
      (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a, b⟩, hg⟩, rfl⟩)
  have inB : p.1 ∈ B → p.2 ∈ B → s(p.1, p.2) ∈ latEdges A ∪ latEdges B := fun a b =>
    Finset.mem_union_right _
      (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a, b⟩, hg⟩, rfl⟩)
  rcases Finset.mem_union.1 h1 with a1 | b1 <;> rcases Finset.mem_union.1 h2 with a2 | b2
  · exact inA a1 a2
  · rcases h _ a1 _ b2 (Or.inl hg) with hb | ha
    · exact inB hb b2
    · exact inA a1 ha
  · rcases h _ a2 _ b1 (Or.inr hg) with hb | ha
    · exact inB b1 hb
    · exact inA ha a2
  · exact inB b1 b2

/-- A piece whose qubits `hMerge` fixes is its own image. -/
lemma image_fix {P : Finset (Site 2)} (h : ∀ a ∈ P, hMerge a = a) : P.image hMerge = P := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rwa [h b hb]
  · intro ha
    exact ⟨a, ha, h a ha⟩

/-- The same for its lattice edges. -/
lemma image_fixE {P : Finset (Site 2)} (h : ∀ a ∈ P, hMerge a = a) :
    (latEdges P).image (Sym2.map hMerge) = latEdges P := by
  have hm : ∀ e ∈ latEdges P, Sym2.map hMerge e = e := by
    intro e he
    have hs := Finset.mem_sym2_iff.1 (latEdges_sub P he)
    induction e using Sym2.ind with
    | h c d =>
      rw [Sym2.map_mk, h c (hs c (Sym2.mem_mk_left c d)), h d (hs d (Sym2.mem_mk_right c d))]
  ext e
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    rwa [hm e' he']
  · intro he
    exact ⟨e, he, hm e he⟩

/-! ## The directions on panel V's sites, for either panel

Panel W's symbols are panel V's and two more, `(41,5)` and `(44,6)`, outside panel V's sites; so on those sites
the directions of both panels are given by the same two rules (`last` picks the panel). -/

section Dirs

variable (last : Bool) (φ g : ℝ) (f : ExpsN) (t : Site 2 → Fin 2)

lemma hMerge_sym : ∀ p ∈ vSymbols, hMerge p = p := by
  decide

lemma mem_hSymbols {p : Site 2} (hp : p ∈ vSymbols) : p ∈ hSymbols last := by
  cases last
  · exact hp
  · exact Finset.mem_union_left _ hp

lemma not_mem_hSymbols {p : Site 2} (hp : p ∉ wSymbols) : p ∉ hSymbols last := by
  cases last
  · exact fun h => hp (Finset.mem_union_left _ h)
  · exact hp

lemma dir_sym {p : Site 2} (hp : p ∈ vSymbols) :
    hDir last φ g f t (hMerge p) = xyDir (hAngle last φ g f t p) := by
  rw [hMerge_sym p hp, hDir, ite_eq_left (mem_hSymbols last hp)]

lemma dir_x {p : Site 2} (hp : hMerge p ∉ wSymbols) : hDir last φ g f t (hMerge p) = xDir := by
  rw [hDir, ite_eq_right (not_mem_hSymbols last hp)]

lemma xyDir_neg (X : Fin 2) (v : ℝ) : xyDir (-(psign X * v)) = xyDir (psign X * -v) := by
  rw [mul_neg]

end Dirs

/-! ## Helpers for the assembly -/

lemma dir_fix {R : Site 2 → EuclideanSpace ℝ (Fin 3)} {p : Site 2} {X Y : Fin 2} {v w : ℝ}
    (h : R p = xyDir (psign X * v)) (hXY : X = Y) (hvw : v = w) : R p = xyDir (psign Y * w) := by
  rw [h, hXY, hvw]

lemma dir_fixN {R : Site 2 → EuclideanSpace ℝ (Fin 3)} {p : Site 2} {X Y : Fin 2} {v w : ℝ}
    (h : R p = xyDir (-(psign X * v))) (hXY : X = Y) (hvw : -v = w) : R p = xyDir (psign Y * w) := by
  rw [h, hXY, ← hvw, mul_neg]

lemma dir_fixC {R : Site 2 → EuclideanSpace ℝ (Fin 3)} {p : Site 2} {X Y : Fin 2} {v w : ℝ}
    (h : R p = xyDir (-(psign X * v))) (hXY : X = Y) (hvw : v = w) : R p = xyDir (-(psign Y * w)) := by
  rw [h, hXY, hvw]

lemma dir_zero {R : Site 2 → EuclideanSpace ℝ (Fin 3)} {p : Site 2} (X : Fin 2)
    (h : R p = xDir) : R p = xyDir (psign X * -0) := by
  rw [h, neg_zero, mul_zero, QCertBench.CLUSTERGATES.xyDir_zero_eq]

/-- A pattern whose qubits are all their own `hMerge`-image realizes with the qubit-level directions and
outcomes what it realizes with those read through `hMerge`. -/
lemma realizes_merge {n : ℕ} {P : OPat (Site 2) n} {r : Site 2 → EuclideanSpace ℝ (Fin 3)}
    {s : Site 2 → Fin 2} {U : Op n} (hid : ∀ a ∈ P.C, hMerge a = a)
    (h : P.Realizes (fun p => r (hMerge p)) (fun p => s (hMerge p)) U) : P.Realizes r s U :=
  transport (Site 2) (Site 2) n P P id _ _ r s U (Set.injOn_id _) (by rw [Finset.image_id])
    (fun _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) (fun a ha => by simp only [id, hid a ha])
    (fun a ha => by simp only [id, hid a ha]) h

/-- **A one-wire piece on wire `w`, with the entering exponents named**. -/
lemma emb1' (w : Fin 4) (A : M2) (a b : ℕ → Fin 2) (aw bw : Fin 2) (ha : a w = aw) (hb : b w = bw)
    (p q : Fin 2) :
    embed (PAULI.wire w) (op1 (pz p q * A * (pz aw bw)ᴴ)) =
      frm 4 (Function.update a w p) (Function.update b w q) * onW 4 w A * (frm 4 a b)ᴴ := by
  have h := emb1 w A a b (Function.update a w p) (Function.update b w q)
    (fun j hj => ⟨Function.update_of_ne (fun h => hj (Fin.ext h)) _ _,
      Function.update_of_ne (fun h => hj (Fin.ext h)) _ _⟩)
  rw [Function.update_self, Function.update_self, ha, hb] at h
  exact h

/-- The wires of the four `R_zzz` patterns of panel V: `(0,1,2)`, `(2,1,0)`, `(1,2,3)`, `(3,2,1)`. -/
def σ012 : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2], by decide⟩
def σ210 : Fin 3 ↪ Fin 4 := ⟨![2, 1, 0], by decide⟩
def σ123 : Fin 3 ↪ Fin 4 := ⟨![1, 2, 3], by decide⟩
def σ321 : Fin 3 ↪ Fin 4 := ⟨![3, 2, 1], by decide⟩

/-- **The `R_zzz` pattern on the wires `σ`, with the entering exponents named**. -/
lemma emb3' (σ : Fin 3 ↪ Fin 4) (i : ℕ) (hi : i + 2 < 4)
    (hσ : ∀ j : Fin 4, (∃ k, σ k = j) ↔ ((j : ℕ) = i ∨ (j : ℕ) = i + 1 ∨ (j : ℕ) = i + 2))
    (h01 : ((σ 0 : Fin 4) : ℕ) ≠ σ 1) (h02 : ((σ 0 : Fin 4) : ℕ) ≠ σ 2) (h12 : ((σ 1 : Fin 4) : ℕ) ≠ σ 2)
    (E F : Fin 3 → Fin 2) (a b : ℕ → Fin 2) (aw bw : Fin 3 → Fin 2) (ha : ∀ k, a (σ k) = aw k)
    (hb : ∀ k, b (σ k) = bw k) (φ : ℝ) :
    embed σ (zxProd (fun k => E k + aw k) (fun k => F k + bw k) * rzzz φ * (zxProd aw bw)ᴴ) =
      frm 4 (Function.update (Function.update (Function.update a (σ 0) (E 0 + aw 0)) (σ 1) (E 1 + aw 1))
          (σ 2) (E 2 + aw 2))
        (Function.update (Function.update (Function.update b (σ 0) (F 0 + bw 0)) (σ 1) (F 1 + bw 1))
          (σ 2) (F 2 + bw 2)) * rzzzW 4 i φ * (frm 4 a b)ᴴ := by
  have haw : aw = fun k => a (σ k) := funext fun k => (ha k).symm
  have hbw : bw = fun k => b (σ k) := funext fun k => (hb k).symm
  subst haw hbw
  refine emb3 σ i hi hσ E F a b _ _ (fun k => ?_) (fun k => ?_) (fun j hj => ⟨?_, ?_⟩) φ
  · fin_cases k <;> simp [h01, h02, h12]
  · fin_cases k <;> simp [h01, h02, h12]
  · have h0 : (j : ℕ) ≠ σ 0 := fun h => hj 0 (Fin.ext h.symm)
    have h1 : (j : ℕ) ≠ σ 1 := fun h => hj 1 (Fin.ext h.symm)
    have h2 : (j : ℕ) ≠ σ 2 := fun h => hj 2 (Fin.ext h.symm)
    simp [h0, h1, h2]
  · have h0 : (j : ℕ) ≠ σ 0 := fun h => hj 0 (Fin.ext h.symm)
    have h1 : (j : ℕ) ≠ σ 1 := fun h => hj 1 (Fin.ext h.symm)
    have h2 : (j : ℕ) ≠ σ 2 := fun h => hj 2 (Fin.ext h.symm)
    simp [h0, h1, h2]

/-- **The `R_zz` pattern on the wires `0, 1`, with the entering exponents named**. -/
lemma emb2' (E F : Fin 2 → Fin 2) (a b : ℕ → Fin 2) (aw bw : Fin 2 → Fin 2) (ha : ∀ k : Fin 2, a (k : ℕ) = aw k)
    (hb : ∀ k : Fin 2, b (k : ℕ) = bw k) (θ : ℝ) :
    embed (pairW 4 1 (by omega) (by omega))
        (zxProd (fun k => E k + aw k) (fun k => F k + bw k) * rzz θ * (zxProd aw bw)ᴴ) =
      frm 4 (Function.update (Function.update a 0 (E 0 + aw 0)) 1 (E 1 + aw 1))
        (Function.update (Function.update b 0 (F 0 + bw 0)) 1 (F 1 + bw 1)) * rzzW 4 0 θ * (frm 4 a b)ᴴ := by
  have hp : ∀ k : Fin 2, ((pairW 4 1 (by omega) (by omega) k : Fin 4) : ℕ) = k := by
    intro k
    fin_cases k <;> rfl
  have haw : aw = fun k => a (pairW 4 (0 + 1) (by omega) (by omega) k) := funext fun k => by
    rw [hp, ha]
  have hbw : bw = fun k => b (pairW 4 (0 + 1) (by omega) (by omega) k) := funext fun k => by
    rw [hp, hb]
  subst haw hbw
  refine emb2 0 (by omega) E F a b _ _ (fun k => ?_) (fun k => ?_) (fun j h0 h1 => ⟨?_, ?_⟩) θ
  · fin_cases k <;> simp [hp]
  · fin_cases k <;> simp [hp]
  · simp [h0, h1]
  · simp [h0, h1]

/-! ## Tactics for the assembly -/

/-! Sums of outcomes are in `Fin 2`, where a repeated outcome cancels. `abel` knows only commutative
groups, so `gf2` puts both sides in `abel_nf`'s normal form and then removes the multiples of 2. -/

lemma fin2_zsmul_two (x : Fin 2) : (2 : ℤ) • x = 0 := by fin_cases x <;> rfl
lemma fin2_zsmul_three (x : Fin 2) : (3 : ℤ) • x = x := by fin_cases x <;> rfl
lemma fin2_zsmul_four (x : Fin 2) : (4 : ℤ) • x = 0 := by fin_cases x <;> rfl
lemma fin2_zsmul_five (x : Fin 2) : (5 : ℤ) • x = x := by fin_cases x <;> rfl
lemma fin2_zsmul_six (x : Fin 2) : (6 : ℤ) • x = 0 := by fin_cases x <;> rfl
lemma fin2_zsmul_seven (x : Fin 2) : (7 : ℤ) • x = x := by fin_cases x <;> rfl

/-- Close an equation of sums in `Fin 2`. -/
macro "gf2" : tactic => `(tactic| (abel_nf <;> simp only [fin2_zsmul_two, fin2_zsmul_three,
  fin2_zsmul_four, fin2_zsmul_five, fin2_zsmul_six, fin2_zsmul_seven, zero_add, add_zero]))

/-- Unfold the outcome sums of `Model.lean` and compare in `Fin 2`. -/
macro "hsums" : tactic => `(tactic| (simp only [sPhiM012, sPhiP012, sPhiM123, sPhiP123, sPhi01, sPsiM1a,
  sPsiM3a, sPsi3a, sChiPa, sPsiM4a, sPsiM2a, sPsi2a, sPhiMa, sPsi4b, sChiMb, sPsiM3b, sPhiPb, sPsi1b, sPsiM2b,
  sPsi2b, sPsiM1c, sPsiM3c, sPsi3c, sChiPc, sPsiM4c, sPsiM2c, sPsi2c, sPsi4d, sChiMd, sPsiM3d, sPsi3d, sPsi1d,
  sPsiM2d, sPsi2d, sZa, sXa, sZb, sXb, sZc, sXc, sZd, sXd, Int.reduceAdd] <;> gf2))

/-- `hsums`, also evaluating vector entries and integer sums of the moved patterns' sites. -/
macro "hsumsv" : tactic => `(tactic| (simp only [sPhiM012, sPhiP012, sPhiM123, sPhiP123, sPhi01, sPsiM1a,
  sPsiM3a, sPsi3a, sChiPa, sPsiM4a, sPsiM2a, sPsi2a, sPhiMa, sPsi4b, sChiMb, sPsiM3b, sPhiPb, sPsi1b, sPsiM2b,
  sPsi2b, sPsiM1c, sPsiM3c, sPsi3c, sChiPc, sPsiM4c, sPsiM2c, sPsi2c, sPsi4d, sChiMd, sPsiM3d, sPsi3d, sPsi1d,
  sPsiM2d, sPsi2d, sZa, sXa, sZb, sXb, sZc, sXc, sZd, sXd, Matrix.cons_val_zero, Matrix.cons_val_one,
  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.reduceAdd] <;> gf2))

/-- Evaluate `hAngle` at a concrete site of panel V. -/
macro "hang" : tactic => `(tactic| (simp only [hAngle, sq_eq_sq, Int.reduceEq, false_and, and_false, and_self,
  Bool.false_eq_true, ↓reduceIte]))

/-- Compare an exponent of the frame after the last piece with the byproduct (S75)–(S82) (`panelOut`). -/
macro "hfin" : tactic => `(tactic| (simp [Function.update_apply, panelOut, σ012, σ210, σ123, σ321, e31, e32, e33,
  f31, f32, f33, q3, planeMap_sq', Int.reduceAdd, sPhiM012, sPhiP012, sPhiM123, sPhiP123, sPhi01, sPsiM1a,
  sPsiM3a, sPsi3a, sChiPa, sPsiM4a, sPsiM2a, sPsi2a, sPhiMa, sPsi4b, sChiMb, sPsiM3b, sPhiPb, sPsi1b, sPsiM2b,
  sPsi2b, sPsiM1c, sPsiM3c, sPsi3c, sChiPc, sPsiM4c, sPsiM2c, sPsi2c, sPsi4d, sChiMd, sPsiM3d, sPsi3d, sPsi1d,
  sPsiM2d, sPsi2d, sZa, sXa, sZb, sXb, sZc, sXc, sZd, sXd] <;> gf2))

/-- Evaluate a frame built by `Function.update` and compare in `Fin 2`. -/
macro "fsum" : tactic => `(tactic| (simp [Function.update_apply, σ012, σ210, σ123, σ321, e31, e32, e33, f31,
  f32, f33, q3, planeMap_sq', Int.reduceAdd] <;> gf2))

end

end QCertBench.HUBBARDMBQC
