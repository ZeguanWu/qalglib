import QCertBench.CLUSTERLAYOUT.Cells

/-!
# CLUSTERLAYOUT: the layers and their sequence

* `pads m`: `m + 1` padding cells, one above the other.
* `col c r i`: a column of `i` padding cells, the cell `c`, and `r` padding cells, the lowest first.
* `layerGad`: the column on `N` lanes with `c` at lane `i`, at `(x, 0)`–`(x + 8, 0)`; it realizes
  `c.op` on the lanes `i, …, i + c.w − 1` (`Spec.op`).
* `layout`: layers one after the other; it realizes the product of their gates (`specsOp`).
-/

namespace QCertBench.CLUSTERLAYOUT

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER2DUNIV

noncomputable section

/-- A gate on wires of wires (the argument of item AE's `embed_trans`, repeated here so that this
item does not import item AE). -/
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

/-- The lanes `i, …, i + k − 1` of `M` lanes. -/
def lane (i k M : ℕ) (h : i + k ≤ M) : Fin k ↪ Fin M :=
  ⟨fun j => ⟨i + j, by have := j.2; omega⟩, fun a b hab => by ext; simpa using congrArg Fin.val hab⟩

@[simp] lemma lane_val (i k M : ℕ) (h : i + k ≤ M) (j : Fin k) : (lane i k M h j : ℕ) = i + j :=
  rfl

/-! ## Columns of cells -/

/-- **`m + 1` padding cells**, the lowest first, at `(x, y)`–`(x + 8, y)`. -/
def pads (H : Hyps) : (m : ℕ) → (x y : ℤ) → Gad (m + 1) x (x + 8) y
  | 0, x, y => padCell H x y
  | m + 1, x, y => par (pads H m x y) (padCell H x (y + 2 * ((m + 1 : ℕ) : ℤ))) H.sb

lemma pads_syms (H : Hyps) (m : ℕ) (x y : ℤ) : symsOp (pads H m x y).syms = 1 := by
  induction m with
  | zero => exact padCell_syms H x y
  | succ m ih =>
    rw [pads, par_syms, symsOp_append, symsOp_mapL, symsOp_mapR, ih, padCell_syms,
      DENSITY.kron_mul_kron, mul_one, mul_one, DENSITY.kron_one_one]

/-- **The cell `c` with `r` padding cells above it.** -/
def cellPads (H : Hyps) (c : Cell) : (r : ℕ) → (x y : ℤ) → Gad (c.w + r) x (x + 8) y
  | 0, x, y => cellGad H c x y
  | r + 1, x, y => par (cellGad H c x y) (pads H r x (y + 2 * c.w)) H.sb

lemma cellPads_syms (H : Hyps) (c : Cell) (r : ℕ) (x y : ℤ) :
    symsOp (cellPads H c r x y).syms = embed (lane 0 c.w (c.w + r) (by omega)) c.op := by
  cases r with
  | zero =>
    show symsOp (cellGad H c x y).syms = embed (lane 0 c.w c.w (by omega)) c.op
    rw [cellGad_syms, show lane 0 c.w c.w (by omega) = Function.Embedding.refl _ by ext j; simp,
      embed_refl]
  | succ r =>
    rw [cellPads, par_syms, symsOp_append, symsOp_mapL, symsOp_mapR, cellGad_syms, pads_syms,
      DENSITY.kron_mul_kron, one_mul, mul_one, ← DENSITY.embed_castAddEmb_eq_kron]
    congr 1
    ext j
    simp

/-- The number of lanes of a column. -/
def colW (c : Cell) (r : ℕ) : ℕ → ℕ
  | 0 => c.w + r
  | i + 1 => i + 1 + (c.w + r)

/-- **A column**: `i` padding cells, the cell `c`, then `r` padding cells, at `(x, 0)`–`(x + 8, 0)`. -/
def col (H : Hyps) (c : Cell) (r : ℕ) : (i : ℕ) → (x : ℤ) → Gad (colW c r i) x (x + 8) 0
  | 0, x => cellPads H c r x 0
  | i + 1, x => par (pads H i x 0) (cellPads H c r x (0 + 2 * ((i + 1 : ℕ) : ℤ))) H.sb

lemma col_syms (H : Hyps) (c : Cell) (r i : ℕ) (x : ℤ) (h : i + c.w ≤ colW c r i) :
    symsOp (col H c r i x).syms = embed (lane i c.w (colW c r i) h) c.op := by
  cases i with
  | zero => exact cellPads_syms H c r x 0
  | succ i =>
    show symsOp (par (pads H i x 0) (cellPads H c r x (0 + 2 * ((i + 1 : ℕ) : ℤ))) H.sb).syms =
      embed (lane (i + 1) c.w (i + 1 + (c.w + r)) h) c.op
    rw [par_syms, symsOp_append, symsOp_mapL, symsOp_mapR, pads_syms, cellPads_syms,
      DENSITY.kron_mul_kron, one_mul, mul_one, ← DENSITY.embed_natAddEmb_eq_kron, ← embed_trans']
    congr 1
    ext j
    show i + 1 + (0 + (j : ℕ)) = i + 1 + j
    omega

/-! ## Layers -/

/-- A placed gate simulation on `k = k'` logical qubits, read on `k'`. -/
def Gad.castK {k k' : ℕ} (hk : k = k') {x₀ x₁ y₀ : ℤ} (G : Gad k x₀ x₁ y₀) : Gad k' x₀ x₁ y₀ :=
  hk ▸ G

lemma castK_syms {k k' : ℕ} (hk : k = k') {x₀ x₁ y₀ : ℤ} (G : Gad k x₀ x₁ y₀) {i w : ℕ}
    (hi : i + w ≤ k) (hi' : i + w ≤ k') (U : Op w) (hG : symsOp G.syms = embed (lane i w k hi) U) :
    symsOp (G.castK hk).syms = embed (lane i w k' hi') U := by
  subst hk
  exact hG

lemma colW_eq (c : Cell) (N i : ℕ) (h : i + c.w ≤ N) : colW c (N - i - c.w) i = N := by
  cases i <;> simp only [colW] <;> omega

/-- A layer: the cell `c` at lane `i` of `N` lanes, padding elsewhere. -/
structure Spec (N : ℕ) where
  i : ℕ
  c : Cell
  h : i + c.w ≤ N

/-- The gate of a layer: the gate of its cell on its lanes. -/
def Spec.op {N : ℕ} (M : Spec N) : Op N :=
  embed (lane M.i M.c.w N M.h) M.c.op

/-- **A layer placed** at `(x, 0)`–`(x + 8, 0)`. -/
def layerGad (H : Hyps) {N : ℕ} (M : Spec N) (x : ℤ) : Gad N x (x + 8) 0 :=
  (col H M.c (N - M.i - M.c.w) M.i x).castK (colW_eq M.c N M.i M.h)

lemma layerGad_syms (H : Hyps) {N : ℕ} (M : Spec N) (x : ℤ) :
    symsOp (layerGad H M x).syms = M.op :=
  castK_syms _ _ (by rw [colW_eq M.c N M.i M.h]; exact M.h) M.h _ (col_syms H _ _ _ x _)

/-- The gate of a sequence of layers, the first acting first. -/
def specsOp {N : ℕ} : List (Spec N) → Op N
  | [] => 1
  | M :: Ms => specsOp Ms * M.op

/-- **The layers one after the other**, from `(x, 0)`. -/
def layout (H : Hyps) {N : ℕ} : (M : Spec N) → (Ms : List (Spec N)) → (x : ℤ) →
    Gad N x (x + 8 * ((Ms.length + 1 : ℕ) : ℤ)) 0
  | M, [], x => (layerGad H M x).recast rfl (by simp only [List.length_nil]; push_cast; ring) rfl
  | M, M' :: Ms, x => (seq (layerGad H M x) (layout H M' Ms (x + 8)) H.co).recast rfl
      (by simp only [List.length_cons]; push_cast; ring) rfl

lemma layout_syms (H : Hyps) {N : ℕ} (M : Spec N) (Ms : List (Spec N)) (x : ℤ) :
    symsOp (layout H M Ms x).syms = specsOp (M :: Ms) := by
  induction Ms generalizing M x with
  | nil =>
    rw [layout, recast_syms, layerGad_syms]
    simp [specsOp]
  | cons M' Ms ih =>
    rw [layout, recast_syms, seq_syms, symsOp_append, ih, layerGad_syms]
    rfl

end

end QCertBench.CLUSTERLAYOUT
