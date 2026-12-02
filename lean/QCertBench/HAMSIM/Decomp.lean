import QCertBench.HAMSIM.Colour
import QCertBench.CIRCUIT.Basic

/-!
# HAMSIM: BACS Lemma 2, the decomposition

BACS's black-box function `g(x, i, j, ν)` (`gRow`), with its three cases, and the query algorithm that
computes it (`gQ`). The chain of a vertex is `chainV`, and the index `ν(x, i, j)` is `nuX`.

* `nuX_ne`: if the edge `(w, x)` has the label `(i, j)`, then `ν(w, i, j) ≠ ν(x, i, j)`;
* `gRow_partner`: the partner of the partner of `x` is `x`, with the conjugate value (BACS: "the
  uniqueness of the labeling ensures that cases 2 and 3 are mutually exclusive");
* `sum_rowPiece`: `∑_c H_c = H`;
* `norm_rowPiece_le`: `‖H_c‖ ≤ ‖H‖`, the fact BACS cites from ATS (rule 4).

BACS counts `2(z_n + 2)` queries for `g`, sharing the queries of the chains of `x` and of the vertex
before it; `gQ` does not share them and asks at most `4(z_n + 2)` (`ITEM.md`, R8).
-/

namespace QCertBench.HAMSIM

open QCertBench.CIRCUIT QCertBench.Sparse Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

/-- Row and value. -/
abbrev Ans (n b : ℕ) : Type := Qubits n × Qubits b

/-! ## Trees: bind and depth -/

namespace QueryTree

variable {A R O O' : Type}

/-- Sequencing of query algorithms. -/
def bind : QueryTree A R O → (O → QueryTree A R O') → QueryTree A R O'
  | ret o, k => k o
  | ask a c, k => ask a fun r => bind (c r) k

theorem run_bind (f : A → R) (q : QueryTree A R O) (k : O → QueryTree A R O') :
    (bind q k).run f = (k (q.run f)).run f := by
  induction q with
  | ret o => rfl
  | ask a c ih => exact ih (f a)

theorem DepthLE.mono {q : QueryTree A R O} {T T' : ℕ} (h : q.DepthLE T) (hT : T ≤ T') :
    q.DepthLE T' := by
  induction q generalizing T T' with
  | ret o => trivial
  | ask a c ih =>
    cases T with
    | zero => exact absurd h (by simp [DepthLE])
    | succ T =>
      cases T' with
      | zero => omega
      | succ T' => exact fun r => ih r (h r) (by omega)

theorem DepthLE.bind {q : QueryTree A R O} {k : O → QueryTree A R O'} {T T' : ℕ}
    (h : q.DepthLE T) (hk : ∀ o, (k o).DepthLE T') : (QueryTree.bind q k).DepthLE (T + T') := by
  induction q generalizing T with
  | ret o => exact (hk o).mono (by omega)
  | ask a c ih =>
    cases T with
    | zero => exact absurd h (by simp [DepthLE])
    | succ T =>
      rw [show T + 1 + T' = (T + T') + 1 by ring]
      exact fun r => ih r (h r)

end QueryTree

open QueryTree

/-! ## The chains and the index `ν` -/

section Defs

variable {n d b : ℕ}

/-- BACS's chain of a vertex, for the label `(i, j)`: `x_{l+1} = f_y(x_l, i)`, as long as it is larger
than `x_l` and `f_y(x_{l+1}, j) = x_l`, at most `c` edges. -/
def chainV (f : Qubits n → Fin d → Ans n b) (i j : Fin d) : ℕ → Qubits n → List (Qubits n)
  | 0, x => [x]
  | c + 1, x =>
    if toNat x < toNat (f x i).1 ∧ (f (f x i).1 j).1 = x then x :: chainV f i j c (f x i).1 else [x]

/-- The index of a chain, by BACS's scheme with `z_n` rounds. -/
def nuList (n : ℕ) (l : List (Qubits n)) : ℕ :=
  nuOf (zn n) (l.map toNat)

/-- BACS's `ν(x, i, j)`: the chain with up to `z_n + 1` edges. -/
def nuX (f : Qubits n → Fin d → Ans n b) (i j : Fin d) (x : Qubits n) : ℕ :=
  nuList n (chainV f i j (zn n + 1) x)

/-- BACS's black-box function `g(x, i, j, ν)`, with its three cases. -/
def gRow (code : ValueCode b) (f : Qubits n → Fin d → Ans n b) (c : Colour d) (x : Qubits n) :
    Ans n b :=
  if (f x c.1).1 = x ∧ c.1 = c.2.1 ∧ (c.2.2 : ℕ) = 0 then f x c.1
  else if toNat x < toNat (f x c.1).1 ∧ (f (f x c.1).1 c.2.1).1 = x ∧
      nuX f c.1 c.2.1 x = (c.2.2 : ℕ) then f x c.1
  else if toNat (f x c.2.1).1 < toNat x ∧ (f (f x c.2.1).1 c.1).1 = x ∧
      nuX f c.1 c.2.1 (f x c.2.1).1 = (c.2.2 : ℕ) then f x c.2.1
  else (x, code.zero)

/-- The query algorithm of a chain. -/
def chainQ (b : ℕ) (i j : Fin d) :
    ℕ → Qubits n → QueryTree (Qubits n × Fin d) (Ans n b) (List (Qubits n))
  | 0, x => ret [x]
  | c + 1, x =>
    ask (x, i) fun a =>
      if toNat x < toNat a.1 then
        ask (a.1, j) fun e =>
          if e.1 = x then bind (chainQ b i j c a.1) fun l => ret (x :: l) else ret [x]
      else ret [x]

theorem run_chainQ (f : Qubits n → Fin d → Ans n b) (i j : Fin d) :
    ∀ (c : ℕ) (x : Qubits n), (chainQ b i j c x).run (fun a => f a.1 a.2) = chainV f i j c x
  | 0, _ => rfl
  | c + 1, x => by
    simp only [chainQ, run, chainV]
    by_cases h1 : toNat x < toNat (f x i).1
    · simp only [h1, if_true, run, true_and]
      by_cases h2 : (f (f x i).1 j).1 = x
      · simp only [h2, if_true, run_bind, run_chainQ f i j c, run]
      · simp only [h2, if_false, run]
    · simp only [h1, if_false, run, false_and]

theorem depth_chainQ (i j : Fin d) :
    ∀ (c : ℕ) (x : Qubits n), (chainQ b i j c x).DepthLE (2 * c)
  | 0, _ => trivial
  | c + 1, x => by
    rw [show 2 * (c + 1) = (2 * c + 1) + 1 by ring]
    intro a
    dsimp only
    split_ifs with h1
    · intro e
      dsimp only
      split_ifs with h2
      · have := DepthLE.bind (q := chainQ b i j c a.1) (k := fun l => ret (x :: l)) (T' := 0)
          (depth_chainQ i j c a.1) (fun _ => trivial)
        simpa using this
      · trivial
    · trivial

/-- The third case of `g`. -/
def gCase3 (code : ValueCode b) (c : Colour d) (x : Qubits n) :
    QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b) :=
  ask (x, c.2.1) fun w =>
    if toNat w.1 < toNat x then
      ask (w.1, c.1) fun u =>
        if u.1 = x then
          bind (chainQ b c.1 c.2.1 (zn n + 1) w.1) fun l =>
            if nuList n l = (c.2.2 : ℕ) then ret w else ret (x, code.zero)
        else ret (x, code.zero)
    else ret (x, code.zero)

/-- BACS's computation of `g(x, i, j, ν)` from `f`. -/
def gQ (code : ValueCode b) (c : Colour d) (x : Qubits n) :
    QueryTree (Qubits n × Fin d) (Ans n b) (Ans n b) :=
  ask (x, c.1) fun a =>
    if a.1 = x ∧ c.1 = c.2.1 ∧ (c.2.2 : ℕ) = 0 then ret a
    else if toNat x < toNat a.1 then
      ask (a.1, c.2.1) fun e =>
        if e.1 = x then
          bind (chainQ b c.1 c.2.1 (zn n + 1) x) fun l =>
            if nuList n l = (c.2.2 : ℕ) then ret a else gCase3 code c x
        else gCase3 code c x
    else gCase3 code c x

theorem depth_gCase3 (code : ValueCode b) (c : Colour d) (x : Qubits n) :
    (gCase3 code c x).DepthLE (2 * (zn n + 1) + 2) := by
  rw [show 2 * (zn n + 1) + 2 = (2 * (zn n + 1) + 1) + 1 by ring]
  intro w
  dsimp only
  split_ifs with h1
  · intro u
    dsimp only
    split_ifs with h2
    · have := DepthLE.bind (k := fun l => if nuList n l = (c.2.2 : ℕ) then ret w
          else ret (x, code.zero)) (T' := 0)
        (depth_chainQ (b := b) c.1 c.2.1 (zn n + 1) w.1) (fun l => by split_ifs <;> trivial)
      simpa using this
    · trivial
  · trivial

theorem depth_gQ (code : ValueCode b) (c : Colour d) (x : Qubits n) :
    (gQ code c x).DepthLE (4 * (zn n + 2)) := by
  rw [show 4 * (zn n + 2) = (4 * (zn n + 2) - 1) + 1 by omega]
  intro a
  dsimp only
  split_ifs with h1 h2
  · trivial
  · rw [show 4 * (zn n + 2) - 1 = (4 * (zn n + 2) - 2) + 1 by omega]
    intro e
    dsimp only
    split_ifs with h3
    · have := DepthLE.bind (k := fun l => if nuList n l = (c.2.2 : ℕ) then ret a
          else gCase3 code c x) (T' := 2 * (zn n + 1) + 2)
        (depth_chainQ (b := b) c.1 c.2.1 (zn n + 1) x)
        (fun l => by
          split_ifs
          · trivial
          · exact depth_gCase3 code c x)
      exact this.mono (by omega)
    · exact (depth_gCase3 code c x).mono (by omega)
  · exact (depth_gCase3 code c x).mono (by omega)

theorem run_gCase3 (code : ValueCode b) (f : Qubits n → Fin d → Ans n b) (c : Colour d)
    (x : Qubits n) :
    (gCase3 code c x).run (fun a => f a.1 a.2) =
      if toNat (f x c.2.1).1 < toNat x ∧ (f (f x c.2.1).1 c.1).1 = x ∧
        nuX f c.1 c.2.1 (f x c.2.1).1 = (c.2.2 : ℕ) then f x c.2.1 else (x, code.zero) := by
  simp only [gCase3, run]
  by_cases h1 : toNat (f x c.2.1).1 < toNat x
  · simp only [h1, if_true, run, true_and]
    by_cases h2 : (f (f x c.2.1).1 c.1).1 = x
    · simp only [h2, if_true, run_bind, run_chainQ, true_and, nuX]
      split_ifs <;> rfl
    · simp only [h2, if_false, run, false_and]
  · simp only [h1, if_false, run, false_and]

theorem run_gQ (code : ValueCode b) (f : Qubits n → Fin d → Ans n b) (c : Colour d)
    (x : Qubits n) : (gQ code c x).run (fun a => f a.1 a.2) = gRow code f c x := by
  simp only [gQ, run]
  by_cases h0 : (f x c.1).1 = x ∧ c.1 = c.2.1 ∧ (c.2.2 : ℕ) = 0
  · rw [if_pos h0, gRow, if_pos h0]; rfl
  · rw [if_neg h0, gRow, if_neg h0]
    by_cases h1 : toNat x < toNat (f x c.1).1
    · rw [if_pos h1]
      simp only [run]
      by_cases h2 : (f (f x c.1).1 c.2.1).1 = x
      · rw [if_pos h2, run_bind, run_chainQ]
        by_cases h3 : nuList n (chainV f c.1 c.2.1 (zn n + 1) x) = (c.2.2 : ℕ)
        · rw [if_pos h3, if_pos ⟨h1, h2, h3⟩]; rfl
        · rw [if_neg h3, if_neg (fun h => h3 h.2.2), run_gCase3]
      · rw [if_neg h2, if_neg (fun h => h2 h.2.1), run_gCase3]
    · rw [if_neg h1, if_neg (fun h => h1 h.1), run_gCase3]

end Defs

/-! ## The chains are increasing -/

section Chains

variable {n d b : ℕ}

theorem chainV_head (f : Qubits n → Fin d → Ans n b) (i j : Fin d) :
    ∀ (c : ℕ) (x : Qubits n), ∃ l, chainV f i j c x = x :: l
  | 0, x => ⟨[], rfl⟩
  | c + 1, x => by
    simp only [chainV]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- The chain is increasing: neighbouring values differ. -/
theorem chainV_adjNe (f : Qubits n → Fin d → Ans n b) (i j : Fin d) :
    ∀ (c : ℕ) (x : Qubits n), AdjNe ((chainV f i j c x).map toNat)
  | 0, _ => trivial
  | c + 1, x => by
    simp only [chainV]
    split_ifs with h
    · obtain ⟨l, hl⟩ := chainV_head f i j c (f x i).1
      have ih := chainV_adjNe f i j c (f x i).1
      rw [hl] at ih ⊢
      exact ⟨h.1.ne, ih⟩
    · trivial

/-- A chain with one edge more agrees on the common places. -/
theorem take_chainV (f : Qubits n → Fin d → Ans n b) (i j : Fin d) :
    ∀ (c : ℕ) (x : Qubits n), (chainV f i j (c + 1) x).take (c + 1) = chainV f i j c x
  | 0, x => by
    simp only [chainV]
    split_ifs <;> rfl
  | c + 1, x => by
    rw [chainV]
    conv_rhs => rw [chainV]
    split_ifs with h
    · rw [List.take_succ_cons, take_chainV f i j c]
    · rfl

theorem length_chainV_le (f : Qubits n → Fin d → Ans n b) (i j : Fin d) :
    ∀ (c : ℕ) (x : Qubits n), (chainV f i j c x).length ≤ c + 1
  | 0, _ => le_rfl
  | c + 1, x => by
    simp only [chainV]
    split_ifs
    · have := length_chainV_le f i j c (f x i).1
      simp only [List.length_cons]; omega
    · simp

theorem nuList_lt_six (l : List (Qubits n)) (hl : AdjNe (l.map toNat)) : nuList n l < 6 := by
  have hk : 2 ≤ max 2 (2 ^ n) := le_max_left _ _
  have hlt : AllLt (max 2 (2 ^ n)) (l.map toNat) := by
    intro a ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    exact lt_of_lt_of_le (toNat_lt y) (le_max_right _ _)
  have h := (iterate_ctList_bound hk hl hlt (zn n)).1
  have h6 := iterate_phi_zn n
  unfold nuList nuOf
  cases hc : ctList^[zn n] (l.map toNat) with
  | nil => simp
  | cons a t =>
    have := h a (by simp [hc])
    simp only [List.headD_cons]
    omega

theorem nuX_lt_six (f : Qubits n → Fin d → Ans n b) (i j : Fin d) (x : Qubits n) :
    nuX f i j x < 6 :=
  nuList_lt_six _ (chainV_adjNe f i j _ x)

/-- **The colouring property.** If `x = f_y(w, i)` is larger than `w` and `w = f_y(x, j)`, then
`ν(w, i, j) ≠ ν(x, i, j)`. -/
theorem nuX_ne (f : Qubits n → Fin d → Ans n b) (i j : Fin d) {w x : Qubits n}
    (h1 : toNat w < toNat x) (h2 : (f w i).1 = x) (h3 : (f x j).1 = w) :
    nuX f i j w ≠ nuX f i j x := by
  have hw : chainV f i j (zn n + 1) w = w :: chainV f i j (zn n) x := by
    rw [chainV, if_pos ⟨by rw [h2]; exact h1, by rw [h2]; exact h3⟩, h2]
  unfold nuX nuList
  rw [hw, List.map_cons]
  obtain ⟨l, hl⟩ := chainV_head f i j (zn n) x
  refine nuOf_ne ?_ ?_ ?_
  · rw [hl]; simp
  · have ih := chainV_adjNe f i j (zn n) x
    rw [hl] at ih ⊢
    exact ⟨h1.ne, ih⟩
  · rw [← List.map_take, ← List.map_take, add_comm 1, take_chainV]
    congr 1
    exact List.take_of_length_le (length_chainV_le f i j _ x)

end Chains

/-! ## The black-box function of a listing -/

section Listing

variable {n d b : ℕ} {code : ValueCode b} {H : Op n} {f : Qubits n → Fin d → Ans n b}

/-- A listed position other than the row itself is a genuine entry. -/
theorem listed_of_ne (hf : IsRowFunction code H f) {x : Qubits n} {i : Fin d} (hne : (f x i).1 ≠ x) :
    H x (f x i).1 ≠ 0 ∧ code.dec (f x i).2 = H x (f x i).1 := by
  obtain ⟨d', -, h1, h2, -, -⟩ := hf x
  by_cases hi : (i : ℕ) < d'
  · exact ⟨(h1 i hi).1, (h1 i hi).2.2⟩
  · rw [h2 i (by omega)] at hne
    exact absurd rfl hne

theorem valid_f (hf : IsRowFunction code H f) (x : Qubits n) (i : Fin d) : code.Valid (f x i).2 := by
  obtain ⟨d', -, h1, h2, -, -⟩ := hf x
  by_cases hi : (i : ℕ) < d'
  · exact (h1 i hi).2.1
  · rw [h2 i (by omega)]; exact code.valid_zero

/-- A nonzero value in `f` is a genuine entry. -/
theorem listed_of_dec_ne (hf : IsRowFunction code H f) {x : Qubits n} {i : Fin d}
    (hne : code.dec (f x i).2 ≠ 0) : code.dec (f x i).2 = H x (f x i).1 ∧ H x (f x i).1 ≠ 0 := by
  obtain ⟨d', -, h1, h2, -, -⟩ := hf x
  by_cases hi : (i : ℕ) < d'
  · exact ⟨(h1 i hi).2.2, (h1 i hi).1⟩
  · rw [h2 i (by omega)] at hne
    exact absurd code.dec_zero hne

/-- A filler value is `0` on the row itself. -/
theorem dec_of_row (hf : IsRowFunction code H f) {x : Qubits n} {i : Fin d}
    (hx : (f x i).1 = x) : code.dec (f x i).2 = H x x ∨ code.dec (f x i).2 = 0 := by
  obtain ⟨d', -, h1, h2, -, -⟩ := hf x
  by_cases hi : (i : ℕ) < d'
  · left
    have := (h1 i hi).2.2
    rwa [hx] at this
  · right
    rw [h2 i (by omega)]; exact code.dec_zero

/-- Indices are unique among genuine entries. -/
theorem index_unique (hf : IsRowFunction code H f) {x : Qubits n} {i i' : Fin d}
    (h : (f x i).1 = (f x i').1) (hi : H x (f x i).1 ≠ 0 → code.dec (f x i).2 ≠ 0)
    (hi' : H x (f x i').1 ≠ 0 → code.dec (f x i').2 ≠ 0)
    (hne : code.dec (f x i).2 ≠ 0) (hne' : code.dec (f x i').2 ≠ 0) : i = i' := by
  obtain ⟨d', -, h1, h2, h3, -⟩ := hf x
  have hl : (i : ℕ) < d' := by
    by_contra hc
    rw [h2 i (by omega)] at hne
    exact hne code.dec_zero
  have hl' : (i' : ℕ) < d' := by
    by_contra hc
    rw [h2 i' (by omega)] at hne'
    exact hne' code.dec_zero
  exact h3 i i' hl hl' h

/-- Every entry is listed, and with a nonzero value. -/
theorem exists_index (hf : IsRowFunction code H f) {x y : Qubits n} (hxy : H x y ≠ 0) :
    ∃ i : Fin d, (f x i).1 = y ∧ code.dec (f x i).2 = H x y := by
  obtain ⟨d', -, h1, -, -, h4⟩ := hf x
  obtain ⟨i, hi, rfl⟩ := h4 y hxy
  exact ⟨i, rfl, (h1 i hi).2.2⟩

/-- A position `≠ x` has a unique index. -/
theorem index_unique_of_ne (hf : IsRowFunction code H f) {x : Qubits n} {i i' : Fin d}
    (h : (f x i).1 = (f x i').1) (hne : (f x i).1 ≠ x) : i = i' := by
  obtain ⟨d', -, -, h2, h3, -⟩ := hf x
  have hl : (i : ℕ) < d' := by
    by_contra hc
    rw [h2 i (by omega)] at hne
    exact hne rfl
  have hl' : (i' : ℕ) < d' := by
    by_contra hc
    have := h2 i' (by omega)
    rw [this] at h
    exact hne h
  exact h3 i i' hl hl' h

variable (hH : H.IsHermitian) (hf : IsRowFunction code H f)

include hf in
theorem valid_gRow (c : Colour d) (x : Qubits n) : code.Valid (gRow code f c x).2 := by
  unfold gRow
  split_ifs
  · exact valid_f hf x _
  · exact valid_f hf x _
  · exact valid_f hf x _
  · exact code.valid_zero

include hH hf in
/-- **The partner.** If `g(x) = (y, v)` then `g(y) = (x, v')` with `dec v' = conj (dec v)`. -/
theorem gRow_partner (c : Colour d) (x : Qubits n) :
    (gRow code f c (gRow code f c x).1).1 = x ∧
      code.dec (gRow code f c (gRow code f c x).1).2 = conj (code.dec (gRow code f c x).2) := by
  obtain ⟨i, j, ν⟩ := c
  have hconj : ∀ {x y}, H y x = conj (H x y) := fun {x y} => by
    have := congrFun (congrFun hH y) x
    simpa [conjTranspose_apply] using this.symm
  -- the three cases of `x`
  by_cases h1 : (f x i).1 = x ∧ i = j ∧ (ν : ℕ) = 0
  · have hg : gRow code f (i, j, ν) x = f x i := if_pos h1
    rw [hg, h1.1]
    refine ⟨?_, ?_⟩ <;> rw [hg]
    · exact h1.1
    · rcases dec_of_row hf h1.1 with h | h
      · have hr : conj (H x x) = H x x := (hconj (x := x) (y := x)).symm
        rw [h, hr]
      · rw [h, map_zero]
  by_cases h2 : toNat x < toNat (f x i).1 ∧ (f (f x i).1 j).1 = x ∧ nuX f i j x = (ν : ℕ)
  · have hg : gRow code f (i, j, ν) x = f x i := by
      show (if _ then _ else _) = _
      rw [if_neg h1, if_pos h2]
    rw [hg]
    set y := (f x i).1 with hy
    have hxy : x ≠ y := fun h => by rw [← h] at h2; exact lt_irrefl _ h2.1
    -- at `y`: the third case
    have hyne : (f y j).1 ≠ y := by rw [h2.2.1]; exact hxy
    have hc1 : ¬ ((f y i).1 = y ∧ i = j ∧ (ν : ℕ) = 0) := by
      rintro ⟨h, rfl, -⟩
      exact hyne h
    have hc2 : ¬ (toNat y < toNat (f y i).1 ∧ (f (f y i).1 j).1 = y ∧ nuX f i j y = (ν : ℕ)) := by
      rintro ⟨h3, h4, h5⟩
      exact nuX_ne f i j h2.1 rfl h2.2.1 (h2.2.2.trans h5.symm)
    have hc3 : toNat (f y j).1 < toNat y ∧ (f (f y j).1 i).1 = y ∧
        nuX f i j (f y j).1 = (ν : ℕ) := by
      rw [h2.2.1]
      exact ⟨h2.1, rfl, h2.2.2⟩
    have hgy : gRow code f (i, j, ν) y = f y j := by
      show (if _ then _ else _) = _
      rw [if_neg hc1]
      show (if _ then _ else _) = _
      rw [if_neg hc2, if_pos hc3]
    rw [hgy]
    refine ⟨h2.2.1, ?_⟩
    have e1 := (listed_of_ne hf hyne).2
    have e2 := (listed_of_ne hf (x := x) (i := i) (by rw [← hy]; exact hxy.symm)).2
    rw [e1, h2.2.1, e2, ← hy]
    exact hconj
  by_cases h3 : toNat (f x j).1 < toNat x ∧ (f (f x j).1 i).1 = x ∧
      nuX f i j (f x j).1 = (ν : ℕ)
  · have hg : gRow code f (i, j, ν) x = f x j := by
      show (if _ then _ else _) = _
      rw [if_neg h1]
      show (if _ then _ else _) = _
      rw [if_neg h2, if_pos h3]
    rw [hg]
    set w := (f x j).1 with hw
    have hwx : toNat w < toNat x := h3.1
    have hne : w ≠ x := fun h => by rw [h] at hwx; exact lt_irrefl _ hwx
    have hwne : (f w i).1 ≠ w := by rw [h3.2.1]; exact hne.symm
    have hc1 : ¬ ((f w i).1 = w ∧ i = j ∧ (ν : ℕ) = 0) := fun h => hwne h.1
    have hc2 : toNat w < toNat (f w i).1 ∧ (f (f w i).1 j).1 = w ∧ nuX f i j w = (ν : ℕ) := by
      rw [h3.2.1]
      exact ⟨hwx, rfl, h3.2.2⟩
    have hgw : gRow code f (i, j, ν) w = f w i := by
      show (if _ then _ else _) = _
      rw [if_neg hc1, if_pos hc2]
    rw [hgw]
    refine ⟨h3.2.1, ?_⟩
    have e1 := (listed_of_ne hf hwne).2
    have e2 := (listed_of_ne hf (x := x) (i := j) (by rw [← hw]; exact hne)).2
    rw [e1, h3.2.1, e2, ← hw]
    exact hconj
  · have hg : gRow code f (i, j, ν) x = (x, code.zero) := by
      show (if _ then _ else _) = _
      rw [if_neg h1]
      show (if _ then _ else _) = _
      rw [if_neg h2]
      show (if _ then _ else _) = _
      rw [if_neg h3]
    rw [hg]
    refine ⟨?_, ?_⟩ <;> rw [hg]
    simp [code.dec_zero]

/-- The classification of a nonzero entry of `H_c` in row `x`. -/
theorem gRow_cases (hf : IsRowFunction code H f) (i j : Fin d) (ν : Fin 6) (x : Qubits n)
    (hne : code.dec (gRow code f (i, j, ν) x).2 ≠ 0) :
    (gRow code f (i, j, ν) x = f x i ∧ (f x i).1 = x ∧ i = j ∧ (ν : ℕ) = 0) ∨
    (gRow code f (i, j, ν) x = f x i ∧ toNat x < toNat (f x i).1 ∧ (f (f x i).1 j).1 = x ∧
      nuX f i j x = (ν : ℕ)) ∨
    (gRow code f (i, j, ν) x = f x j ∧ toNat (f x j).1 < toNat x ∧ (f (f x j).1 i).1 = x ∧
      nuX f i j (f x j).1 = (ν : ℕ)) := by
  by_cases h1 : (f x i).1 = x ∧ i = j ∧ (ν : ℕ) = 0
  · exact Or.inl ⟨if_pos h1, h1⟩
  by_cases h2 : toNat x < toNat (f x i).1 ∧ (f (f x i).1 j).1 = x ∧ nuX f i j x = (ν : ℕ)
  · refine Or.inr (Or.inl ⟨?_, h2⟩)
    show (if _ then _ else _) = _
    rw [if_neg h1, if_pos h2]
  by_cases h3 : toNat (f x j).1 < toNat x ∧ (f (f x j).1 i).1 = x ∧
      nuX f i j (f x j).1 = (ν : ℕ)
  · refine Or.inr (Or.inr ⟨?_, h3⟩)
    show (if _ then _ else _) = _
    rw [if_neg h1]
    show (if _ then _ else _) = _
    rw [if_neg h2, if_pos h3]
  · exfalso
    apply hne
    have hg : gRow code f (i, j, ν) x = (x, code.zero) := by
      show (if _ then _ else _) = _
      rw [if_neg h1]
      show (if _ then _ else _) = _
      rw [if_neg h2]
      show (if _ then _ else _) = _
      rw [if_neg h3]
    rw [hg]
    exact code.dec_zero

include hf in
/-- The nonzero values of `g` are entries of `H`. -/
theorem dec_gRow (c : Colour d) (x : Qubits n) (hne : code.dec (gRow code f c x).2 ≠ 0) :
    code.dec (gRow code f c x).2 = H x (gRow code f c x).1 := by
  obtain ⟨i, j, ν⟩ := c
  rcases gRow_cases hf i j ν x hne with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hne ⊢ <;>
    exact (listed_of_dec_ne hf hne).1

include hH hf in
/-- `H_c` is Hermitian. -/
theorem rowPiece_isHermitian (c : Colour d) :
    (rowPiece code (gRow code f c)).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, rowPiece, of_apply]
  by_cases h : (gRow code f c y).1 = x
  · have hp := gRow_partner hH hf c y
    rw [h] at hp
    rw [if_pos h, if_pos hp.1, hp.2]
    simp
  · have hne : (gRow code f c x).1 ≠ y := fun hxy => by
      have hp := (gRow_partner hH hf c x).1
      rw [hxy] at hp
      exact h hp
    rw [if_neg h, if_neg hne]
    simp

/-- `H_c` has at most one nonzero entry in each row. -/
theorem rowPiece_rowSparse (g : Qubits n → Ans n b) : IsRowSparse 1 (rowPiece code g) := by
  intro x
  refine (Finset.card_le_card (t := {(g x).1}) ?_).trans (by simp)
  intro y hy
  have hy' := (Finset.mem_filter.1 hy).2
  simp only [rowPiece, of_apply] at hy'
  simp only [Finset.mem_singleton]
  by_contra hc
  exact hy' (if_neg (Ne.symm hc))

/-- Hermitian matrices: row sparsity is column sparsity. -/
theorem colSparse_of_rowSparse {ι : Type*} [Fintype ι] {s : ℕ} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (h : IsRowSparse s A) : IsColSparse s A := by
  intro k
  refine le_trans (le_of_eq ?_) (h k)
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := congrFun (congrFun hA k) j
  simp only [conjTranspose_apply] at this
  rw [← this]
  simp

include hH hf in
/-- **BACS Lemma 2, the sum**: `∑_c H_c = H`. -/
theorem sum_rowPiece : ∑ c, rowPiece code (gRow code f c) = H := by
  have hconj : ∀ {x y}, H y x = conj (H x y) := fun {x y} => by
    have := congrFun (congrFun hH y) x
    simpa [conjTranspose_apply] using this.symm
  ext x y
  rw [Matrix.sum_apply]
  simp only [rowPiece, of_apply]
  by_cases hxy : H x y = 0
  · -- no colour contributes
    rw [hxy]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h
    · by_contra hd
      have := dec_gRow hf c x hd
      rw [h, hxy] at this
      exact hd this
    · rfl
  -- exactly one colour contributes
  rcases lt_trichotomy (toNat x) (toNat y) with hlt | heq | hgt
  · -- `x < y`
    obtain ⟨i, hi, hiv⟩ := exists_index hf hxy
    have hyx : H y x ≠ 0 := by
      rw [hconj]; simpa using hxy
    obtain ⟨j, hj, -⟩ := exists_index hf hyx
    have hle : nuX f i j x < 6 := nuX_lt_six f i j x
    set c0 : Colour d := (i, j, ⟨nuX f i j x, hle⟩) with hc0
    have hxne : y ≠ x := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hg0 : gRow code f c0 x = f x i := by
      have h1 : ¬ ((f x i).1 = x ∧ i = j ∧ (nuX f i j x) = 0) := fun h => hxne (hi.symm.trans h.1)
      have h2 : toNat x < toNat (f x i).1 ∧ (f (f x i).1 j).1 = x ∧
          nuX f i j x = nuX f i j x := by rw [hi]; exact ⟨hlt, hj, rfl⟩
      show (if _ then _ else _) = _
      rw [if_neg h1]
      show (if _ then _ else _) = _
      rw [if_pos h2]
    rw [Finset.sum_eq_single c0]
    · rw [hg0, if_pos hi, hiv]
    · rintro ⟨i', j', ν'⟩ _ hne
      split_ifs with h
      · by_contra hd
        rcases gRow_cases hf i' j' ν' x hd with ⟨h1, h2, -⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, -, -⟩
        · rw [h1] at h
          exact hxne (h.symm.trans h2)
        · rw [h1] at h
          have e1 : i' = i := index_unique_of_ne hf (h.trans hi.symm) (by rw [h]; exact hxne)
          subst e1
          rw [h] at h3
          have e2 : j' = j := index_unique_of_ne hf (h3.trans hj.symm) (by rw [h3]; exact hxne.symm)
          subst e2
          apply hne
          simp only [hc0, Prod.mk.injEq, true_and]
          exact Fin.ext h4.symm
        · rw [h1] at h
          rw [h] at h2
          exact lt_asymm hlt h2
      · rfl
    · simp
  · -- `x = y`
    obtain rfl : x = y := by
      have := (toNat_bijOn (n := n)).injOn (Set.mem_univ x) (Set.mem_univ y) heq
      exact this
    obtain ⟨i, hi, hiv⟩ := exists_index hf hxy
    set c0 : Colour d := (i, i, 0) with hc0
    have hg0 : gRow code f c0 x = f x i := if_pos ⟨hi, rfl, rfl⟩
    rw [Finset.sum_eq_single c0]
    · rw [hg0, if_pos hi, hiv]
    · rintro ⟨i', j', ν'⟩ _ hne
      split_ifs with h
      · by_contra hd
        rcases gRow_cases hf i' j' ν' x hd with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
        · rw [h1] at hd
          have hval := (listed_of_dec_ne hf hd).2
          obtain ⟨d', -, h5, h6, h7, -⟩ := hf x
          have hi'd : (i' : ℕ) < d' := by
            by_contra hc
            rw [h6 i' (by omega)] at hd
            exact hd code.dec_zero
          have hid : (i : ℕ) < d' := by
            by_contra hc
            have := hiv
            rw [h6 i (by omega)] at this
            exact hxy (this.symm.trans code.dec_zero)
          have e : i' = i := h7 i' i hi'd hid (h2.trans hi.symm)
          subst e
          subst h3
          apply hne
          simp only [hc0, Prod.mk.injEq, true_and]
          exact Fin.ext h4
        · rw [h1] at h
          rw [h] at h2
          exact lt_irrefl _ h2
        · rw [h1] at h
          rw [h] at h2
          exact lt_irrefl _ h2
      · rfl
    · simp
  · -- `y < x`
    obtain ⟨j, hj, hjv⟩ := exists_index hf hxy
    have hyx : H y x ≠ 0 := by
      rw [hconj]; simpa using hxy
    obtain ⟨i, hi, -⟩ := exists_index hf hyx
    have hle : nuX f i j y < 6 := nuX_lt_six f i j y
    set c0 : Colour d := (i, j, ⟨nuX f i j y, hle⟩) with hc0
    have hxne : y ≠ x := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
    have hg0 : gRow code f c0 x = f x j := by
      have h1 : ¬ ((f x i).1 = x ∧ i = j ∧ (nuX f i j y) = 0) := by
        rintro ⟨h, rfl, -⟩
        exact hxne (hj.symm.trans h)
      have h2 : ¬ (toNat x < toNat (f x i).1 ∧ (f (f x i).1 j).1 = x ∧
          nuX f i j x = nuX f i j y) := by
        rintro ⟨-, -, h⟩
        exact nuX_ne f i j hgt hi hj h.symm
      have h3 : toNat (f x j).1 < toNat x ∧ (f (f x j).1 i).1 = x ∧
          nuX f i j (f x j).1 = nuX f i j y := by rw [hj]; exact ⟨hgt, hi, rfl⟩
      show (if _ then _ else _) = _
      rw [if_neg h1]
      show (if _ then _ else _) = _
      rw [if_neg h2]
      show (if _ then _ else _) = _
      rw [if_pos h3]
    rw [Finset.sum_eq_single c0]
    · rw [hg0, if_pos hj, hjv]
    · rintro ⟨i', j', ν'⟩ _ hne
      split_ifs with h
      · by_contra hd
        rcases gRow_cases hf i' j' ν' x hd with ⟨h1, h2, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, h3, h4⟩
        · rw [h1] at h
          exact hxne (h.symm.trans h2)
        · rw [h1] at h
          rw [h] at h2
          exact lt_asymm hgt h2
        · rw [h1] at h
          have e1 : j' = j := index_unique_of_ne hf (h.trans hj.symm) (by rw [h]; exact hxne)
          subst e1
          rw [h] at h3 h4
          have e2 : i' = i := index_unique_of_ne hf (h3.trans hi.symm) (by rw [h3]; exact hxne.symm)
          subst e2
          apply hne
          simp only [hc0, Prod.mk.injEq, true_and]
          exact Fin.ext h4.symm
      · rfl
    · simp

/-- An entry of a matrix is at most its norm. -/
theorem norm_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (x y : ι) :
    ‖A x y‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single y (1 : ℂ)))
  have h1 : ‖WithLp.toLp 2 (Pi.single y (1 : ℂ) : ι → ℂ)‖ = 1 := by
    have : (WithLp.toLp 2 (Pi.single y (1 : ℂ) : ι → ℂ)) = EuclideanSpace.single y (1 : ℂ) := rfl
    rw [this]; simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm
    (A *ᵥ (WithLp.toLp 2 (Pi.single y (1 : ℂ) : ι → ℂ)).ofLp)) x
  refine le_trans (le_of_eq ?_) h2
  congr 1
  simp [Matrix.mulVec_single_one]

include hH hf in
/-- **`‖H_c‖ ≤ ‖H‖`** (BACS: "Each `H_j` satisfies `‖H_j‖ ≤ ‖H‖`", cited from ATS; rule 4). -/
theorem norm_rowPiece_le (c : Colour d) : ‖rowPiece code (gRow code f c)‖ ≤ ‖H‖ := by
  set P := rowPiece code (gRow code f c) with hP
  set g := gRow code f c with hg
  have hPH : P.IsHermitian := rowPiece_isHermitian hH hf c
  have hsq : P * P = Matrix.diagonal fun x => ((‖code.dec (g x).2‖ ^ 2 : ℝ) : ℂ) := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (g x).1]
    · have hp := gRow_partner hH hf c x
      rw [← hg] at hp
      simp only [hP, rowPiece, of_apply, if_true]
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.diagonal_apply_eq, if_pos hp.1, hp.2]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · rw [Matrix.diagonal_apply_ne _ hxy, if_neg (by rw [hp.1]; exact hxy), mul_zero]
    · intro w _ hw
      simp only [hP, rowPiece, of_apply]
      rw [if_neg (Ne.symm hw), zero_mul]
    · simp
  have hbound : ∀ x, ‖code.dec (g x).2‖ ≤ ‖H‖ := fun x => by
    by_cases hd : code.dec (g x).2 = 0
    · rw [hd, norm_zero]; exact norm_nonneg _
    · rw [hg, dec_gRow hf c x (by rwa [← hg])]
      exact norm_entry_le H _ _
  have hnorm : ‖P‖ ^ 2 ≤ ‖H‖ ^ 2 := by
    have h1 : ‖P‖ * ‖P‖ = ‖P * P‖ := by
      have := l2_opNorm_conjTranspose_mul_self P
      rw [hPH.eq] at this
      exact this.symm
    rw [pow_two, h1, hsq, Matrix.l2_opNorm_diagonal, pow_two]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_two]
    exact mul_le_mul (hbound x) (hbound x) (norm_nonneg _) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hnorm

end Listing

/-- **BACS Lemma 2**. -/
theorem lemma2 : Lemma2 := by
  intro n d b code
  refine ⟨by simp [Colour]; ring, fun c x => gQ code c x, fun c x => ?_, fun H f hH hf => ?_⟩
  · refine (depth_gQ code c x).mono ?_
    have := zn_le n
    omega
  · have hrun : ∀ c, (fun x => (gQ code c x).run fun a : Qubits n × Fin d => f a.1 a.2) =
        gRow code f c := fun c => funext fun x => run_gQ code f c x
    simp only [hrun]
    refine ⟨sum_rowPiece hH hf, fun c => ?_⟩
    have hH' := rowPiece_isHermitian hH hf c
    have hr := rowPiece_rowSparse (code := code) (gRow code f c)
    refine ⟨hH', hr, colSparse_of_rowSparse hH' hr, norm_rowPiece_le hH hf c, fun x => ?_⟩
    rw [run_gQ]
    exact valid_gRow hf c x

end

end QCertBench.HAMSIM
