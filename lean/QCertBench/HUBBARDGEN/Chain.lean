import QCertBench.HUBBARDGEN.Place

/-!
# HUBBARDGEN: the `M`-step pattern (the claim `Chain`)

The pattern is built panel by panel, step by step, from idle wires on the `2N` inputs of step 0 (item
KITAEVCHAIN's `Idle`), as for item KITAEVGEN: panel `(m, J + 1)`, placed in the glued graph
(`placed_panel`), is glued (`Gluing`) on the wires `2J, …, 2J + 3`. After the panels `(m', j') ≤ (m, J)`
(`gPref`), the pattern has the qubits `gAccC` and edges `gAccE`, its wire `k` ends at `gFront N m J k`, and
it realizes `frm (gFz m J) (gFx m J) · pGate J ⋯ pGate 1 · U_g^m`, the frame holding the byproducts met so
far. A panel changes the frame only on its four wires (`frame_step4`): it receives `hEnter` there
((S91)–(S97) with MBS-18, and the byproduct of the previous step) and leaves `hPOut`. After the last panel
of step `m` the frame is `hStepOut`, the byproduct arriving at step `m + 1` (`hExps`), and the product of the
panels' gates is `U_g` (`hStepProd_eq`, from (S57)). After the last step the pattern is `hPat`.

The claim is proved from the claims `PanelV` (item HUBBARDMBQC), `PanelW` and `TrotterStep` (item
HUBBARDEND) taken as inputs (`chain_of`).
-/

namespace QCertBench.HUBBARDGEN

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.ZZPATTERN
  QCertBench.JORDANWIGNER QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN QCertBench.HUBBARDMBQC
open QCertBench.KITAEVGEN (ExpsN uSigmaN OSpec glue_spec realizes_of_spec realizes_congr frm pw_congr
  frm_zero uSigmaN_eq frm_mem sq_eq_sq)

noncomputable section

/-! ## Evaluating the placement -/

lemma hPlace_own (N m j : ℕ) (p : Site 2) (hm : hMerge p = p) (h1 : p ≠ sq 1 1) (h2 : p ≠ sq 5 3)
    (h3 : p ≠ sq 1 5) (h4 : p ≠ sq 21 7) : hPlace N m j p = (m, j, p) := by
  rw [hPlace, hm, hQubit_own N m j p h1 h2 h3 h4]

lemma hPlace_11 (N m j : ℕ) (hj : 2 ≤ j) : hPlace N m j (sq 1 1) = (m, j - 1, sq 39 5) := by
  rw [hPlace, hMerge_fix.1]
  simp [hQubit, hj]

lemma hPlace_53 (N m j : ℕ) (hj : 2 ≤ j) : hPlace N m j (sq 5 3) = (m, j - 1, sq 43 7) := by
  rw [hPlace, hMerge_fix.2.1]
  simp [hQubit, hj, sq_eq_sq]

lemma hPlace_395 (N m j : ℕ) : hPlace N m j (sq 39 5) = (m, j, sq 39 5) :=
  hPlace_own N m j _ hMerge_fix.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)

lemma hPlace_437 (N m j : ℕ) : hPlace N m j (sq 43 7) = (m, j, sq 43 7) :=
  hPlace_own N m j _ hMerge_fix.2.2.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) (by decide)

/-- **Step `m + 1`'s input of each wire is step `m`'s output of that wire.** -/
lemma hInAt_succ (N m k : ℕ) (hN : 2 ≤ N) (hk : k < 2 * N) : hInAt N (m + 1) k = hOutAt N m k := by
  obtain ⟨m11, m53, m15, m217, -⟩ := hMerge_fix
  rw [hOutAt_eq]
  unfold hInAt hPlace
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · interval_cases k
    · rw [m11]; simp [hQubit, show 0 + 2 < 2 * N by omega]
    · rw [m53]; simp [hQubit, sq_eq_sq]
      omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have q15 : ∀ j, hQubit N (m + 1) j (sq 1 5) =
        if j + 1 < N then (m, j + 1, sq 47 3) else (m, j, sq 47 7) := fun j => by
      simp [hQubit, sq_eq_sq]
    have q217 : ∀ j, hQubit N (m + 1) j (sq 21 7) =
        if j + 1 < N then (m, j + 1, sq 47 1) else (m, j, sq 47 5) := fun j => by
      simp [hQubit, sq_eq_sq]
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hi : 2 * i / 2 = i := by omega
      have hm : 2 * i % 2 = 0 := by omega
      simp only [hi, hm, ↓reduceIte, m15, q15]
      by_cases hl : i + 1 < N
      · simp only [hl, show 2 * i + 2 < 2 * N by omega, ↓reduceIte]
      · simp only [hl, show ¬ 2 * i + 2 < 2 * N by omega, ↓reduceIte]
        rw [show i = N - 1 by omega]
    · have hi : (2 * i + 1) / 2 = i := by omega
      have hm : (2 * i + 1) % 2 = 1 := by omega
      simp only [hi, hm, one_ne_zero, ↓reduceIte, m217, q217]
      by_cases hl : i + 1 < N
      · simp only [hl, show 2 * i + 1 + 2 < 2 * N by omega, ↓reduceIte]
      · simp only [hl, show ¬ 2 * i + 1 + 2 < 2 * N by omega, ↓reduceIte]
        rw [show i = N - 1 by omega]

/-! ## The panels glued so far -/

/-- The panels of the steps before `m`, and panels `1, …, J` of step `m`. -/
def gPref (N m J : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range m ×ˢ Finset.Icc 1 (N - 1) ∪ {m} ×ˢ Finset.Icc 1 J

/-- The inputs of step 0, the idle wires the pattern starts from. -/
def hIn0 (N : ℕ) : Fin (2 * N) ↪ HQ :=
  ⟨fun k => hInAt N 0 k, fun _ _ h => Fin.ext (hInAt_zero_injective N h)⟩

/-- The qubits after the panels `gPref N m J`. -/
def gAccC (N m J : ℕ) : Finset HQ :=
  Finset.univ.map (hIn0 N) ∪ (gPref N m J).biUnion fun i => (hPanelAt N i.1 i.2).verts

/-- The edges after the panels `gPref N m J`. -/
def gAccE (N m J : ℕ) : Finset (Sym2 HQ) :=
  ∅ ∪ (gPref N m J).biUnion fun i => (hPanelAt N i.1 i.2).edges

lemma mem_gPref {N m J a b : ℕ} :
    (a, b) ∈ gPref N m J ↔ (a < m ∧ 1 ≤ b ∧ b ≤ N - 1) ∨ (a = m ∧ 1 ≤ b ∧ b ≤ J) := by
  simp only [gPref, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
    Finset.mem_singleton]

lemma gPref_succ (N m J : ℕ) : gPref N m (J + 1) = gPref N m J ∪ {(m, J + 1)} := by
  ext ⟨a, b⟩
  rw [Finset.mem_union, mem_gPref, mem_gPref, Finset.mem_singleton, Prod.mk.injEq]
  omega

lemma gPref_next (N m : ℕ) : gPref N m (N - 1) = gPref N (m + 1) 0 := by
  ext ⟨a, b⟩
  rw [mem_gPref, mem_gPref]
  omega

lemma gPref_last (N M : ℕ) (hM : 1 ≤ M) : gPref N (M - 1) (N - 1) = hIdx N M := by
  ext ⟨a, b⟩
  rw [mem_gPref]
  simp only [hIdx, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  omega

lemma gPref_zero (N : ℕ) : gPref N 0 0 = ∅ := by
  ext ⟨a, b⟩
  rw [mem_gPref]
  simp only [Finset.notMem_empty, iff_false]
  omega

lemma gAccC_succ (N m J : ℕ) : gAccC N m (J + 1) = gAccC N m J ∪ (hPanelAt N m (J + 1)).verts := by
  rw [gAccC, gAccC, gPref_succ, Finset.union_biUnion, Finset.singleton_biUnion, Finset.union_assoc]

lemma gAccE_succ (N m J : ℕ) : gAccE N m (J + 1) = gAccE N m J ∪ (hPanelAt N m (J + 1)).edges := by
  rw [gAccE, gAccE, gPref_succ, Finset.union_biUnion, Finset.singleton_biUnion, Finset.union_assoc]

/-! ## Where the wires end -/

/-- The output sites of a panel, by the number of the local wire. -/
def hOutN (last : Bool) (w : ℕ) : Site 2 :=
  if w = 0 then sq 47 3 else if w = 1 then sq 47 1
  else if w = 2 then (if last then sq 47 7 else sq 39 5) else (if last then sq 47 5 else sq 43 7)

lemma hOut_eq (last : Bool) (i : Fin 4) : hOut last i = hOutN last i := by
  cases last <;> fin_cases i <;> rfl

/-- The qubit at the end of wire `k` after the panels `gPref N m J`: the outputs of the panels done in step
`m` on their local wires `0, 1`, panel `J`'s outputs on its local wires `2, 3`, and the inputs of step `m`
elsewhere. -/
def gFront (N m J k : ℕ) : HQ :=
  if k < 2 * J then hPlace N m (k / 2 + 1) (hOutN false (k % 2))
  else if 1 ≤ J ∧ k < 2 * J + 2 then hPlace N m J (hOutN (isW N J) (k + 2 - 2 * J))
  else hInAt N m k

section Front

variable (N m J : ℕ)

lemma gFront_zero (k : ℕ) : gFront N m 0 k = hInAt N m k := by
  simp [gFront]

lemma gFront_last (hN : 2 ≤ N) (k : ℕ) (hk : k < 2 * N) : gFront N m (N - 1) k = hOutAt N m k := by
  rw [hOutAt]
  unfold gFront
  by_cases h1 : k < 2 * (N - 1)
  · rw [ite_eq_left h1, ite_eq_left (show k + 2 < 2 * N by omega)]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> rfl
  · rw [ite_eq_right h1, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (show ¬ k + 2 < 2 * N by omega),
      show isW N (N - 1) = true by simp [isW]]
    congr 1
    rcases (show k = 2 * N - 2 ∨ k = 2 * N - 1 by omega) with rfl | rfl
    · rw [show 2 * N - 2 + 2 - 2 * (N - 1) = 2 by omega, show (2 * N - 2) % 2 = 0 by omega]
      rfl
    · rw [show 2 * N - 1 + 2 - 2 * (N - 1) = 3 by omega, show (2 * N - 1) % 2 = 1 by omega]
      rfl

lemma front_in (hJ : J + 1 ≤ N - 1) (i : Fin 4) :
    gFront N m J (2 * J + i) = hPlace N m (J + 1) (hIn i) := by
  have hW : isW N J = false := by simp [isW]; omega
  fin_cases i
  · show gFront N m J (2 * J + 0) = hPlace N m (J + 1) (sq 1 1)
    rcases Nat.eq_zero_or_pos J with rfl | hJ0
    · simp [gFront, hInAt]
    · rw [gFront, ite_eq_right (by omega), ite_eq_left ⟨hJ0, by omega⟩, hW,
        show 2 * J + 0 + 2 - 2 * J = 2 by omega, hPlace_11 N m (J + 1) (by omega)]
      simp [hOutN, hPlace_395]
  · show gFront N m J (2 * J + 1) = hPlace N m (J + 1) (sq 5 3)
    rcases Nat.eq_zero_or_pos J with rfl | hJ0
    · simp [gFront, hInAt]
    · rw [gFront, ite_eq_right (by omega), ite_eq_left ⟨hJ0, by omega⟩, hW,
        show 2 * J + 1 + 2 - 2 * J = 3 by omega, hPlace_53 N m (J + 1) (by omega)]
      simp [hOutN, hPlace_437]
  · show gFront N m J (2 * J + 2) = hPlace N m (J + 1) (sq 1 5)
    rw [gFront, ite_eq_right (by omega), ite_eq_right (by omega), hInAt, ite_eq_right (by omega),
      ite_eq_right (by omega), show (2 * J + 2) / 2 = J + 1 by omega, show (2 * J + 2) % 2 = 0 by omega,
      ite_eq_left rfl]
  · show gFront N m J (2 * J + 3) = hPlace N m (J + 1) (sq 21 7)
    rw [gFront, ite_eq_right (by omega), ite_eq_right (by omega), hInAt, ite_eq_right (by omega),
      ite_eq_right (by omega), show (2 * J + 3) / 2 = J + 1 by omega, show (2 * J + 3) % 2 = 1 by omega,
      ite_eq_right (by omega)]

lemma front_out (i : Fin 4) :
    gFront N m (J + 1) (2 * J + i) = hPlace N m (J + 1) (hOut (isW N (J + 1)) i) := by
  rw [hOut_eq]
  fin_cases i
  · show gFront N m (J + 1) (2 * J + 0) = hPlace N m (J + 1) (hOutN (isW N (J + 1)) 0)
    rw [gFront, ite_eq_left (by omega), show (2 * J + 0) / 2 + 1 = J + 1 by omega,
      show (2 * J + 0) % 2 = 0 by omega]
    rfl
  · show gFront N m (J + 1) (2 * J + 1) = hPlace N m (J + 1) (hOutN (isW N (J + 1)) 1)
    rw [gFront, ite_eq_left (by omega), show (2 * J + 1) / 2 + 1 = J + 1 by omega,
      show (2 * J + 1) % 2 = 1 by omega]
    rfl
  · show gFront N m (J + 1) (2 * J + 2) = hPlace N m (J + 1) (hOutN (isW N (J + 1)) 2)
    rw [gFront, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
      show 2 * J + 2 + 2 - 2 * (J + 1) = 2 by omega]
  · show gFront N m (J + 1) (2 * J + 3) = hPlace N m (J + 1) (hOutN (isW N (J + 1)) 3)
    rw [gFront, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
      show 2 * J + 3 + 2 - 2 * (J + 1) = 3 by omega]

lemma front_off (k : ℕ) (hk : k < 2 * J ∨ 2 * J + 4 ≤ k) : gFront N m (J + 1) k = gFront N m J k := by
  unfold gFront
  rcases hk with hk | hk
  · rw [ite_eq_left (by omega), ite_eq_left hk]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

end Front

/-! ## The byproducts met so far -/

/-- The `Z` exponent on wire `k` after the panels `gPref N m J`. -/
def gFz (N : ℕ) (s : HQ → Fin 2) (m J k : ℕ) : Fin 2 :=
  if k < 2 * J then (hPOut N (hExps N s m) (hOutcomes N m s) (k / 2 + 1)).z (k % 2)
  else if 1 ≤ J ∧ k < 2 * J + 2 then (hPOut N (hExps N s m) (hOutcomes N m s) J).z (k + 2 - 2 * J)
  else (hExps N s m).z k

/-- The `X` exponent on wire `k` after the panels `gPref N m J`. -/
def gFx (N : ℕ) (s : HQ → Fin 2) (m J k : ℕ) : Fin 2 :=
  if k < 2 * J then (hPOut N (hExps N s m) (hOutcomes N m s) (k / 2 + 1)).x (k % 2)
  else if 1 ≤ J ∧ k < 2 * J + 2 then (hPOut N (hExps N s m) (hOutcomes N m s) J).x (k + 2 - 2 * J)
  else (hExps N s m).x k

section Exps

variable (N : ℕ) (s : HQ → Fin 2) (m J : ℕ)

lemma gFz_zero (k : ℕ) : gFz N s m 0 k = (hExps N s m).z k := by
  simp [gFz]

lemma gFx_zero (k : ℕ) : gFx N s m 0 k = (hExps N s m).x k := by
  simp [gFx]

lemma gFzx_last (hN : 2 ≤ N) (k : ℕ) (hk : k < 2 * N) :
    gFz N s m (N - 1) k = (hExps N s (m + 1)).z k ∧ gFx N s m (N - 1) k = (hExps N s (m + 1)).x k := by
  show _ = (hStepOut N (hExps N s m) (hOutcomes N m s)).z k ∧
    _ = (hStepOut N (hExps N s m) (hOutcomes N m s)).x k
  simp only [hStepOut, gFz, gFx]
  by_cases h1 : k < 2 * (N - 1)
  · rw [ite_eq_left h1, ite_eq_left (show k + 2 < 2 * N by omega), ite_eq_left h1,
      ite_eq_left (show k + 2 < 2 * N by omega)]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h1, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (show ¬ k + 2 < 2 * N by omega),
      ite_eq_right h1, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (show ¬ k + 2 < 2 * N by omega),
      show k + 2 - 2 * (N - 1) = k + 4 - 2 * N by omega]
    exact ⟨rfl, rfl⟩

lemma gFzx_off (k : ℕ) (hk : k < 2 * J ∨ 2 * J + 4 ≤ k) :
    gFz N s m (J + 1) k = gFz N s m J k ∧ gFx N s m (J + 1) k = gFx N s m J k := by
  unfold gFz gFx
  rcases hk with hk | hk
  · rw [ite_eq_left (by omega), ite_eq_left hk, ite_eq_left (by omega), ite_eq_left hk]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩

/-- **The byproduct entering panel `J + 1`** is the frame on its four wires. -/
lemma enter_eq (w : ℕ) :
    (hEnter N (hExps N s m) (hOutcomes N m s) (J + 1)).z w = gFz N s m J (2 * J + w) ∧
      (hEnter N (hExps N s m) (hOutcomes N m s) (J + 1)).x w = gFx N s m J (2 * J + w) := by
  show (if 1 ≤ J ∧ w < 2 then _ else _) = _ ∧ (if 1 ≤ J ∧ w < 2 then _ else _) = _
  unfold gFz gFx
  rw [ite_eq_right (by omega : ¬ 2 * J + w < 2 * J), ite_eq_right (by omega : ¬ 2 * J + w < 2 * J)]
  by_cases hw : 1 ≤ J ∧ w < 2
  · rw [ite_eq_left hw, ite_eq_left ⟨hw.1, by omega⟩, ite_eq_left hw, ite_eq_left ⟨hw.1, by omega⟩,
      show 2 * J + w + 2 - 2 * J = w + 2 by omega]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hw, ite_eq_right (fun h => hw ⟨h.1, by omega⟩), ite_eq_right hw,
      ite_eq_right (fun h => hw ⟨h.1, by omega⟩)]
    exact ⟨rfl, rfl⟩

/-- **The byproduct leaving panel `J + 1`** is the new frame on its four wires. -/
lemma out_eq (w : ℕ) (hw : w < 4) :
    (hPOut N (hExps N s m) (hOutcomes N m s) (J + 1)).z w = gFz N s m (J + 1) (2 * J + w) ∧
      (hPOut N (hExps N s m) (hOutcomes N m s) (J + 1)).x w = gFx N s m (J + 1) (2 * J + w) := by
  unfold gFz gFx
  by_cases h2 : w < 2
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show (2 * J + w) / 2 + 1 = J + 1 by omega,
      show (2 * J + w) % 2 = w by omega]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (by omega),
      ite_eq_left ⟨by omega, by omega⟩, show 2 * J + w + 2 - 2 * (J + 1) = w by omega]
    exact ⟨rfl, rfl⟩

end Exps

/-! ## One more panel -/

/-- **Panel `(m, J + 1)` shares with the pattern so far only its inputs** (KITAEVCHAIN's review note N2:
exactly the intended identifications): every other qubit of it is named `(m, J + 1, q)`, and the pattern so
far has only qubits named after earlier panels or the inputs of step 0. -/
lemma hov_panel (N m J : ℕ) :
    ∀ a ∈ gAccC N m J, a ∈ (hPanelAt N m (J + 1)).verts → ∃ i, hPlace N m (J + 1) (hIn i) = a := by
  intro a ha hb
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
  by_cases hin : ∃ i, hMerge p = hIn i
  · obtain ⟨i, hi⟩ := hin
    refine ⟨i, ?_⟩
    show hQubit N m (J + 1) (hMerge (hIn i)) = hQubit N m (J + 1) (hMerge p)
    rw [hMerge_hIn, hi]
  · exfalso
    simp only [not_exists] at hin
    have hown : hPlace N m (J + 1) p = (m, J + 1, hMerge p) :=
      hQubit_own' N m (J + 1) (hMerge p) hin
    change hPlace N m (J + 1) p ∈ gAccC N m J at ha
    rw [hown] at ha
    rcases Finset.mem_union.1 ha with hi | hi
    · obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hi
      simp only [hIn0, Function.Embedding.coeFn_mk, hInAt_zero] at hk
      split_ifs at hk <;> simp only [Prod.mk.injEq] at hk
      · exact hin 0 hk.2.2.symm
      · exact hin 1 hk.2.2.symm
      · exact hin 2 hk.2.2.symm
      · exact hin 3 hk.2.2.symm
    · obtain ⟨⟨m', j'⟩, hi', hm⟩ := Finset.mem_biUnion.1 hi
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hm
      have hle := hQubit_le N m' j' (hMerge q)
      change hQubit N m' j' (hMerge q) = (m, J + 1, hMerge p) at hq
      rw [hq] at hle
      rw [mem_gPref] at hi'
      dsimp only at hle
      omega

lemma embed_gate4' (N j o : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N - 1) (ho : o = 2 * j - 2) (h : o + 4 ≤ 2 * N)
    (φ g : ℝ) : embed (quadW (2 * N) o h) (gate4 (isW N j) φ g) = pGate N j φ g := by
  subst ho
  exact embed_gate4 N j hj hjN φ g

/-- **Gluing panel `(m, J + 1)`** on the wires `2J, …, 2J + 3`: the frame changes on these wires, and the
panel's gate `pGate N (J + 1)` is applied. -/
theorem glue_step (hV : PanelV) (hW : HUBBARDEND.PanelW) (N : ℕ) (φ g : ℝ) (s : HQ → Fin 2) (m J : ℕ)
    (hJ : J + 1 ≤ N - 1) {X : Op (2 * N)}
    (h : ∃ A : OPat HQ (2 * N), OSpec A (gAccC N m J) (gAccE N m J) (fun k => hInAt N 0 k)
        (fun k => gFront N m J k) ∧
      A.Realizes (hChainDir N φ g s) s (frm (2 * N) (gFz N s m J) (gFx N s m J) * X)) :
    ∃ A : OPat HQ (2 * N), OSpec A (gAccC N m (J + 1)) (gAccE N m (J + 1)) (fun k => hInAt N 0 k)
        (fun k => gFront N m (J + 1) k) ∧
      A.Realizes (hChainDir N φ g s) s
        (frm (2 * N) (gFz N s m (J + 1)) (gFx N s m (J + 1)) * (pGate N (J + 1) φ g * X)) := by
  obtain ⟨A, hA, hRA⟩ := h
  obtain ⟨B, hB, hRB⟩ := placed_panel hV hW N m (J + 1) φ g s
  have hq : 2 * J + 4 ≤ 2 * N := by omega
  obtain ⟨P, hP, hRP⟩ := glue_spec (quadW (2 * N) (2 * J) hq) hA hB
    (fun i => front_in N m J hJ i) (hov_panel N m J) (placed_noEdge N m (J + 1))
    (fun k => gFront N m (J + 1) k) (fun i => front_out N m J i)
    (fun k hk => front_off N m J k (quadW_range (2 * N) (2 * J) hq k fun i hi => hk ⟨i, hi⟩)) hRA hRB
  refine ⟨P, by rwa [gAccC_succ, gAccE_succ], realizes_congr ?_ hRP⟩
  rw [← Matrix.mul_assoc, frame_step4 (2 * N) (2 * J) hq _ _ _ _ _ _ _
      (fun w _ => enter_eq N s m J w) (fun w hw => out_eq N s m J w hw)
      (fun k hk => gFzx_off N s m J k hk),
    embed_gate4' N (J + 1) (2 * J) (by omega) hJ (by omega) hq, Matrix.mul_assoc]

/-! ## The stages -/

/-- **The pattern after the panels `gPref N m J`**: its data, and the gate it realizes. -/
def GStage (N : ℕ) (w U t : ℝ) (M : ℕ) (s : HQ → Fin 2) (m J : ℕ) : Prop :=
  ∃ A : OPat HQ (2 * N), OSpec A (gAccC N m J) (gAccE N m J) (fun k => hInAt N 0 k)
      (fun k => gFront N m J k) ∧
    A.Realizes (hChainDir N (phiM w t M) (gU w U) s) s
      (frm (2 * N) (gFz N s m J) (gFx N s m J) *
        (hStepProd N (phiM w t M) (gU w U) J * hubbardStep N w U t M ^ m))

section Stages

variable (hV : PanelV) (hW : HUBBARDEND.PanelW) (hT : HUBBARDEND.TrotterStep) (N : ℕ) (hN : 2 ≤ N)
  (w U t : ℝ) (M : ℕ) (s : HQ → Fin 2)

include hV hW in
lemma stage_all (m : ℕ) (h0 : GStage N w U t M s m 0) : ∀ J, J ≤ N - 1 → GStage N w U t M s m J := by
  intro J
  induction J with
  | zero => exact fun _ => h0
  | succ J ih =>
    intro hJ
    obtain ⟨A, hA, hR⟩ := glue_step hV hW N _ _ s m J hJ (ih (by omega))
    refine ⟨A, hA, realizes_congr ?_ hR⟩
    simp only [hStepProd, Matrix.mul_assoc]

lemma stage_base : GStage N w U t M s 0 0 := by
  refine ⟨OPat.idle (hIn0 N), ⟨?_, ?_, fun _ => rfl, fun i => ?_⟩, realizes_congr ?_
    (idleWires HQ (2 * N) (hIn0 N) (hChainDir N (phiM w t M) (gU w U) s) s)⟩
  · rw [gAccC, gPref_zero, Finset.biUnion_empty, Finset.union_empty]
    rfl
  · rw [gAccE, gPref_zero, Finset.biUnion_empty, Finset.union_empty]
    rfl
  · show hInAt N 0 i = gFront N 0 0 i
    rw [gFront_zero]
  · have hf : frm (2 * N) (gFz N s 0 0) (gFx N s 0 0) = frm (2 * N) (fun _ => 0) (fun _ => 0) :=
      pw_congr fun k _ => by rw [gFz_zero, gFx_zero]; rfl
    rw [hf, frm_zero, hStepProd, pow_zero, Matrix.one_mul, Matrix.one_mul]

include hT hN in
lemma stage_next (m : ℕ) (h : GStage N w U t M s m (N - 1)) : GStage N w U t M s (m + 1) 0 := by
  obtain ⟨A, ⟨hC, hE, hi, ho⟩, hR⟩ := h
  refine ⟨A, ⟨by rw [hC, gAccC, gAccC, gPref_next], by rw [hE, gAccE, gAccE, gPref_next], hi,
    fun k => by
      rw [ho]
      show gFront N m (N - 1) k = gFront N (m + 1) 0 k
      rw [gFront_last N m hN k k.2, gFront_zero, hInAt_succ N m k hN k.2]⟩,
    realizes_congr ?_ hR⟩
  have hf : frm (2 * N) (gFz N s m (N - 1)) (gFx N s m (N - 1)) =
      frm (2 * N) (gFz N s (m + 1) 0) (gFx N s (m + 1) 0) :=
    pw_congr fun k hk => by
      rw [(gFzx_last N s m hN k hk).1, (gFzx_last N s m hN k hk).2, gFz_zero, gFx_zero]
  rw [hf, hStepProd_eq hT N hN w U t M, pow_succ', hStepProd, Matrix.one_mul]

include hV hW hT hN in
lemma stage_zero (m : ℕ) : GStage N w U t M s m 0 := by
  induction m with
  | zero => exact stage_base N w U t M s
  | succ m ih => exact stage_next hT N hN w U t M s m (stage_all hV hW N w U t M s m ih (N - 1) le_rfl)

end Stages

/-! ## The claim `Chain` -/

lemma hubbardStep_mem (N : ℕ) (w U t : ℝ) (M : ℕ) :
    hubbardStep N w U t M ∈ unitaryGroup (Qubits (2 * N)) ℂ := by
  refine Submonoid.mul_mem _ (Submonoid.list_prod_mem _ ?_) (Submonoid.list_prod_mem _ ?_)
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    unfold siteW
    split_ifs
    · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (pauliRot_mem _ _) (pauliRot_mem _ _))
        (pauliRot_mem _ _)
    · exact Submonoid.one_mem _
  · intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    unfold hopW
    split_ifs
    · exact Submonoid.mul_mem _ (pauliRot_mem _ _) (pauliRot_mem _ _)
    · exact Submonoid.one_mem _

lemma uSigmaN_mem (n : ℕ) (e : ExpsN) : uSigmaN n e ∈ unitaryGroup (Qubits n) ℂ := by
  rw [uSigmaN_eq]
  exact frm_mem _ _

/-- **The claim `Chain`**, from `PanelV`, `PanelW` and `TrotterStep`: the `M`-step pattern on the glued graph
realizes `U_Σ U_g^M`, with nonzero outputs (issue MBS-9). -/
theorem chain_of (hV : PanelV) (hW : HUBBARDEND.PanelW) (hT : HUBBARDEND.TrotterStep) : Chain := by
  intro N M hN hM w U t _ s
  obtain ⟨A, hA, hR⟩ := stage_all hV hW N w U t M s (M - 1) (stage_zero hV hW hT N hN w U t M s (M - 1))
    (N - 1) le_rfl
  have hsub : Finset.univ.map (hIn0 N) ⊆ hVerts N M := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 ha
    exact hInAt_mem hN (by omega) k
  have hspec : OSpec (hPat N M hN hM) (gAccC N (M - 1) (N - 1)) (gAccE N (M - 1) (N - 1))
      (fun k => hInAt N 0 k) (fun k => gFront N (M - 1) (N - 1) k) := by
    refine ⟨?_, ?_, fun _ => rfl, fun k => ?_⟩
    · rw [gAccC, gPref_last N M hM]
      exact (Finset.union_eq_right.2 hsub).symm
    · rw [gAccE, gPref_last N M hM, Finset.empty_union]
      rfl
    · show hOutAt N (M - 1) k = gFront N (M - 1) (N - 1) k
      rw [gFront_last N (M - 1) hN k k.2]
  have hRk := realizes_of_spec hA hspec hR
  have hU : uSigmaN (2 * N) (hExps N s M) * hubbardStep N w U t M ^ M =
      frm (2 * N) (gFz N s (M - 1) (N - 1)) (gFx N s (M - 1) (N - 1)) *
        (hStepProd N (phiM w t M) (gU w U) (N - 1) * hubbardStep N w U t M ^ (M - 1)) := by
    have hf : frm (2 * N) (gFz N s (M - 1) (N - 1)) (gFx N s (M - 1) (N - 1)) =
        uSigmaN (2 * N) (hExps N s M) := by
      rw [uSigmaN_eq]
      refine pw_congr fun k hk => ?_
      rw [(gFzx_last N s (M - 1) hN k hk).1, (gFzx_last N s (M - 1) hN k hk).2, Nat.sub_add_cancel hM]
    rw [hf, hStepProd_eq hT N hN w U t M, ← pow_succ', Nat.sub_add_cancel hM]
  rw [← hU] at hRk
  refine ⟨hRk, fun ψ hψ => nonzeroOutput HQ (2 * N) (hPat N M hN hM) _ s _ ?_ hRk ψ hψ⟩
  exact Submonoid.mul_mem _ (uSigmaN_mem _ _) (Submonoid.pow_mem _ (hubbardStep_mem N w U t M) M)

end

end QCertBench.HUBBARDGEN
