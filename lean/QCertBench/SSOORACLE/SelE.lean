import QCertBench.SSOORACLE.SelDiag

/-!
# SSOORACLE: the factors `e^{iπP}` under `(q, b)` (F2 with `b = l 3`, F9 with `b = l 2`)

MCGATE's reflection network on `R₂q₃q₄` with controls `q` and label bit `b`, work wires `ws`.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {n : ℕ}

/-! ## Data wires of the select -/

def dq (n : ℕ) : Fin (Dr n) := Fin.castAdd (5 + sys n) (0 : Fin 1)
def dl (n : ℕ) (k : Fin 5) : Fin (Dr n) := Fin.natAdd 1 (Fin.castAdd (sys n) k)
def ds {n : ℕ} (s : Fin (sys n)) : Fin (Dr n) := Fin.natAdd 1 (Fin.natAdd 5 s)
/-- Wire `i` of `R₂q₃q₄` in the system. -/
def lw {n : ℕ} (i : Fin (SSOLCU.L n)) : Fin (sys n) := Fin.natAdd (1 + (1 + n)) i

lemma app_dq (q : Fin 2) (l : Qubits 5) (z : Qubits (sys n)) :
    (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (dq n) = q := by
  simp [dq]

lemma app_dl (q : Fin 2) (l : Qubits 5) (z : Qubits (sys n)) (k : Fin 5) :
    (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (dl n k) = l k := by
  simp [dl]

lemma app_ds (q : Fin 2) (l : Qubits 5) (z : Qubits (sys n)) (s : Fin (sys n)) :
    (Fin.append ![q] (Fin.append l z) : Qubits (Dr n)) (ds s) = z s := by
  simp [ds]

/-- The `L` part of `z ∘ rgEmb` is `z` on the wires `lw`. -/
lemma rgEmb_natAdd (i : Fin (SSOLCU.L n)) : rgEmb n (Fin.natAdd (1 + n) i) = lw i := by
  apply Fin.ext
  simp [rgEmb, lw]
  omega

/-- **The phase of the E factor** under `(q, b)`. -/
def dE (n : ℕ) (b : Fin 5) (x : Qubits (Dr n)) : ℂ :=
  if x (dq n) = 1 ∧ x (dl n b) = 1 ∧ ∀ i : Fin (SSOLCU.L n), x (ds (lw i)) = 0 then -1 else 1

lemma blk_dE (b : Fin 5) :
    Blk (Matrix.diagonal (dE n b)) (fun q l => if q = 1 then uR (Eb (l b)) else 1) := by
  apply blk_diagonal
  intro q l z
  rw [dE, app_dq, app_dl]
  simp only [app_ds]
  rcases EXACTUNIV.fin2_cases q with rfl | rfl
  · rw [ite_eq_right (by decide), act_one_apply, ite_eq_right (by simp), one_smul]
  · rw [ite_eq_left rfl]
    rcases EXACTUNIV.fin2_cases (l b) with hb | hb
    · rw [Eb, hb, ite_eq_right (by decide), uR_one, act_one_apply, ite_eq_right (by simp), one_smul]
    · rw [Eb, hb, ite_eq_left rfl]
      rw [act_uR_diag _ (fun r => if (fun i => r (Fin.natAdd (1 + n) i)) = 0 then -1 else 1)
        (fun r => by
          have e := act_ePi_Pl (fun i => r (Fin.castAdd (SSOLCU.L n) i))
            (fun i => r (Fin.natAdd (1 + n) i))
          rw [Fin.append_castAdd_natAdd] at e
          exact e)]
      congr 1
      have hiff : ((fun i => (z ∘ rgEmb n) (Fin.natAdd (1 + n) i)) = 0) ↔
          ∀ i : Fin (SSOLCU.L n), z (lw i) = 0 := by
        constructor
        · intro h i
          have := congrFun h i
          simpa [rgEmb_natAdd] using this
        · intro h
          funext i
          simp [rgEmb_natAdd, h]
      by_cases h : ∀ i : Fin (SSOLCU.L n), z (lw i) = 0
      · rw [ite_eq_left (hiff.2 h), ite_eq_left ⟨rfl, rfl, h⟩]
      · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right (fun h' => h h'.2.2)]


/-! ## The circuit -/

/-- `q₄` in `R₂q₃q₄`, and the other wires `0 … n + 1`. -/
def i4 (n : ℕ) : Fin (SSOLCU.L n) := Fin.natAdd (1 + n) (1 : Fin (1 + 1))
def iL (n : ℕ) (i : Fin ((1 + n) + 1)) : Fin (SSOLCU.L n) := Fin.castLE (by unfold SSOLCU.L; omega) i

/-- The data wires in the register with work. -/
def gD {wk : ℕ} (d : Fin (Dr n)) : Fin (Dr n + wk) := Fin.castAdd wk d

/-- **`e^{iπP}` under `(q, b)`**: MCGATE's reflection network, work on `ws`. -/
def eCirc {wk : ℕ} (n : ℕ) (b : Fin 5) (ws : Fin (n + 3) ↪ Fin wk) : Circuit Gate (Dr n + wk) :=
  MCGATE.reflNet [gD (dq n), gD (dl n b)]
    ((List.finRange ((1 + n) + 1)).map fun i => gD (ds (lw (iL n i)))) (gD (ds (lw (i4 n))))
    ((List.finRange (n + 3)).map fun j => Fin.natAdd (Dr n) (ws j))

lemma reflWires_eCirc {wk : ℕ} (b : Fin 5) (ws : Fin (n + 3) ↪ Fin wk) :
    MCGATE.ReflWires [gD (dq n), gD (dl n b)]
      ((List.finRange ((1 + n) + 1)).map fun i => gD (ds (lw (iL n i)))) (gD (ds (lw (i4 n))))
      ((List.finRange (n + 3)).map fun j => Fin.natAdd (Dr n) (ws j)) := by
  have hv : ∀ i : Fin ((1 + n) + 1), ((gD (wk := wk) (ds (lw (iL n i))) : Fin _) : ℕ) =
      1 + (5 + ((1 + (1 + n)) + (i : ℕ))) := fun i => by simp [gD, ds, lw, iL]
  have hq : ((gD (wk := wk) (dq n) : Fin _) : ℕ) = 0 := by simp [gD, dq]
  have hl : ((gD (wk := wk) (dl n b) : Fin _) : ℕ) = 1 + (b : ℕ) := by simp [gD, dl]
  have ht : ((gD (wk := wk) (ds (lw (i4 n))) : Fin _) : ℕ) = 1 + (5 + ((1 + (1 + n)) + ((1 + n) + 1))) := by
    simp [gD, ds, lw, i4]
  have hb := b.isLt
  have key : ∀ (d : Fin (Dr n)) (j : Fin (n + 3)), gD (wk := wk) d ≠ Fin.natAdd (Dr n) (ws j) :=
    fun d j h => by
      have := congrArg Fin.val h
      rw [gD, Fin.val_castAdd, Fin.val_natAdd] at this
      have := d.isLt
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩,
      (List.nodup_finRange _).map fun i j h => Fin.ext (by
        have := congrArg Fin.val h
        rw [hv, hv] at this
        omega), ?_⟩
    · rw [List.mem_singleton] at h
      have := congrArg Fin.val h
      rw [hq, hl] at this
      omega
    · intro a ha c hc
      rw [List.mem_map] at hc
      obtain ⟨i, -, rfl⟩ := hc
      intro h
      have := congrArg Fin.val h
      rw [hv] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [hq] at this
        omega
      · rw [hl] at this
        omega
  · exact (List.nodup_finRange _).map fun i j h => ws.injective (Fin.natAdd_injective _ _ h)
  · intro c hc hw
    rw [List.mem_map] at hw
    obtain ⟨j, -, rfl⟩ := hw
    rw [List.mem_append, List.mem_map] at hc
    rcases hc with hc | ⟨i, -, hc⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc
      · exact key _ j hc.symm
      · exact key _ j hc.symm
    · exact key _ j hc
  · intro h
    rw [List.mem_append, List.mem_map] at h
    rcases h with h | ⟨i, -, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · have := congrArg Fin.val h
        rw [ht, hq] at this
        omega
      · have := congrArg Fin.val h
        rw [ht, hl] at this
        omega
    · have := congrArg Fin.val h
      rw [hv, ht] at this
      have := i.isLt
      omega
  · intro h
    rw [List.mem_map] at h
    obtain ⟨j, -, h⟩ := h
    exact key _ j h.symm
  · simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_finRange]
    omega


theorem cleanImpl_eCirc {wk : ℕ} (b : Fin 5) (ws : Fin (n + 3) ↪ Fin wk) :
    MCGATE.CleanImpl MCGATE.gateI (eCirc n b ws) (Matrix.diagonal (dE n b)) := by
  apply MCGATE.cleanImpl_of_ket
  intro x
  have hy : ∀ w ∈ ((List.finRange (n + 3)).map fun j => Fin.natAdd (Dr n) (ws j)),
      (Fin.append x (0 : Qubits wk)) w = 0 := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨j, -, rfl⟩ := hw
    rw [Fin.append_right]
    rfl
  have hgD : ∀ d : Fin (Dr n), Fin.append x (0 : Qubits wk) (gD d) = x d := fun d => by
    rw [gD, Fin.append_left]
  have e1 : (∀ c ∈ [gD (wk := wk) (dq n), gD (dl n b)], Fin.append x (0 : Qubits wk) c = 1) ↔
      x (dq n) = 1 ∧ x (dl n b) = 1 := by
    simp [hgD]
  have e2 : ((∀ r ∈ (List.finRange ((1 + n) + 1)).map (fun i => gD (wk := wk) (ds (lw (iL n i)))),
      Fin.append x (0 : Qubits wk) r = 0) ∧ Fin.append x (0 : Qubits wk) (gD (ds (lw (i4 n)))) = 0) ↔
      ∀ i : Fin (SSOLCU.L n), x (ds (lw i)) = 0 := by
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : (i : ℕ) < (1 + n) + 1
      · have := h1 _ (List.mem_map.2 ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩)
        rw [hgD] at this
        rwa [show iL n ⟨i, hi⟩ = i from Fin.ext rfl] at this
      · have hi4 : i = i4 n := by
          apply Fin.ext
          have := i.isLt
          simp only [i4, Fin.val_natAdd, SSOLCU.L] at this ⊢
          show (i : ℕ) = 1 + n + 1
          omega
        rw [hgD, ← hi4] at h2
        exact h2
    · intro h
      refine ⟨fun r hr => ?_, by rw [hgD]; exact h _⟩
      rw [List.mem_map] at hr
      obtain ⟨i, -, rfl⟩ := hr
      rw [hgD]
      exact h _
  rw [show Circuit.eval MCGATE.gateI (eCirc n b ws) = MBU.gateOp (eCirc n b ws) from rfl, eCirc,
    MCGATE.act_reflNet (reflWires_eCirc b ws) _ hy, act_diagonal_ket, tensor_smul_left, tensor_ket]
  congr 1
  unfold dE
  simp only [e1, e2, and_assoc]

lemma size_eCirc {wk : ℕ} (b : Fin 5) (ws : Fin (n + 3) ↪ Fin wk) :
    Circuit.size (eCirc n b ws) = 34 * n + 103 := by
  rw [eCirc, MCGATE.size_reflNet (reflWires_eCirc b ws)]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange]
  omega

lemma twoQubit_eCirc {wk : ℕ} (b : Fin 5) (ws : Fin (n + 3) ↪ Fin wk) :
    MCGATE.TwoQubit (eCirc n b ws) :=
  MCGATE.twoQubit_reflNet _ _ _ _


end

end QCertBench.SSOORACLE
