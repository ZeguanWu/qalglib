import QCertBench.SSOORACLE.Count

/-!
# SSOORACLE: the controlled `S ⊗ T` (factor F6)

Fredkin gates from `q` on `R₁ᵢ, R₂ᵢ` for every `i` implement `controlled S` (`blk_sAll`: the swaps in
order give `swapLab`, `swR_all`); after F3's Fredkin gate on `q₃, q₄` they implement
`controlled (S ⊗ T)` (`blk_f6`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {n : ℕ}

/-- `R₁ᵢ` and `R₂ᵢ` in `R₁R₂q₃q₄`. -/
def r1 (n : ℕ) (i : Fin (1 + n)) : Fin (Rg n) := Fin.castAdd (SSOLCU.L n) i
def r2 (n : ℕ) (i : Fin (1 + n)) : Fin (Rg n) := Fin.natAdd (1 + n) (Fin.castAdd (1 + 1) i)

lemma r1_ne_r2 (i j : Fin (1 + n)) : r1 n i ≠ r2 n j := fun h => by
  have := congrArg Fin.val h
  have := i.isLt
  simp [r1, r2] at *
  omega

lemma dq_ne_ds (s : Fin (sys n)) : dq n ≠ ds s := fun h => by
  have := congrArg Fin.val h
  simp [dq, ds] at this
  omega

/-- A Fredkin gate from `q` on two wires of `R₁R₂q₃q₄`. -/
def fredR (n : ℕ) (u v : Fin (Rg n)) : Circuit Gate (Dr n) :=
  fred (dq n) (ds (rgEmb n u)) (ds (rgEmb n v))

lemma blk_fredR {u v : Fin (Rg n)} (huv : u ≠ v) :
    Blk (MBU.gateOp (fredR n u v))
      (fun q _ => if q = 1 then uR (EXACTUNIV.perm (swapAt u v)) else 1) := by
  have hne : ds (rgEmb n u) ≠ ds (rgEmb n v) := fun h =>
    huv ((rgEmb n).injective (Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h)))
  have hop : MBU.gateOp (fredR n u v) = EXACTUNIV.perm
      (fun y => if y (dq n) = 1 then swapAt (ds (rgEmb n u)) (ds (rgEmb n v)) y else y) :=
    AA.op_ext fun y => by
      rw [fredR, act_fred (dq_ne_ds _) (dq_ne_ds _) hne, MCGATE.act_perm_ket]
  rw [hop]
  refine blk_perm _ (fun q _ z => if q = 1 then swapAt (rgEmb n u) (rgEmb n v) z else z)
    (fun q l z => ?_) (fun q l z => ?_)
  · rw [app_dq]
    split_ifs
    · rw [ds, ds, swapAt_append_right, swapAt_append_right]
    · rfl
  · split_ifs
    · rw [← embed_rgEmb, AA.act_embed_ket_of_perm (rgEmb n) (swapAt u v)
        (fun y => MCGATE.act_perm_ket _ y), fill_swapAt]
    · exact act_one_apply _

/-! ## The swaps `R₁ᵢ ↔ R₂ᵢ` -/

/-- The label map of the swaps `R₁ᵢ ↔ R₂ᵢ` for `i ∈ L`, in time order. -/
def swR (n : ℕ) : List (Fin (1 + n)) → Qubits (Rg n) → Qubits (Rg n)
  | [] => id
  | i :: L => swR n L ∘ swapAt (r1 n i) (r2 n i)

/-- The Fredkin gates from `q` on `R₁ᵢ, R₂ᵢ` for `i ∈ L`. -/
def sLayer (n : ℕ) (L : List (Fin (1 + n))) : Circuit Gate (Dr n) :=
  L.flatMap fun i => fredR n (r1 n i) (r2 n i)

lemma blk_sLayer : ∀ L : List (Fin (1 + n)),
    Blk (MBU.gateOp (sLayer n L)) (fun q _ => if q = 1 then uR (EXACTUNIV.perm (swR n L)) else 1)
  | [] => by
    have h1 : MBU.gateOp (sLayer n ([] : List (Fin (1 + n)))) = 1 := rfl
    rw [h1]
    intro q l φ
    rw [act_one_apply]
    dsimp only
    split_ifs
    · rw [show (swR n [] : Qubits (Rg n) → Qubits (Rg n)) = fun y => y from rfl, MCGATE.perm_id,
        uR_one, act_one_apply]
    · rw [act_one_apply]
  | i :: L => by
    rw [sLayer, gateOp_flatMap_cons]
    have h := (blk_fredR (r1_ne_r2 i i)).mul (blk_sLayer L)
    refine Blk.congr h fun q l => ?_
    split_ifs
    · rw [← uR_mul, MCGATE.perm_mul_perm]
      rfl
    · rw [mul_one]

lemma swR_append : ∀ (L : List (Fin (1 + n))), L.Nodup → ∀ (a b : Qubits (1 + n))
    (c : Qubits (1 + 1)), swR n L (Fin.append a (Fin.append b c)) =
      Fin.append (fun i => if i ∈ L then b i else a i)
        (Fin.append (fun i => if i ∈ L then a i else b i) c)
  | [], _, a, b, c => by simp [swR]
  | i :: L, hnd, a, b, c => by
    rw [List.nodup_cons] at hnd
    have hsw : swapAt (r1 n i) (r2 n i) (Fin.append a (Fin.append b c)) =
        Fin.append (Function.update a i (b i)) (Fin.append (Function.update b i (a i)) c) := by
      simp only [swapAt, r1, r2, Fin.append_left, Fin.append_right, Sanity.update_append_left,
        Sanity.update_append_right]
    show swR n L (swapAt (r1 n i) (r2 n i) (Fin.append a (Fin.append b c))) = _
    rw [hsw, swR_append L hnd.2]
    congr 1
    · funext k
      by_cases hk : k = i
      · subst hk
        simp [hnd.1]
      · simp [hk]
    · congr 1
      funext k
      by_cases hk : k = i
      · subst hk
        simp [hnd.1]
      · simp [hk]

lemma swR_all (y : Qubits (Rg n)) : swR n (List.finRange (1 + n)) y = SSOLCU.swapLab y := by
  obtain ⟨a, b, c, rfl⟩ := split3 y
  rw [swR_append _ (List.nodup_finRange _), swapLab_append]
  simp [List.mem_finRange]

lemma blk_sAll :
    Blk (MBU.gateOp (sLayer n (List.finRange (1 + n))))
      (fun q _ => if q = 1 then uR (SSOLCU.S n) else 1) := by
  refine Blk.congr (blk_sLayer _) fun q l => ?_
  split_ifs
  · congr 1
    rw [S_eq_perm]
    congr 1
    funext y
    exact swR_all y
  · rfl

/-! ## F6 -/

/-- **F6**: `controlled (S ⊗ T)`: F3's Fredkin gate on `q₃, q₄`, then the swaps `R₁ ↔ R₂`. -/
def f6Circ (n : ℕ) : Circuit Gate (Dr n) := f3Circ n ++ sLayer n (List.finRange (1 + n))

lemma blk_f6 : Blk (MBU.gateOp (f6Circ n)) (fun q _ => if q = 1 then uR (stOp n) else 1) := by
  have h := (blk_f3 (n := n)).mul (blk_sAll (n := n))
  rw [f6Circ, MBU.gateOp, Circuit.eval_append]
  refine Blk.congr h fun q l => ?_
  split_ifs
  · rw [stOp, uR_mul]
  · rw [mul_one]

lemma size_fred_le {N : ℕ} (c a b : Fin N) : Circuit.size (fred c a b) ≤ 18 := by
  rw [fred, MCGATE.size_append, MCGATE.size_append]
  have h1 : Circuit.size (cnot b a) ≤ 1 := size_ctrlC_le _ _ _
  have h2 := size_ncToffoli_le c a b
  omega

lemma twoQubit_fred {N : ℕ} (c a b : Fin N) : MCGATE.TwoQubit (fred c a b) :=
  MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_ctrlC _ _ _,
    MCGATE.twoQubit_ncToffoli _ _ _⟩, MCGATE.twoQubit_ctrlC _ _ _⟩

lemma size_sLayer_le (L : List (Fin (1 + n))) : Circuit.size (sLayer n L) ≤ 18 * L.length := by
  induction L with
  | nil => simp [sLayer, Circuit.size]
  | cons i L ih =>
    rw [sLayer, List.flatMap_cons, MCGATE.size_append]
    have : Circuit.size (fredR n (r1 n i) (r2 n i)) ≤ 18 := size_fred_le _ _ _
    rw [show L.flatMap (fun i => fredR n (r1 n i) (r2 n i)) = sLayer n L from rfl]
    simp only [List.length_cons]
    omega

lemma size_f6_le : Circuit.size (f6Circ n) ≤ 18 * n + 36 := by
  rw [f6Circ, MCGATE.size_append, f3Circ]
  have h1 := size_fred_le (dq n) (ds (lw (i3 n))) (ds (lw (i4 n)))
  have h2 := size_sLayer_le (n := n) (List.finRange (1 + n))
  rw [List.length_finRange] at h2
  omega

lemma twoQubit_f6 : MCGATE.TwoQubit (f6Circ n) :=
  MCGATE.twoQubit_append.2 ⟨twoQubit_fred _ _ _,
    MCGATE.twoQubit_flatMap _ _ fun _ _ => twoQubit_fred _ _ _⟩

end

end QCertBench.SSOORACLE
