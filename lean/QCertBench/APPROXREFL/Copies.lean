import QCertBench.APPROXREFL.Program

/-!
# APPROXREFL: the `k` copies of phase estimation

If one copy maps `|0^s⟩|ψ⟩` to `|ω⟩|ψ⟩`, the `k` copies (`estimates`) map `|0^{ks}⟩|ψ⟩` to
`|ω⟩^{⊗k}|ψ⟩` (MNRS: "we repeat the circuit `k` times, creating `k` identical copies of the `s`-qubit
state `|ω⟩` … Since `C(U)` leaves the eigenvectors of `W(P)` in the first register unchanged, we do
not need additional copies of the state `|ψ⟩`"). `omegaT ω T` is the estimate register after the
copies in `T`: `ω` on those blocks, `|0⟩` on the others (`copy_step`, `act_estimates`). Its amplitude
at `0^{ks}` after all copies is `ω(0)^k` (`omegaT_univ_zero`).
-/

namespace QCertBench.APPROXREFL

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {k s q : ℕ}

/-- Block `j` of a label of the `k s` estimate wires: its bits on the wires of copy `j`. -/
def blk (x : Qubits (k * s)) (j : Fin k) : Qubits s :=
  fun a => x (finProdFinEquiv (j, a))

/-- The factor of block `j` after the copies in `T`. -/
def blkFactor (ω : State s) (T : Finset (Fin k)) (x : Qubits (k * s)) (j : Fin k) : ℂ :=
  if j ∈ T then ω (blk x j) else if blk x j = 0 then 1 else 0

/-- The estimate register after the copies in `T`: `ω` on each block of `T`, `|0⟩` on the
others. -/
def omegaT (ω : State s) (T : Finset (Fin k)) : State (k * s) :=
  WithLp.toLp 2 fun x => ∏ j, blkFactor ω T x j

lemma omegaT_apply (ω : State s) (T : Finset (Fin k)) (x : Qubits (k * s)) :
    omegaT ω T x = ∏ j, blkFactor ω T x j := rfl

lemma blk_eq_zero_iff (x : Qubits (k * s)) : (∀ j, blk x j = 0) ↔ x = 0 := by
  constructor
  · intro h
    funext c
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective c
    exact congrFun (h j) a
  · rintro rfl j
    rfl

/-- No copy yet: `|0^{ks}⟩`. -/
lemma omegaT_empty (ω : State s) : omegaT ω (∅ : Finset (Fin k)) = ket 0 := by
  ext x
  rw [omegaT_apply, ket_apply]
  simp only [blkFactor, Finset.notMem_empty, if_false]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies, blk_eq_zero_iff]

/-- With `ω = |0^s⟩` every block stays `|0⟩`. -/
lemma omegaT_ket_zero (T : Finset (Fin k)) : omegaT (ket (0 : Qubits s)) T = ket 0 := by
  rw [← omegaT_empty (ket (0 : Qubits s))]
  ext x
  rw [omegaT_apply, omegaT_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [blkFactor, Finset.notMem_empty, if_false, ket_apply]
  split_ifs <;> rfl

/-- After all copies the amplitude of `0^{ks}` is `ω(0)^k`. -/
lemma omegaT_univ_zero (ω : State s) : omegaT ω (Finset.univ : Finset (Fin k)) 0 = ω 0 ^ k := by
  rw [omegaT_apply]
  have h0 : ∀ j : Fin k, blkFactor ω Finset.univ 0 j = ω 0 := fun j => by
    simp only [blkFactor, Finset.mem_univ, if_true]
    rfl
  simp only [h0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## One copy -/

lemma copyWires_castAdd (i : Fin k) (a : Fin s) :
    copyWires k s q i (Fin.castAdd q a) = Fin.castAdd q (finProdFinEquiv (i, a)) := by
  show Fin.append (fun a : Fin s => Fin.castAdd q (finProdFinEquiv (i, a))) (Fin.natAdd (k * s))
    (Fin.castAdd q a) = _
  rw [Fin.append_left]

lemma copyWires_natAdd (i : Fin k) (b : Fin q) :
    copyWires k s q i (Fin.natAdd s b) = Fin.natAdd (k * s) b := by
  show Fin.append (fun a : Fin s => Fin.castAdd q (finProdFinEquiv (i, a))) (Fin.natAdd (k * s))
    (Fin.natAdd s b) = _
  rw [Fin.append_right]

/-- The wires of block `j ≠ i` are not wires of copy `i`. -/
lemma copyWires_ne {i j : Fin k} (hij : i ≠ j) (a : Fin s) (c : Fin (s + q)) :
    copyWires k s q i c ≠ Fin.castAdd q (finProdFinEquiv (j, a)) := by
  induction c using Fin.addCases with
  | left a' =>
    rw [copyWires_castAdd]
    intro h
    have h2 := finProdFinEquiv.injective (Fin.castAdd_injective _ _ h)
    exact hij (congrArg Prod.fst h2)
  | right b =>
    rw [copyWires_natAdd]
    exact (castAdd_ne_natAdd _ _).symm

/-- **One copy**: copy `i ∉ T` turns block `i` from `|0⟩` into `ω`. -/
theorem copy_step {M : Op (s + q)} {ω : State s} {u : State q}
    (hM : act M (tensor (ket 0) u) = tensor ω u) {T : Finset (Fin k)} {i : Fin k} (hi : i ∉ T) :
    act (embed (copyWires k s q i) M) (tensor (omegaT ω T) u) =
      tensor (omegaT ω (insert i T)) u := by
  set e := copyWires k s q i
  set ζ : Qubits (k * s + q) → ℂ := fun w =>
    ∏ j ∈ Finset.univ.erase i, blkFactor ω T (fun c => w (Fin.castAdd q c)) j
  have hblk : ∀ w : Qubits (k * s + q),
      (fun a => (w ∘ e) (Fin.castAdd q a)) = blk (fun c => w (Fin.castAdd q c)) i := by
    intro w
    funext a
    simp only [Function.comp_apply, e, copyWires_castAdd, blk]
  have hsys : ∀ w : Qubits (k * s + q),
      (fun b => (w ∘ e) (Fin.natAdd s b)) = fun b => w (Fin.natAdd (k * s) b) := by
    intro w
    funext b
    simp only [Function.comp_apply, e, copyWires_natAdd]
  have hin : tensor (omegaT ω T) u =
      WithLp.toLp 2 fun w => (tensor (ket 0) u) (w ∘ e) * ζ w := by
    ext w
    simp only [WithLp.ofLp_toLp]
    rw [tensor_apply, tensor_apply, hblk, hsys, omegaT_apply,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ket_apply]
    simp only [blkFactor, if_neg hi, ζ]
    ring
  have hζ : ∀ w w' : Qubits (k * s + q), Agree e w w' → ζ w = ζ w' := by
    intro w w' hag
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hb : blk (fun c => w (Fin.castAdd q c)) j = blk (fun c => w' (Fin.castAdd q c)) j := by
      funext a
      exact hag _ fun c hc => copyWires_ne (Ne.symm hji) a c hc
    simp only [blkFactor, hb]
  rw [hin, act_embed_factor e M _ ζ hζ, hM]
  ext w
  simp only [WithLp.ofLp_toLp]
  rw [tensor_apply, tensor_apply, hblk, hsys, omegaT_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i,
      blkFactor ω (insert i T) (fun c => w (Fin.castAdd q c)) j = ζ w := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [blkFactor, Finset.mem_insert, hji, false_or]
  rw [hrest]
  simp only [blkFactor, Finset.mem_insert, true_or, if_true]
  ring

/-! ## All copies -/

lemma act_flatMap_copies (U : Op q) {ω : State s} {u : State q}
    (hM : act (Program.eval (fun _ => U) (phaseEst s q)) (tensor (ket 0) u) = tensor ω u) :
    ∀ (l : List (Fin k)) (T : Finset (Fin k)), l.Nodup → (∀ i ∈ l, i ∉ T) →
      act (Program.eval (fun _ => U)
          (l.flatMap fun i => Circuit.mapWires (copyWires k s q i) (phaseEst s q)))
        (tensor (omegaT ω T) u) = tensor (omegaT ω (T ∪ l.toFinset)) u
  | [], T, _, _ => by
    show act 1 _ = _
    rw [act_one, List.toFinset_nil, Finset.union_empty]
    rfl
  | i :: l, T, hnd, hT => by
    rw [List.flatMap_cons, Program.eval, Circuit.eval_append, act_mul]
    have hc : Circuit.eval (interp fun _ : Unit => U)
        (Circuit.mapWires (copyWires k s q i) (phaseEst s q)) =
        embed (copyWires k s q i) (Program.eval (fun _ => U) (phaseEst s q)) :=
      AE.eval_mapWires _ _ _
    rw [ContinuousLinearMap.mul_apply, hc, copy_step hM (hT i (List.mem_cons_self))]
    have hnd' := List.nodup_cons.1 hnd
    have ih := act_flatMap_copies U hM l (insert i T) hnd'.2 fun j hj => by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hnd'.1 (h ▸ hj), hT j (List.mem_cons_of_mem _ hj)⟩
    have he : insert i T ∪ l.toFinset = T ∪ (i :: l).toFinset := by
      rw [List.toFinset_cons, Finset.insert_union, Finset.union_insert]
    rw [← he]
    exact ih

/-- **The `k` copies**: `|0^{ks}⟩|ψ⟩ ↦ |ω⟩^{⊗k}|ψ⟩` when one copy maps `|0^s⟩|ψ⟩` to `|ω⟩|ψ⟩`. -/
theorem act_estimates (U : Op q) {ω : State s} {u : State q}
    (hM : act (Program.eval (fun _ => U) (phaseEst s q)) (tensor (ket 0) u) = tensor ω u) :
    act (Program.eval (fun _ => U) (estimates k s q)) (tensor (ket 0) u) =
      tensor (omegaT ω Finset.univ) u := by
  have h := act_flatMap_copies U hM (List.finRange k) ∅ (List.nodup_finRange k)
    fun _ _ => Finset.notMem_empty _
  rw [omegaT_empty, Finset.empty_union, List.toFinset_finRange] at h
  exact h

end

end QCertBench.APPROXREFL
