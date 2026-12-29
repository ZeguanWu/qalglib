import QAlgLib.TANPROD.Sanity
import QAlgLib.BOOLORCL.Indicator

/-!
# TANPROD: generating monomials with Toffoli gates (proof)

Tan25 (arXiv:2509.25702v1) Lemma 2.2 at `y = 0` (p. 4). Its proof generates the monomials by
increasing degree: a monomial of degree `d ≥ 2` is the product of a variable and a monomial of degree
`d − 1` that is already there, so it costs one Toffoli gate.

A monomial is named by its set `S` of variables. The wires are given by a map `b` that is injective on
nonempty sets: `b {q}` holds the variable `q`, and `b S`, for `|S| ≥ 2`, receives the monomial of `S`.

* `exists_toffolis`: for a family `F` of sets with at least two elements that contains, with each set,
  its subsets with at least two elements, `|F|` Toffoli gates write all monomials of `F` on clean
  wires.
* `monomialsAtZero`: the claim `MonomialsAtZero` (`F` = all sets with at least two elements).
* `toffProg`: the same gates as a Clifford+T program, with `7` T gates each.
-/

namespace QAlgLib.TANPROD

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

variable {N : ℕ} {ι : Type*}

/-- `b` is injective on nonempty sets. -/
def InjNonempty (b : Finset ι → Fin N) : Prop :=
  ∀ S T : Finset ι, S.Nonempty → T.Nonempty → b S = b T → S = T

/-- The monomial of the set `S`, read on the wires `b {q}`. -/
def mon (b : Finset ι → Fin N) (y : Qubits N) (S : Finset ι) : Fin 2 :=
  ∏ q ∈ S, y (b {q})

/-- What the monomials of `F` add to the register. -/
def monSum (b : Finset ι → Fin N) (y : Qubits N) (F : Finset (Finset ι)) : Qubits N :=
  ∑ S ∈ F, Pi.single (b S) (mon b y S)

lemma monSum_apply_mem {b : Finset ι → Fin N} (hb : InjNonempty b) (y : Qubits N)
    {F : Finset (Finset ι)} (hF : ∀ S ∈ F, 2 ≤ S.card) {S : Finset ι} (hS : S ∈ F) :
    monSum b y F (b S) = mon b y S := by
  have ne : ∀ T ∈ F, T.Nonempty := fun T hT => Finset.card_pos.1 (by have := hF T hT; omega)
  rw [monSum, Finset.sum_apply, Finset.sum_eq_single S]
  · exact Pi.single_eq_same _ _
  · intro T hT hTS
    exact Pi.single_eq_of_ne (fun e => hTS (hb S T (ne S hS) (ne T hT) e).symm) _
  · exact fun h => absurd hS h

lemma monSum_apply_not {b : Finset ι → Fin N} (y : Qubits N) {F : Finset (Finset ι)} {u : Fin N}
    (hu : ∀ S ∈ F, u ≠ b S) : monSum b y F u = 0 := by
  rw [monSum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun T hT => Pi.single_eq_of_ne (hu T hT) _

/-- **The monomials of `F`, one Toffoli gate each** (Tan25 Lemma 2.2's proof). -/
theorem exists_toffolis [DecidableEq ι] {b : Finset ι → Fin N} (hb : InjNonempty b)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F, 2 ≤ S.card)
    (hsub : ∀ S ∈ F, ∀ T ⊆ S, 2 ≤ T.card → T ∈ F) :
    ∃ ws : List (Fin 3 ↪ Fin N), ws.length = F.card ∧
      ∀ y : Qubits N, (∀ S ∈ F, y (b S) = 0) →
        act (ws.map toffoli).prod (ket y) = ket (y + monSum b y F) := by
  induction F using Finset.induction_on_max_value (fun S : Finset ι => S.card) with
  | empty =>
    refine ⟨[], rfl, fun y _ => ?_⟩
    simp only [List.map_nil, List.prod_nil, act_one, monSum, Finset.sum_empty, add_zero]
    rfl
  | insert S F hSF hmax ih =>
    -- `F` is closed too: a proper subset of one of its sets is smaller than `S`
    have hF' : ∀ T ∈ F, 2 ≤ T.card := fun T hT => hF T (Finset.mem_insert_of_mem hT)
    obtain ⟨ws, hlen, hws⟩ := ih hF' fun T hT U hU h2 => by
      rcases Finset.mem_insert.1 (hsub T (Finset.mem_insert_of_mem hT) U hU h2) with rfl | h
      · exact absurd (Finset.eq_of_subset_of_card_le hU (hmax T hT) ▸ hT) hSF
      · exact h
    have hS2 : 2 ≤ S.card := hF S (Finset.mem_insert_self _ _)
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hp⟩ := hSne
    have hcard : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hp
    have hEne : (S.erase p).Nonempty := Finset.card_pos.1 (by omega)
    have sing : ∀ q : ι, ({q} : Finset ι).Nonempty := fun q => Finset.singleton_nonempty q
    -- the three wires
    have h01 : b {p} ≠ b (S.erase p) := fun e => by
      have := hb _ _ (sing p) hEne e
      exact Finset.notMem_erase p S (this ▸ Finset.mem_singleton_self p)
    have h02 : b {p} ≠ b S := fun e => by
      have := congrArg Finset.card (hb _ _ (sing p) ⟨p, hp⟩ e)
      rw [Finset.card_singleton] at this
      omega
    have h12 : b (S.erase p) ≠ b S := fun e => by
      have := congrArg Finset.card (hb _ _ hEne ⟨p, hp⟩ e)
      omega
    let w : Fin 3 ↪ Fin N := ⟨![b {p}, b (S.erase p), b S], ARITH.injective_vec3 h01 h02 h12⟩
    refine ⟨w :: ws, by rw [List.length_cons, hlen, Finset.card_insert_of_notMem hSF], fun y hy => ?_⟩
    rw [List.map_cons, List.prod_cons, AA.act_mul_apply,
      hws y fun T hT => hy T (Finset.mem_insert_of_mem hT), act_toffoli_ket, update_eq_add_single]
    -- the variables are unchanged
    have hvar : ∀ q, monSum b y F (b {q}) = 0 := fun q => monSum_apply_not y fun T hT e => by
      have := congrArg Finset.card (hb _ _ (sing q)
        (Finset.card_pos.1 (by have := hF' T hT; omega)) e)
      have := hF' T hT
      rw [Finset.card_singleton] at *
      omega
    -- the smaller monomial is there
    have hE : (y + monSum b y F) (b (S.erase p)) = mon b y (S.erase p) := by
      by_cases h2 : 2 ≤ (S.erase p).card
      · have hmem : S.erase p ∈ F := by
          rcases Finset.mem_insert.1 (hsub S (Finset.mem_insert_self _ _) _
            (Finset.erase_subset p S) h2) with h | h
          · exact absurd (congrArg Finset.card h) (by omega)
          · exact h
        rw [Pi.add_apply, monSum_apply_mem hb y hF' hmem,
          hy _ (Finset.mem_insert_of_mem hmem), zero_add]
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (show (S.erase p).card = 1 by omega)
        rw [hq, Pi.add_apply, hvar, add_zero, mon, Finset.prod_singleton]
    have hval : (y + monSum b y F) (w 0) * (y + monSum b y F) (w 1) = mon b y S := by
      show (y + monSum b y F) (b {p}) * (y + monSum b y F) (b (S.erase p)) = _
      rw [hE, Pi.add_apply, hvar, add_zero]
      exact Finset.mul_prod_erase S (fun q => y (b {q})) hp
    rw [hval, add_assoc]
    congr 2
    rw [monSum, monSum, Finset.sum_insert hSF, add_comm]
    rfl

/-! ## Lemma 2.2 at `y = 0` -/

/-- The wires of `MonomialsAtZero`: `x_q` on wire `q`, and the monomial of `S`, `|S| ≥ 2`, on the wire
that the ordering `e` gives to the bitstring of `S` (`z` is a junk value for `S = ∅`). -/
def monWires {n K : ℕ} (e : {a : Qubits n // 2 ≤ wt a} ≃ Fin K) (z : Fin (n + K))
    (S : Finset (Fin n)) : Fin (n + K) :=
  if h : 2 ≤ S.card then
    Fin.natAdd n (e ⟨(suppEquiv n).symm S, by rwa [wt_eq_card, Equiv.apply_symm_apply]⟩)
  else if h1 : S.Nonempty then Fin.castAdd K h1.choose else z

lemma monWires_big {n K : ℕ} (e : {a : Qubits n // 2 ≤ wt a} ≃ Fin K) (z : Fin (n + K))
    (a : {a : Qubits n // 2 ≤ wt a}) :
    monWires e z (suppEquiv n a.1) = Fin.natAdd n (e a) := by
  have h : 2 ≤ (suppEquiv n a.1).card := a.2
  rw [monWires, dite_eq_left h]
  congr 2
  exact Subtype.ext (Equiv.symm_apply_apply _ _)

lemma monWires_single {n K : ℕ} (e : {a : Qubits n // 2 ≤ wt a} ≃ Fin K) (z : Fin (n + K))
    (q : Fin n) : monWires e z {q} = Fin.castAdd K q := by
  have h : ¬ 2 ≤ ({q} : Finset (Fin n)).card := by
    rw [Finset.card_singleton]
    omega
  have h1 : ({q} : Finset (Fin n)).Nonempty := Finset.singleton_nonempty q
  rw [monWires, dite_eq_right h, dite_eq_left h1]
  congr 1
  exact Finset.mem_singleton.1 h1.choose_spec

lemma set_cases {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    (∃ q, S = {q}) ∨ ∃ a : {a : Qubits n // 2 ≤ wt a}, S = suppEquiv n a.1 := by
  by_cases h : 2 ≤ S.card
  · exact .inr ⟨⟨(suppEquiv n).symm S, by rwa [wt_eq_card, Equiv.apply_symm_apply]⟩,
      (Equiv.apply_symm_apply _ _).symm⟩
  · have := Finset.card_pos.2 hS
    exact .inl (Finset.card_eq_one.1 (by omega))

lemma monWires_inj {n K : ℕ} (e : {a : Qubits n // 2 ≤ wt a} ≃ Fin K) (z : Fin (n + K)) :
    InjNonempty (monWires e z) := by
  intro S T hS hT h
  rcases set_cases hS with ⟨p, rfl⟩ | ⟨a, rfl⟩ <;> rcases set_cases hT with ⟨q, rfl⟩ | ⟨c, rfl⟩
  · rw [monWires_single, monWires_single] at h
    rw [Fin.castAdd_injective _ _ h]
  · rw [monWires_single, monWires_big] at h
    exact absurd h (castAdd_ne_natAdd _ _)
  · rw [monWires_big, monWires_single] at h
    exact absurd h.symm (castAdd_ne_natAdd _ _)
  · rw [monWires_big, monWires_big] at h
    rw [e.injective (Fin.natAdd_injective _ _ h)]

lemma monomial_eq_prod {n : ℕ} (a x : Qubits n) : monomial a x = ∏ q ∈ suppEquiv n a, x q := by
  show _ = ∏ q ∈ Finset.univ.filter (fun i => a i = 1), x q
  rw [monomial, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases BOOLORCL.fin2_cases (a i) with h | h
  · rw [h, ite_eq_right (by decide)]
    exact pow_zero _
  · rw [h, ite_eq_left rfl]
    exact pow_one _

/-- **Tan25 Lemma 2.2 at `y = 0`** (the claim `MonomialsAtZero`). -/
theorem monomialsAtZero : MonomialsAtZero := by
  intro n e
  generalize 2 ^ n - n - 1 = K at e ⊢
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · -- no monomial of degree 2
    refine ⟨fun i => i.elim0, fun x => ?_⟩
    rw [List.ofFn_zero, List.prod_nil, act_one]
    show ket _ = ket _
    congr 2
    funext j
    exact j.elim0
  set b := monWires e (Fin.natAdd n ⟨0, hK⟩) with hbdef
  have hb : InjNonempty b := monWires_inj e _
  set F : Finset (Finset (Fin n)) := Finset.univ.filter fun S => 2 ≤ S.card with hFdef
  have hF : ∀ S ∈ F, 2 ≤ S.card := fun S hS => (Finset.mem_filter.1 hS).2
  have memF : ∀ {S : Finset (Fin n)}, 2 ≤ S.card → S ∈ F := fun h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  obtain ⟨ws, hlen, hws⟩ := exists_toffolis hb F hF fun _ _ _ _ h => memF h
  have hFK : F.card = K := by
    have h1 : Fintype.card {a : Qubits n // 2 ≤ wt a} = F.card := by
      rw [hFdef, ← Fintype.card_subtype]
      exact Fintype.card_congr ((suppEquiv n).subtypeEquiv fun a => Iff.rfl)
    rw [← h1, Fintype.card_congr e, Fintype.card_fin]
  have hlen' : ws.length = K := hlen.trans hFK
  refine ⟨fun i => ws[(i : ℕ)]'(by rw [hlen']; exact i.2), fun x => ?_⟩
  have hl : (List.ofFn fun i : Fin K => toffoli (ws[(i : ℕ)]'(by rw [hlen']; exact i.2))) =
      ws.map toffoli := by
    apply List.ext_getElem
    · simp [hlen']
    · intro i h1 h2
      simp
  -- every wire of `F` is one of the last `K`
  have big : ∀ S ∈ F, ∃ a, b S = Fin.natAdd n a := fun S hS => by
    rcases set_cases (Finset.card_pos.1 (by have := hF S hS; omega) : S.Nonempty) with
      ⟨q, rfl⟩ | ⟨a, rfl⟩
    · exact absurd (hF _ hS) (by rw [Finset.card_singleton]; omega)
    · exact ⟨e a, monWires_big e _ a⟩
  rw [hl, hws (Fin.append x 0) fun S hS => by
    obtain ⟨a, ha⟩ := big S hS
    rw [ha, Fin.append_right]
    rfl]
  congr 1
  funext u
  rw [Pi.add_apply]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) u
  · rw [Fin.append_left, Fin.append_left, monSum_apply_not, add_zero]
    intro S hS h
    obtain ⟨a, ha⟩ := big S hS
    exact castAdd_ne_natAdd _ _ (h.trans ha)
  · have hj : Fin.natAdd n j = b (suppEquiv n (e.symm j).1) := by
      rw [hbdef, monWires_big, Equiv.apply_symm_apply]
    rw [Fin.append_right, Fin.append_right, Pi.zero_apply, zero_add, hj,
      monSum_apply_mem hb _ hF (S := suppEquiv n (e.symm j).1) (memF (e.symm j).2), mon,
      monomial_eq_prod]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [hbdef, monWires_single, Fin.append_left]

/-! ## The gates as a program -/

lemma progOp_ctToffoli_eq (w : Fin 3 ↪ Fin N) :
    progOp (ctToffoli (w 0) (w 1) (w 2)) = toffoli w :=
  op_ext_of_ket fun y => by
    rw [act_toffoli_ket]
    exact actsBy_ctToffoli (w.injective.ne (by decide)) (w.injective.ne (by decide))
      (w.injective.ne (by decide)) y

/-- The Toffoli gates `ws` as a program; the last factor of the product runs first. -/
def toffProg (ws : List (Fin 3 ↪ Fin N)) : Program N :=
  ws.reverse.flatMap fun w => ctToffoli (w 0) (w 1) (w 2)

lemma toffProg_cons (w : Fin 3 ↪ Fin N) (ws : List (Fin 3 ↪ Fin N)) :
    toffProg (w :: ws) = toffProg ws ++ ctToffoli (w 0) (w 1) (w 2) := by
  simp [toffProg]

lemma progOp_toffProg : ∀ ws : List (Fin 3 ↪ Fin N), progOp (toffProg ws) = (ws.map toffoli).prod
  | [] => progOp_nil
  | w :: ws => by
    rw [toffProg_cons, progOp_append, progOp_toffProg ws, progOp_ctToffoli_eq, List.map_cons,
      List.prod_cons]

lemma tCount_toffProg : ∀ ws : List (Fin 3 ↪ Fin N), tCount (toffProg ws) = ws.length * 7
  | [] => by simp [toffProg, tCount_nil]
  | w :: ws => by
    rw [toffProg_cons, tCount_append, tCount_toffProg ws, tCount_ctToffoli, List.length_cons]
    ring

end

end QAlgLib.TANPROD
