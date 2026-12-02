import QCertBench.MATPOWER.Statement
import QCertBench.AGGWTOMO.Lemma5

/-!
# MATPOWER: algorithms that call a block-encoding (basic facts)

* `Alg.eval_mem`: an algorithm's operator is unitary when `U` is.
* `Alg.bind`: each use of `U` replaced by an algorithm `B`; its operator is that of `A` with `B`'s operator as the
  oracle, and its uses multiply.
* `Alg.ofProg`: a query algorithm of item AGGWTOMO (`Prog`, HAMSIM's `QAlg` with one box and full access) with its
  box implemented by an algorithm `G`; same operator, `G.uses` uses per query.
* `castW`, `isBlockEncoding_castW`: the same register counted as `n'` qubits.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query QCertBench.HAMSIM
  QCertBench.AGGWTOMO
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Alg

variable {k : ℕ}

lemma eval_mem {U : Op k} (hU : U ∈ unitaryGroup (Qubits k) ℂ) :
    ∀ {n : ℕ} (A : Alg k n), A.eval U ∈ unitaryGroup (Qubits n) ℂ
  | _, call => hU
  | _, free _ hV => hV
  | _, seq A B => mul_mem (eval_mem hU B) (eval_mem hU A)
  | _, adj A => conjTranspose_mem_unitaryGroup (eval_mem hU A)
  | _, ctrl A => controlled_mem_unitaryGroup (eval_mem hU A)
  | _, place A w => embed_mem_unitaryGroup w (eval_mem hU A)

/-- `A` with each use of `U` replaced by `B`. -/
def bind {k' : ℕ} (B : Alg k' k) : {n : ℕ} → Alg k n → Alg k' n
  | _, call => B
  | _, free V hV => free V hV
  | _, seq A₁ A₂ => seq (bind B A₁) (bind B A₂)
  | _, adj A => adj (bind B A)
  | _, ctrl A => ctrl (bind B A)
  | _, place A w => place (bind B A) w

lemma eval_bind {k' : ℕ} (B : Alg k' k) (U : Op k') :
    ∀ {n : ℕ} (A : Alg k n), (bind B A).eval U = A.eval (B.eval U)
  | _, call => rfl
  | _, free _ _ => rfl
  | _, seq A₁ A₂ => by
    show (bind B A₂).eval U * (bind B A₁).eval U = _
    rw [eval_bind B U A₁, eval_bind B U A₂]
    rfl
  | _, adj A => by
    show ((bind B A).eval U)ᴴ = _
    rw [eval_bind B U A]
    rfl
  | _, ctrl A => by
    show controlled ((bind B A).eval U) = _
    rw [eval_bind B U A]
    rfl
  | _, place A w => by
    show embed w ((bind B A).eval U) = _
    rw [eval_bind B U A]
    rfl

lemma uses_bind {k' : ℕ} (B : Alg k' k) :
    ∀ {n : ℕ} (A : Alg k n), (bind B A).uses = A.uses * B.uses
  | _, call => (one_mul _).symm
  | _, free _ _ => (zero_mul _).symm
  | _, seq A₁ A₂ => by
    show (bind B A₁).uses + (bind B A₂).uses = (A₁.uses + A₂.uses) * B.uses
    rw [uses_bind B A₁, uses_bind B A₂, add_mul]
  | _, adj A => uses_bind B A
  | _, ctrl A => uses_bind B A
  | _, place A _ => uses_bind B A

/-- A box symbol, the box implemented by `G`. -/
def ofBox {k' : ℕ} (G : Alg k' k) {acc : Access} : {j : ℕ} → BoxSym k acc j → Alg k' j
  | _, .fwd => G
  | _, .inv _ => adj G
  | _, .ctrl _ => ctrl G
  | _, .ctrlInv _ _ => ctrl (adj G)

/-- A symbol of AGGWTOMO's query algorithms, the box implemented by `G`. -/
def ofSym {k' : ℕ} (G : Alg k' k) {j : ℕ} :
    FSym Unit (fun _ => k) (fun _ => fullAccess) j → Alg k' j
  | .inl V => free V.1 V.2
  | .inr b => ofBox G b.2

/-- **A query algorithm of AGGWTOMO with its box implemented by `G`.** -/
def ofProg {k' : ℕ} (G : Alg k' k) {N : ℕ} : Prog k N → Alg k' N
  | [] => free 1 (one_mem _)
  | i :: P => seq (place (ofSym G i.gate) i.wires) (ofProg G P)

lemma eval_ofSym {k' : ℕ} (G : Alg k' k) (U : Op k') {j : ℕ}
    (σ : FSym Unit (fun _ => k) (fun _ => fullAccess) j) :
    (ofSym G σ).eval U = QAlg.interp (fun _ => G.eval U) j σ := by
  rcases σ with V | ⟨_, b⟩
  · rfl
  · cases b <;> rfl

lemma eval_ofProg {k' : ℕ} (G : Alg k' k) (U : Op k') {N : ℕ} (P : Prog k N) :
    (ofProg G P).eval U = QAlg.eval (fun _ => G.eval U) P := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    show (ofProg G P).eval U * embed i.wires ((ofSym G i.gate).eval U) = _
    rw [ih, eval_ofSym]
    rfl

lemma uses_ofProg {k' : ℕ} (G : Alg k' k) {N : ℕ} (P : Prog k N) :
    (ofProg G P).uses = G.uses * QAlg.queries P := by
  induction P with
  | nil => simp [ofProg, uses, QAlg.queries, Circuit.count]
  | cons i P ih =>
    show (ofSym G i.gate).uses + (ofProg G P).uses = _
    rw [ih]
    simp only [QAlg.queries, Circuit.count, List.countP_cons] at ih ⊢
    rcases i with ⟨V | ⟨_, b⟩, w⟩
    · simp [ofSym, uses]
    · cases b <;> simp [ofSym, ofBox, uses, mul_add, add_comm]

end Alg

/-- The same register of `n = n'` qubits, counted as `n'` qubits. -/
def castW {n n' : ℕ} (h : n = n') : Fin n ↪ Fin n' :=
  (finCongr h).toEmbedding

lemma isBlockEncoding_castW {b b' s : ℕ} (h : b = b') {β ε : ℝ} {A : Op s} {W : Op (b + s)}
    (hW : IsBlockEncoding β b ε A W) :
    IsBlockEncoding β b' ε A (embed (castW (congrArg (· + s) h)) W) := by
  subst h
  have hw : castW (congrArg (· + s) (rfl : b = b)) = Function.Embedding.refl _ := by
    ext i
    rfl
  rw [hw, embed_refl]
  exact hW

end

end QCertBench.MATPOWER
