import QCertBench.FPAA.Trace

/-!
# FPAA: interleaved products and their reversal

`pdesc S h a n = S h(a+n) S ⋯ S h(a+1) S` and `pasc S g a n = S g(a+1) S ⋯ S g(a+n) S`. The
transpose of a `pdesc` is a `pasc`, conjugation acts factorwise, and a `pdesc` whose factors are
those of a `pasc` in reverse order is equal to it. Item `FPAA` uses these to show
`X K X = Kᵀ` for the palindromic product `K` of its proof (`items/FPAA/ITEM.md`, "Proof route",
step 4).
-/

namespace QCertBench.FPAA

open Matrix

noncomputable section

section Monoid

variable {M : Type*} [Monoid M]

/-- `S * h (a+n) * S * ⋯ * h (a+1) * S`. -/
def pdesc (S : M) (h : ℕ → M) (a : ℕ) : ℕ → M
  | 0 => S
  | n + 1 => S * h (a + n + 1) * pdesc S h a n

/-- `S * g (a+1) * S * ⋯ * g (a+n) * S`. -/
def pasc (S : M) (g : ℕ → M) (a : ℕ) : ℕ → M
  | 0 => S
  | n + 1 => pasc S g a n * g (a + n + 1) * S

lemma pasc_succ_left (S : M) (g : ℕ → M) :
    ∀ (n a : ℕ), pasc S g a (n + 1) = S * g (a + 1) * pasc S g (a + 1) n
  | 0, a => by simp [pasc]
  | n + 1, a => by
    rw [pasc, pasc_succ_left S g n a, pasc]
    rw [show a + 1 + n + 1 = a + (n + 1) + 1 by omega]
    simp only [mul_assoc]

/-- A `pdesc` whose factors are those of a `pasc` in reverse order equals it. -/
lemma pdesc_eq_pasc (S : M) (h g : ℕ → M) :
    ∀ (n a b : ℕ), (∀ k, 1 ≤ k → k ≤ n → h (a + k) = g (b + n + 1 - k)) →
      pdesc S h a n = pasc S g b n
  | 0, a, b, _ => rfl
  | n + 1, a, b, hk => by
    rw [pdesc, pasc_succ_left]
    have h1 : h (a + n + 1) = g (b + 1) := by
      have := hk (n + 1) (by omega) le_rfl
      rw [show a + (n + 1) = a + n + 1 by omega, show b + (n + 1) + 1 - (n + 1) = b + 1 by omega]
        at this
      exact this
    rw [h1, pdesc_eq_pasc S h g n a (b + 1) fun k hk1 hkn => ?_]
    rw [hk k hk1 (by omega)]
    congr 1
    omega

/-- `S * descProd (j ↦ h(2j) S h(2j−1) S) l = pdesc S h 0 (2l)`. -/
lemma mul_descProd_pairs (S : M) (h : ℕ → M) :
    ∀ l, S * descProd (fun j => h (2 * j) * S * h (2 * j - 1) * S) l = pdesc S h 0 (2 * l)
  | 0 => by simp [descProd, pdesc]
  | l + 1 => by
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, pdesc, pdesc, ← mul_descProd_pairs S h l,
      descProd, show 0 + (2 * l + 1) + 1 = 2 * (l + 1) by ring, show 0 + 2 * l + 1 = 2 * (l + 1) - 1
        by omega]
    simp only [mul_assoc]

end Monoid

section Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma transpose_pdesc (S : Matrix m m ℂ) (h : ℕ → Matrix m m ℂ) (a : ℕ) :
    ∀ n, (pdesc S h a n)ᵀ = pasc Sᵀ (fun k => (h k)ᵀ) a n
  | 0 => rfl
  | n + 1 => by
    rw [pdesc, pasc, transpose_mul, transpose_mul, transpose_pdesc S h a n, Matrix.mul_assoc]

/-- Conjugating by an involution `X` with `X h(k) X = −h'(k)` on the factors used. -/
lemma conj_pdesc {X : Matrix m m ℂ} (hX : X * X = 1) (S : Matrix m m ℂ) (h h' : ℕ → Matrix m m ℂ)
    (a : ℕ) : ∀ n, (∀ k, a + 1 ≤ k → k ≤ a + n → X * h k * X = -h' k) →
      X * pdesc S h a n * X = (-1 : ℂ) ^ n • pdesc (X * S * X) h' a n
  | 0, _ => by simp [pdesc, Matrix.mul_assoc]
  | n + 1, hk => by
    have ih := conj_pdesc hX S h h' a n fun k hk1 hk2 => hk k hk1 (by omega)
    have hh := hk (a + n + 1) (by omega) (by omega)
    have e : X * (S * h (a + n + 1) * pdesc S h a n) * X =
        (X * S * X) * (X * h (a + n + 1) * X) * (X * pdesc S h a n * X) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X X, hX, Matrix.one_mul, ← Matrix.mul_assoc X X, hX, Matrix.one_mul]
    rw [pdesc, e, hh, ih, pdesc, pow_succ, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
      smul_neg, mul_neg_one, neg_smul]

/-- `pdesc S h 0 n = S * prodBelow (k ↦ h(k+1) S) n`. -/
lemma pdesc_zero_eq (S : Matrix m m ℂ) (h : ℕ → Matrix m m ℂ) :
    ∀ n, pdesc S h 0 n = S * prodBelow (fun k => h (k + 1) * S) n
  | 0 => by simp [pdesc, prodBelow]
  | n + 1 => by
    rw [pdesc, pdesc_zero_eq S h n, prodBelow, Nat.zero_add]
    simp only [Matrix.mul_assoc]

/-- The trace of `pdesc S h 0 n` is the cyclic trace of `∏_{k ≤ n} h(k) S` when `h 0 = 1`. -/
lemma trace_pdesc (S : Matrix m m ℂ) (h : ℕ → Matrix m m ℂ) (h0 : h 0 = 1) (n : ℕ) :
    trace (pdesc S h 0 n) = trace (prodBelow (fun k => h k * S) (n + 1)) := by
  rw [pdesc_zero_eq, Matrix.trace_mul_comm, prodBelow_succ' (fun k => h k * S) n, h0,
    Matrix.one_mul]

end Matrix

end

end QCertBench.FPAA
