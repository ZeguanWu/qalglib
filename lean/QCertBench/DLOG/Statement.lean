import QCertBench.DLOG.Defs

/-!
# DLOG: Shor's discrete-logarithm algorithm (statement)

Item `DLOG` (`items/DLOG/ITEM.md`), library block `dlog`, the target of family `DLOG`. The
definitions are in `QCertBench.DLOG.Defs`, whose header records the model. Reused, all accepted:
item QFT's `qftOp` and `labelEquiv`; item CIRCUIT's registers, `ket`, `act`, `measProj`, `prob`.
This file states; it proves nothing. `QCertBench.DLOG.Main` proves `statement : Statement`.

## Target

P. W. Shor, arXiv:quant-ph/9508027v2 (`Shor`), §6, pp. 19–23, checked on the rendered pages
(2026-11-10). In the setting `Setting` (a prime `p`, a generator `g`, `x ≡ g^r`, `0 ≤ r < p − 1`,
`q = 2^m` with `p < q < 2p`, a third register of `k` qubits with `p ≤ 2^k`):

* `Eq64`: (6.4), the probability of observing `|c, d, g^j mod p⟩` after (6.1)–(6.3).
* `Eq67`: (6.5)–(6.9), the amplitude sum as `e^{2πijc/q} ∑_b e^{2πibT/q} e^{2πiV/q}`.
* `GoodProb`: (6.12)–(6.17), each good output (one satisfying (6.10) and (6.11)) has probability at
  least `1/(20q²)`, for `p` large enough. Shor drops an `O(1/(pq))` term ("replacing this sum with an
  integral"), so the bound is for sufficiently large `p` (library issue DLOG-1).
* `Count`: "for every `c` there is exactly one `d` such that (6.10) holds"; at least `q/12` values
  of `c` satisfy (6.11); so at least `q/12` good pairs `(c, d)`.
* `Totals`: for `p` large enough, the probability of observing some good state is at least `1/480`,
  and each good `c` (with its `d`) is observed with probability at least `1/(40q)`.
* `Recover`: (6.18)–(6.19): `c'` is an integer, (6.18) holds, rounding `(p−1)d/q` to the nearest
  integer gives `−rc' mod (p − 1)`, and if `c'` is prime to `p − 1` this determines `r`.

## Not stated

* The recovery of `r` from several good samples after (6.19)–(6.20) (library issue DLOG-2): it rests
  on "after `480t` experiments, we are likely to obtain a sample of `t` good `c′`'s chosen equally
  likely from all good `c′`'s", asserted without proof (a run gives each good `c′` probability at
  least `1/(40q)`, not a uniform one); the choice of `t`, the search over sets of `c′`'s and over
  residues for primes below 18 sit on it (rule 5).
* The preparation of the uniform superposition over `p − 1` values (no method given) and the
  modular exponentiations (item MODEXP): the item starts from (6.1).
* Running time ("polynomial time", "two modular exponentiations and two quantum Fourier
  transforms"): no cost model here.
-/

namespace QCertBench.DLOG

open Matrix QCertBench.CIRCUIT QCertBench.QFT Complex Finset

noncomputable section

open scoped Classical

/-- The setting of §6: `p` prime, `g` a generator mod `p`, `x ≡ g^r` with `0 ≤ r < p − 1`,
`q = 2^m` with `p < q < 2p`, and `p ≤ 2^k` for the third register. -/
def Setting (p g x r m k : ℕ) : Prop :=
  p.Prime ∧ orderOf (g : ZMod p) = p - 1 ∧ r < p - 1 ∧ (x : ZMod p) = (g : ZMod p) ^ r ∧
    p < 2 ^ m ∧ 2 ^ m < 2 * p ∧ p ≤ 2 ^ k

/-- The probability of observing `|c, d, g^j mod p⟩`. -/
def probOut (p g x m k c d j : ℕ) : ℝ :=
  prob (measAll (m + m + k)) (state63 p g x m k) (lab3 m k c d ((g : ZMod p) ^ j).val)

/-- **(6.4)**: the probability of observing `|c, d, y⟩` with `y ≡ g^j` is
`|(1/((p−1)q)) ∑_{a − rb ≡ j} e^{2πi(ac + bd)/q}|²`. -/
def Eq64 : Prop :=
  ∀ p g x r m k : ℕ, Setting p g x r m k → ∀ c d j : ℕ, c < 2 ^ m → d < 2 ^ m → j < p - 1 →
    probOut p g x m k c d j =
      ‖((((p - 1 : ℕ) : ℝ) * 2 ^ m : ℝ) : ℂ)⁻¹ *
        ∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1),
          if ((a : ZMod (p - 1)) - (r : ZMod (p - 1)) * b = j) then
            ephase (2 ^ m) ((a : ℝ) * c + (b : ℝ) * d) else 0‖ ^ 2

/-- **(6.5)–(6.9)**: the sum in (6.4) is `e^{2πijc/q} ∑_{b=0}^{p−2} e^{2πibT/q} e^{2πiV/q}`. -/
def Eq67 : Prop :=
  ∀ p g x r m k : ℕ, Setting p g x r m k → ∀ c d j : ℕ, c < 2 ^ m → d < 2 ^ m → j < p - 1 →
    (∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1),
        if ((a : ZMod (p - 1)) - (r : ZMod (p - 1)) * b = j) then
          ephase (2 ^ m) ((a : ℝ) * c + (b : ℝ) * d) else 0) =
      ephase (2 ^ m) ((j : ℝ) * c) *
        ∑ b ∈ range (p - 1),
          ephase (2 ^ m) ((b : ℝ) * tVal p (2 ^ m) r c d) * ephase (2 ^ m) (vVal p (2 ^ m) r c b j)

/-- **(6.12)–(6.17)**: for `p` large enough, every good output has probability at least `1/(20q²)`. -/
def GoodProb : Prop :=
  ∃ P₀ : ℕ, ∀ p g x r m k : ℕ, Setting p g x r m k → P₀ ≤ p →
    ∀ c d j : ℕ, c < 2 ^ m → d < 2 ^ m → j < p - 1 → IsGood p (2 ^ m) r c d →
      1 / (20 * ((2 : ℝ) ^ m) ^ 2) ≤ probOut p g x m k c d j

/-- **Counting the good pairs**: for every `c` exactly one `d` satisfies (6.10); at least `q/12`
values of `c` satisfy (6.11); so at least `q/12` pairs `(c, d)` are good. -/
def Count : Prop :=
  ∀ p g x r m k : ℕ, Setting p g x r m k →
    (∀ c, c < 2 ^ m → ∃! d, d < 2 ^ m ∧ |braceq (2 ^ m) (tVal p (2 ^ m) r c d)| ≤ 1 / 2) ∧
    ((2 : ℝ) ^ m / 12 ≤
      ((range (2 ^ m)).filter fun c : ℕ =>
        |braceq (2 ^ m) ((c : ℝ) * ((p : ℝ) - 1))| ≤ (2 : ℝ) ^ m / 12).card) ∧
    ((2 : ℝ) ^ m / 12 ≤
      ((range (2 ^ m) ×ˢ range (2 ^ m)).filter fun cd : ℕ × ℕ => IsGood p (2 ^ m) r cd.1 cd.2).card)

/-- **The probability of a good outcome**: for `p` large enough, the probability of observing some
good state `|c, d, g^j⟩` is at least `1/480`, and each good pair `(c, d)` is observed with
probability at least `(p − 1)/(20q²) ≥ 1/(40q)`. -/
def Totals : Prop :=
  ∃ P₀ : ℕ, ∀ p g x r m k : ℕ, Setting p g x r m k → P₀ ≤ p →
    (1 / 480 ≤ ∑ cd ∈ (range (2 ^ m) ×ˢ range (2 ^ m)).filter (fun cd : ℕ × ℕ => IsGood p (2 ^ m) r cd.1 cd.2),
        ∑ j ∈ range (p - 1), probOut p g x m k cd.1 cd.2 j) ∧
    ∀ c d : ℕ, c < 2 ^ m → d < 2 ^ m → IsGood p (2 ^ m) r c d →
      1 / (40 * (2 : ℝ) ^ m) ≤ ∑ j ∈ range (p - 1), probOut p g x m k c d j

/-- **(6.18)–(6.19)**: for a good pair, `c' = (c(p−1) − {c(p−1)}_q)/q` is an integer; (6.18)
`d/q + rc'/(p−1)` is within `1/(2q)` of an integer; rounding `(p−1)d/q` gives `−rc' mod (p − 1)`; and
if `c'` is prime to `p − 1`, `r` is the only residue `s < p − 1` with this property. -/
def Recover : Prop :=
  ∀ p g x r m k : ℕ, Setting p g x r m k → ∀ c d : ℕ, c < 2 ^ m → d < 2 ^ m →
    IsGood p (2 ^ m) r c d →
    ((c : ℝ) * ((p : ℝ) - 1) - braceq (2 ^ m) ((c : ℝ) * ((p : ℝ) - 1))) / 2 ^ m = cPrime p (2 ^ m) c ∧
    (∃ i : ℤ, |(d : ℝ) / 2 ^ m + r * cPrime p (2 ^ m) c / ((p : ℝ) - 1) - i| ≤ 1 / (2 * 2 ^ m)) ∧
    ((p - 1 : ℕ) : ℤ) ∣ round (((p : ℝ) - 1) * d / 2 ^ m) + r * cPrime p (2 ^ m) c ∧
    (IsCoprime (cPrime p (2 ^ m) c) ((p - 1 : ℕ) : ℤ) → ∀ s : ℕ, s < p - 1 →
      ((p - 1 : ℕ) : ℤ) ∣ round (((p : ℝ) - 1) * d / 2 ^ m) + s * cPrime p (2 ^ m) c → s = r)

/-- The statement of item `DLOG`. -/
def Statement : Prop :=
  Eq64 ∧ Eq67 ∧ GoodProb ∧ Count ∧ Totals ∧ Recover

end

end QCertBench.DLOG
