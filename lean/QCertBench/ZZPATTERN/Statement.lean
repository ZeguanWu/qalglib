import QCertBench.ZZPATTERN.Model

/-!
# ZZPATTERN: statement

Item `ZZPATTERN` (`items/ZZPATTERN/ITEM.md`), library block `zzpattern`. The definitions are in
`QCertBench.ZZPATTERN.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.ZZPATTERN.Main` proves `statement : Statement`.

Source: LQRSS22 = arXiv:2110.14642v2, main text p. 2 and Supplemental Material §I (SM pp. 1–4,
PDF pp. 8–11).

## What is stated (reading choices in `ITEM.md`)

* The two-site pattern of SM §I.A, Fig. S1(a):
  - `FirstRound₂`: Eqs. (S9)–(S11) on `|G_proj⟩` (`n = 1` and `n = 3`);
  - `Combined₂`: Eq. (S12), for every angle;
  - `SecondRound₂`: Eq. (S13) on `|G'_proj⟩`;
  - `Gadget₂`: for every central angle and every outcome string, `|G'_proj⟩ ≠ 0` (issue MBS-9,
    proved), and RBB03 Theorem 1 gives `U_g U_Σ` with `U_g = R_zz(−P_φ̄ φ̄) U_swap` and `U_Σ` of (S14);
  - `RzzGate`: with the adaptive angle (S15), `U_g U_Σ = U'_Σ R_zz(θ) U_swap`, so the pattern realizes
    `R_zz^{(1,2)}(θ)` up to the swap and the byproduct.
* The three-site pattern of SM §I.B, Fig. S1(b): `FirstRound₃` ((S16)–(S20)), `Combined₃` ((S21)
  and its two counterparts), `SecondRound₃` ((S22)), `Gadget₃` ((S23)), `RzzzGate` ((S24)).
* `Rounds`: `|G'_proj⟩` is `|G_proj⟩` with the central projector applied.
* `Counts`: 12 and 29 qubits, `(2N−1)² − (N−1)` body qubits for `N = 2, 3`, 10 measurements for
  `N = 2` (main text p. 2, "12(10)").
* `EulerLeg`: Eq. (S8), RBB03's rotation gadget (item CLUSTERGATES) in the source's notation.

Not stated (`ITEM.md`): longer strings and the general count `(2N−1)² − (N−1)` (issue MBS-2, rule 5);
the input projectors of the text above (S3) (MBS-11).
-/

namespace QCertBench.ZZPATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.CLUSTER2DUNIV

noncomputable section

/-! ## The two-site pattern (SM §I.A) -/

/-- **Eqs. (S9)–(S11)** (SM p. 2): the first-round projected SLCS `|G_proj⟩` of Fig. S1(a) satisfies
`Z_{(2,2)}Z_{(5,1)}Z_{(5,3)}|G_proj⟩ = (−1)^{s(3,2)+s(4,1)+s(4,3)}|G_proj⟩`,
`X_{(1,n)}X_{(2,2)}X_{(5,n̄)}|G_proj⟩ = (−1)^{s(3,n̄)}|G_proj⟩` and
`Z_{(1,n)}Z_{(5,n̄)}|G_proj⟩ = (−1)^{s(2,n)+s(3,2)+s(4,n̄)}|G_proj⟩`, for `(n, n̄) = (1, 3)` and `(3, 1)`,
for every outcome string. -/
def FirstRound₂ : Prop :=
  ∀ s : sites₂ → Fin 2,
    vact (zAt (q2 2 2) * zAt (q2 5 1) * zAt (q2 5 3)) (gproj₂ s) =
        sgn (s (q2 3 2) + s (q2 4 1) + s (q2 4 3)) • gproj₂ s ∧
    vact (xAt (q2 1 1) * xAt (q2 2 2) * xAt (q2 5 3)) (gproj₂ s) = sgn (s (q2 3 3)) • gproj₂ s ∧
    vact (xAt (q2 1 3) * xAt (q2 2 2) * xAt (q2 5 1)) (gproj₂ s) = sgn (s (q2 3 1)) • gproj₂ s ∧
    vact (zAt (q2 1 1) * zAt (q2 5 3)) (gproj₂ s) =
        sgn (s (q2 2 1) + s (q2 3 2) + s (q2 4 3)) • gproj₂ s ∧
    vact (zAt (q2 1 3) * zAt (q2 5 1)) (gproj₂ s) =
        sgn (s (q2 2 3) + s (q2 3 2) + s (q2 4 1)) • gproj₂ s

/-- **Eq. (S12)** (SM p. 3), "for arbitrary angle `φ̄_{1,2}`": with `P_φ̄ = (−1)^{s(3,2)+s(4,1)+s(4,3)}`
and `Q_φ̄ = (−1)^{s(3,n̄)}`, `X_{(1,n)} R_z^{(2,2)}(φ̄) X_{(2,2)} R_z^{(2,2)}(−φ̄) R_zz^{((5,1),(5,3))}(−P_φ̄ φ̄)
X_{(5,n̄)} R_zz^{((5,1),(5,3))}(P_φ̄ φ̄)|G_proj⟩ = Q_φ̄|G_proj⟩`, for `(n, n̄) = (1, 3)` and `(3, 1)`. -/
def Combined₂ : Prop :=
  ∀ (φ : ℝ) (s : sites₂ → Fin 2),
    vact (xAt (q2 1 1) * rzAt (q2 2 2) φ * xAt (q2 2 2) * rzAt (q2 2 2) (-φ) *
        place g₂.out (rzz (-(pSign₂ s * φ))) * xAt (q2 5 3) * place g₂.out (rzz (pSign₂ s * φ)))
      (gproj₂ s) = sgn (s (q2 3 3)) • gproj₂ s ∧
    vact (xAt (q2 1 3) * rzAt (q2 2 2) φ * xAt (q2 2 2) * rzAt (q2 2 2) (-φ) *
        place g₂.out (rzz (-(pSign₂ s * φ))) * xAt (q2 5 1) * place g₂.out (rzz (pSign₂ s * φ)))
      (gproj₂ s) = sgn (s (q2 3 1)) • gproj₂ s

/-- **Eq. (S13)** (SM p. 3): after the central measurement in `𝓑(φ̄_{1,2})`, the second-round projected
SLCS `|G'_proj⟩` (all eight body outcomes, inputs not measured) satisfies
`X_{(1,n)} R_zz(−P_φ̄ φ̄) X_{(5,n̄)} R_zz(P_φ̄ φ̄)|G'_proj⟩ = (−1)^{s(2,2)+s(3,n̄)}|G'_proj⟩` and
`Z_{(1,n)} R_zz(−P_φ̄ φ̄) Z_{(5,n̄)} R_zz(P_φ̄ φ̄)|G'_proj⟩ = (−1)^{s(2,n)+s(3,2)+s(4,n̄)}|G'_proj⟩`
(`R_zz` on `(5,1), (5,3)`), for `(n, n̄) = (1, 3)` and `(3, 1)`, every angle and every outcome string. -/
def SecondRound₂ : Prop :=
  ∀ (φ : ℝ) (s : sites₂ → Fin 2),
    vact (xAt (q2 1 1) * place g₂.out (rzz (-(pSign₂ s * φ))) * xAt (q2 5 3) *
        place g₂.out (rzz (pSign₂ s * φ))) (gproj₂' φ s) =
      sgn (s (q2 2 2) + s (q2 3 3)) • gproj₂' φ s ∧
    vact (zAt (q2 1 1) * place g₂.out (rzz (-(pSign₂ s * φ))) * zAt (q2 5 3) *
        place g₂.out (rzz (pSign₂ s * φ))) (gproj₂' φ s) =
      sgn (s (q2 2 1) + s (q2 3 2) + s (q2 4 3)) • gproj₂' φ s ∧
    vact (xAt (q2 1 3) * place g₂.out (rzz (-(pSign₂ s * φ))) * xAt (q2 5 1) *
        place g₂.out (rzz (pSign₂ s * φ))) (gproj₂' φ s) =
      sgn (s (q2 2 2) + s (q2 3 1)) • gproj₂' φ s ∧
    vact (zAt (q2 1 3) * place g₂.out (rzz (-(pSign₂ s * φ))) * zAt (q2 5 1) *
        place g₂.out (rzz (pSign₂ s * φ))) (gproj₂' φ s) =
      sgn (s (q2 2 3) + s (q2 3 2) + s (q2 4 1)) • gproj₂' φ s

/-- **The two-site gadget** (SM p. 3, "comparison of Eq. (S13) with Eqs. (S3) and (S4)", by RBB03
Theorem 1, item GADGETTHM): for every central angle `φ̄` and every outcome string, the body projection
`|G'_proj⟩` is nonzero (issue MBS-9, proved), and Scheme 1 on Fig. S1(a) (body as above, then the
inputs in `σ_x`) realizes `U_g U_Σ` on the outputs, with `U_g = R_zz^{(1,2)}(−P_φ̄ φ̄) U_swap^{(1,2)}` and
`U_Σ` of Eq. (S14), up to a factor that does not depend on the input (item CLUSTER2DUNIV's
`Realizes`); a nonzero input gives a nonzero output. -/
def Gadget₂ : Prop :=
  ∀ (φ : ℝ) (s : sites₂ → Fin 2),
    gproj₂' φ s ≠ 0 ∧
    Realizes sites₂ g₂ (dir₂ φ) s (gate₂ φ s * byprod₂ s) ∧
    ∀ ψ : State 2, ψ ≠ 0 → gadgetOut sites₂ g₂ (dir₂ φ) s ψ ≠ 0

/-- **The adaptive angle (S15)** (SM p. 3): with `φ̄_{1,2} = −(−1)^{s(2,1)+s(2,3)+s(3,2)} θ`, "switching
`U_g` and `U_Σ`" gives `U_g U_Σ = U'_Σ R_zz^{(1,2)}(θ) U_swap^{(1,2)}`, `U'_Σ = U_swap U_Σ U_swap`; so the
pattern realizes `R_zz^{(1,2)}(θ)` up to the swap and the byproduct, for every `θ` and every outcome
string. -/
def RzzGate : Prop :=
  ∀ (θ : ℝ) (s : sites₂ → Fin 2),
    gate₂ (angle₂ θ s) s * byprod₂ s = byprodOut₂ s * rzz θ * swapMat ∧
    Realizes sites₂ g₂ (dir₂ (angle₂ θ s)) s (byprodOut₂ s * rzz θ * swapMat)

/-! ## The three-site pattern (SM §I.B) -/

/-- **Eqs. (S16)–(S20)** (SM p. 3): the first-round projected SLCS `|G_proj⟩` of Fig. S1(b) satisfies
`Z_{(3,3)}Z_{(7,1)}Z_{(7,3)}Z_{(7,5)}|G_proj⟩ = (−1)^{s(4,3)+s(5,2)+s(5,4)+s(6,1)+s(6,3)+s(6,5)}|G_proj⟩`,
`X_{(1,n)}X_{(3,3)}X_{(7,n̄)}|G_proj⟩ = (−1)^{s(2,m)+s(4,m̄)+s(5,n̄)}|G_proj⟩`,
`X_{(1,3)}X_{(3,3)}X_{(7,3)}|G_proj⟩ = (−1)^{s(2,2)+s(2,4)+s(3,1)+s(3,5)+s(4,2)+s(4,4)+s(5,3)}|G_proj⟩`,
`Z_{(1,n)}Z_{(7,n̄)}|G_proj⟩ = (−1)^{s(2,n)+s(3,m)+s(4,3)+s(5,m̄)+s(6,n̄)}|G_proj⟩` and
`Z_{(1,3)}Z_{(7,3)}|G_proj⟩ = (−1)^{s(2,3)+s(3,2)+s(3,4)+s(4,1)+s(4,3)+s(4,5)+s(5,2)+s(5,4)+s(6,3)}|G_proj⟩`,
for `(n, m, n̄, m̄) = (1, 2, 5, 4)` and `(5, 4, 1, 2)`, for every outcome string. -/
def FirstRound₃ : Prop :=
  ∀ s : sites₃ → Fin 2,
    vact (zAt (q3 3 3) * zAt (q3 7 1) * zAt (q3 7 3) * zAt (q3 7 5)) (gproj₃ s) =
        sgn (s (q3 4 3) + s (q3 5 2) + s (q3 5 4) + s (q3 6 1) + s (q3 6 3) + s (q3 6 5)) •
          gproj₃ s ∧
    vact (xAt (q3 1 1) * xAt (q3 3 3) * xAt (q3 7 5)) (gproj₃ s) =
        sgn (s (q3 2 2) + s (q3 4 4) + s (q3 5 5)) • gproj₃ s ∧
    vact (xAt (q3 1 5) * xAt (q3 3 3) * xAt (q3 7 1)) (gproj₃ s) =
        sgn (s (q3 2 4) + s (q3 4 2) + s (q3 5 1)) • gproj₃ s ∧
    vact (xAt (q3 1 3) * xAt (q3 3 3) * xAt (q3 7 3)) (gproj₃ s) =
        sgn (s (q3 2 2) + s (q3 2 4) + s (q3 3 1) + s (q3 3 5) + s (q3 4 2) + s (q3 4 4) +
          s (q3 5 3)) • gproj₃ s ∧
    vact (zAt (q3 1 1) * zAt (q3 7 5)) (gproj₃ s) =
        sgn (s (q3 2 1) + s (q3 3 2) + s (q3 4 3) + s (q3 5 4) + s (q3 6 5)) • gproj₃ s ∧
    vact (zAt (q3 1 5) * zAt (q3 7 1)) (gproj₃ s) =
        sgn (s (q3 2 5) + s (q3 3 4) + s (q3 4 3) + s (q3 5 2) + s (q3 6 1)) • gproj₃ s ∧
    vact (zAt (q3 1 3) * zAt (q3 7 3)) (gproj₃ s) =
        sgn (s (q3 2 3) + s (q3 3 2) + s (q3 3 4) + s (q3 4 1) + s (q3 4 3) + s (q3 4 5) +
          s (q3 5 2) + s (q3 5 4) + s (q3 6 3)) • gproj₃ s

/-- **Eq. (S21) and its counterpart** (SM p. 3), "for arbitrary angle `φ̄_{1,2,3}`": with
`P_φ̄ = (−1)^{s(4,3)+s(5,2)+s(5,4)+s(6,1)+s(6,3)+s(6,5)}`,
`X_{(1,n)} R_z^{(3,3)}(φ̄) X_{(3,3)} R_z^{(3,3)}(−φ̄) R_zzz(−P_φ̄ φ̄) X_{(7,n̄)} R_zzz(P_φ̄ φ̄)|G_proj⟩ =
Q_φ̄|G_proj⟩` (`R_zzz` on `(7,1), (7,3), (7,5)`) with `Q_φ̄ = (−1)^{s(2,m)+s(4,m̄)+s(5,n̄)}` for
`(n, m, n̄, m̄) = (1, 2, 5, 4)` and `(5, 4, 1, 2)`, and, "by replacement `X_{(1,n)} → X_{(1,3)}`,
`X_{(7,n̄)} → X_{(7,3)}`", with `Q_φ̄ = (−1)^{s(2,2)+s(2,4)+s(3,1)+s(3,5)+s(4,2)+s(4,4)+s(5,3)}`. -/
def Combined₃ : Prop :=
  ∀ (φ : ℝ) (s : sites₃ → Fin 2),
    vact (xAt (q3 1 1) * rzAt (q3 3 3) φ * xAt (q3 3 3) * rzAt (q3 3 3) (-φ) *
        place g₃.out (rzzz (-(pSign₃ s * φ))) * xAt (q3 7 5) * place g₃.out (rzzz (pSign₃ s * φ)))
      (gproj₃ s) = sgn (s (q3 2 2) + s (q3 4 4) + s (q3 5 5)) • gproj₃ s ∧
    vact (xAt (q3 1 5) * rzAt (q3 3 3) φ * xAt (q3 3 3) * rzAt (q3 3 3) (-φ) *
        place g₃.out (rzzz (-(pSign₃ s * φ))) * xAt (q3 7 1) * place g₃.out (rzzz (pSign₃ s * φ)))
      (gproj₃ s) = sgn (s (q3 2 4) + s (q3 4 2) + s (q3 5 1)) • gproj₃ s ∧
    vact (xAt (q3 1 3) * rzAt (q3 3 3) φ * xAt (q3 3 3) * rzAt (q3 3 3) (-φ) *
        place g₃.out (rzzz (-(pSign₃ s * φ))) * xAt (q3 7 3) * place g₃.out (rzzz (pSign₃ s * φ)))
      (gproj₃ s) = sgn (s (q3 2 2) + s (q3 2 4) + s (q3 3 1) + s (q3 3 5) + s (q3 4 2) +
        s (q3 4 4) + s (q3 5 3)) • gproj₃ s

/-- **Eq. (S22)** (SM p. 3): after the central measurement in `𝓑(φ̄_{1,2,3})`, the second-round
projected SLCS `|G'_proj⟩` (all 23 body outcomes, inputs not measured) satisfies, row by row,
`O_in R_zzz(−P_φ̄ φ̄) O_out R_zzz(P_φ̄ φ̄)|G'_proj⟩ = (±1)|G'_proj⟩` (`R_zzz` on `(7,1), (7,3), (7,5)`) for
`(O_in, O_out) = (X_{(1,n)}, X_{(7,n̄)})`, `(Z_{(1,n)}, Z_{(7,n̄)})`, `(X_{(1,3)}, X_{(7,3)})`,
`(Z_{(1,3)}, Z_{(7,3)})` with the printed signs, for `(n, m, n̄, m̄) = (1, 2, 5, 4)` and `(5, 4, 1, 2)`,
every angle and every outcome string. -/
def SecondRound₃ : Prop :=
  ∀ (φ : ℝ) (s : sites₃ → Fin 2),
    vact (xAt (q3 1 1) * place g₃.out (rzzz (-(pSign₃ s * φ))) * xAt (q3 7 5) *
        place g₃.out (rzzz (pSign₃ s * φ))) (gproj₃' φ s) =
      sgn (s (q3 2 2) + s (q3 3 3) + s (q3 4 4) + s (q3 5 5)) • gproj₃' φ s ∧
    vact (zAt (q3 1 1) * place g₃.out (rzzz (-(pSign₃ s * φ))) * zAt (q3 7 5) *
        place g₃.out (rzzz (pSign₃ s * φ))) (gproj₃' φ s) =
      sgn (s (q3 2 1) + s (q3 3 2) + s (q3 4 3) + s (q3 5 4) + s (q3 6 5)) • gproj₃' φ s ∧
    vact (xAt (q3 1 5) * place g₃.out (rzzz (-(pSign₃ s * φ))) * xAt (q3 7 1) *
        place g₃.out (rzzz (pSign₃ s * φ))) (gproj₃' φ s) =
      sgn (s (q3 2 4) + s (q3 3 3) + s (q3 4 2) + s (q3 5 1)) • gproj₃' φ s ∧
    vact (zAt (q3 1 5) * place g₃.out (rzzz (-(pSign₃ s * φ))) * zAt (q3 7 1) *
        place g₃.out (rzzz (pSign₃ s * φ))) (gproj₃' φ s) =
      sgn (s (q3 2 5) + s (q3 3 4) + s (q3 4 3) + s (q3 5 2) + s (q3 6 1)) • gproj₃' φ s ∧
    vact (xAt (q3 1 3) * place g₃.out (rzzz (-(pSign₃ s * φ))) * xAt (q3 7 3) *
        place g₃.out (rzzz (pSign₃ s * φ))) (gproj₃' φ s) =
      sgn (s (q3 2 2) + s (q3 2 4) + s (q3 3 1) + s (q3 3 3) + s (q3 3 5) + s (q3 4 2) +
        s (q3 4 4) + s (q3 5 3)) • gproj₃' φ s ∧
    vact (zAt (q3 1 3) * place g₃.out (rzzz (-(pSign₃ s * φ))) * zAt (q3 7 3) *
        place g₃.out (rzzz (pSign₃ s * φ))) (gproj₃' φ s) =
      sgn (s (q3 2 3) + s (q3 3 2) + s (q3 3 4) + s (q3 4 1) + s (q3 4 3) + s (q3 4 5) +
        s (q3 5 2) + s (q3 5 4) + s (q3 6 3)) • gproj₃' φ s

/-- **The three-site gadget** (SM p. 4, "comparison of Eq. (S22) with Eqs. (S3) and (S4)", by RBB03
Theorem 1): for every central angle and every outcome string, `|G'_proj⟩ ≠ 0` (MBS-9, proved), and
Scheme 1 on Fig. S1(b) realizes `U_g U_Σ` with `U_g = R_zzz^{(1,2,3)}(−P_φ̄ φ̄) U_swap^{(1,2,3)}` (qubits `1`
and `3` swapped, `2` idle) and `U_Σ` of Eq. (S23); a nonzero input gives a nonzero output. -/
def Gadget₃ : Prop :=
  ∀ (φ : ℝ) (s : sites₃ → Fin 2),
    gproj₃' φ s ≠ 0 ∧
    Realizes sites₃ g₃ (dir₃ φ) s (gate₃ φ s * byprod₃ s) ∧
    ∀ ψ : State 3, ψ ≠ 0 → gadgetOut sites₃ g₃ (dir₃ φ) s ψ ≠ 0

/-- **The adaptive angle (S24)** (SM p. 4): with
`φ̄_{1,2,3} = −(−1)^{s(2,1)+s(2,3)+s(2,5)+s(4,1)+s(4,5)+s(5,2)+s(5,4)} θ`,
`U_g U_Σ = U'_Σ R_zzz^{(1,2,3)}(θ) U_swap^{(1,2,3)}`, `U'_Σ = U_swap U_Σ U_swap`; so the pattern realizes
`R_zzz^{(1,2,3)}(θ)` up to the swap and the byproduct, for every `θ` and every outcome string. -/
def RzzzGate : Prop :=
  ∀ (θ : ℝ) (s : sites₃ → Fin 2),
    gate₃ (angle₃ θ s) s * byprod₃ s = byprodOut₃ s * rzzz θ * swap13 ∧
    Realizes sites₃ g₃ (dir₃ (angle₃ θ s)) s (byprodOut₃ s * rzzz θ * swap13)

/-! ## Rounds, counts and the Euler legs -/

/-- **The two rounds** (SM pp. 2–3): the body of each pattern is the first round and the central
qubit, and `|G'_proj⟩` is `|G_proj⟩` with the central projector `(1 + (−1)^s r⃗(φ̄)·σ⃗)/2` applied. -/
def Rounds : Prop :=
  g₂.CM = insert center₂ round1₂ ∧ center₂ ∉ round1₂ ∧
  (∀ (φ : ℝ) (s : sites₂ → Fin 2),
    gproj₂' φ s = vact (onSite center₂ (blochProj (xyDir φ) (s center₂))) (gproj₂ s)) ∧
  g₃.CM = insert center₃ round1₃ ∧ center₃ ∉ round1₃ ∧
  ∀ (φ : ℝ) (s : sites₃ → Fin 2),
    gproj₃' φ s = vact (onSite center₃ (blochProj (xyDir φ) (s center₃))) (gproj₃ s)

/-- **The counts** (SM pp. 2–3; main text p. 2): Fig. S1(a) has 12 qubits, `(2·2−1)² − (2−1) = 8` body
qubits (seven in the first round) and `10` measured qubits (body and inputs: "12(10)"); Fig. S1(b) has
29 qubits and `(2·3−1)² − (3−1) = 23` body qubits (22 in the first round). -/
def Counts : Prop :=
  sites₂.card = 12 ∧ g₂.CM.card = (2 * 2 - 1) ^ 2 - (2 - 1) ∧ round1₂.card = 7 ∧
    (g₂.CI ∪ g₂.CM).card = 10 ∧
  sites₃.card = 29 ∧ g₃.CM.card = (2 * 3 - 1) ^ 2 - (3 - 1) ∧ round1₃.card = 22

/-- **Eq. (S8)** (SM p. 2), "we use [3]" (RBB03 Procedure 2, item CLUSTERGATES): on the 5-qubit chain
(input `1`, output `5`), with qubits `2, 3, 4` measured at `ψ̄¹ = −(−1)^{s_1} α`, `ψ̄² = −(−1)^{s_2} β`,
`ψ̄³ = −(−1)^{s_1+s_3} γ` (the bases of RBB03 Eq. (28)), the chain realizes `U_Σ U_rot` with
`U_rot = R_x(γ) R_z(β) R_x(α)` (item JORDANWIGNER's `eulerMat`) and `U_Σ = Z^{s_1+s_3} X^{s_2+s_4}`,
for all Euler angles and every outcome string. -/
def EulerLeg : Prop :=
  ∀ (α β γ : ℝ) (s : chain5 → Fin 2),
    Realizes chain5 gChain (rRot α β γ s) s
      (op1 (pauliZMat ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ) *
        pauliXMat ^ ((s (chainQ 1) + s (chainQ 3) : Fin 2) : ℕ) * eulerMat α β γ))

/-! ## The statement -/

/-- **The two-site string** (SM §I.A). -/
def TwoSite : Prop :=
  FirstRound₂ ∧ Combined₂ ∧ SecondRound₂ ∧ Gadget₂ ∧ RzzGate

/-- **The three-site string** (SM §I.B). -/
def ThreeSite : Prop :=
  FirstRound₃ ∧ Combined₃ ∧ SecondRound₃ ∧ Gadget₃ ∧ RzzzGate

/-- The statement of item `ZZPATTERN` (block `zzpattern`). -/
def Statement : Prop :=
  TwoSite ∧ ThreeSite ∧ Rounds ∧ Counts ∧ EulerLeg

end

end QCertBench.ZZPATTERN
