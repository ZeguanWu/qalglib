import QCertBench.DIAMOND.Hermitian

/-!
# DIAMOND: main theorem

`statement : Statement`: the diamond norm and the diamond distance of the block `diamond`, after
Watrous (`TQI`) §3.3, with the forms of Campbell (`Cam18`) App. A and Kimmel et al. (`KLLR17`) (6).
The claims `Maximum`, `UnitSphere` and `Reference` are proved in `QCertBench.DIAMOND.Reference`;
`ChannelNorm`, `Submultiplicative`, `ChannelComposition`, `Subadditive` and `OutputBound` in
`QCertBench.DIAMOND.Output` (from `QCertBench.DIAMOND.Channel`); `PureInputs`, `ChannelDifference`
and `KimmelForm` in `QCertBench.DIAMOND.Hermitian`.
-/

namespace QCertBench.DIAMOND

universe a b c d

/-- The statement of item `DIAMOND`. -/
theorem statement : Statement.{a, b, c, d} :=
  ⟨maximum, unitSphere, reference, pureInputs, channelDifference, kimmelForm, channelNorm,
    submultiplicative, channelComposition, subadditive, outputBound⟩

end QCertBench.DIAMOND
