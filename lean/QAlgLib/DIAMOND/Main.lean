import QAlgLib.DIAMOND.Hermitian

/-!
# DIAMOND: main theorem

`statement : Statement`: the diamond norm and the diamond distance of the block `diamond`, after
Watrous (`TQI`) §3.3, with the forms of Campbell (`Cam18`) App. A and Kimmel et al. (`KLLR17`) (6).
The claims `Maximum`, `UnitSphere` and `Reference` are proved in `QAlgLib.DIAMOND.Reference`;
`ChannelNorm`, `Submultiplicative`, `ChannelComposition`, `Subadditive` and `OutputBound` in
`QAlgLib.DIAMOND.Output` (from `QAlgLib.DIAMOND.Channel`); `PureInputs`, `ChannelDifference`
and `KimmelForm` in `QAlgLib.DIAMOND.Hermitian`.
-/

namespace QAlgLib.DIAMOND

universe a b c d

/-- The statement of item `DIAMOND`. -/
theorem statement : Statement.{a, b, c, d} :=
  ⟨maximum, unitSphere, reference, pureInputs, channelDifference, kimmelForm, channelNorm,
    submultiplicative, channelComposition, subadditive, outputBound⟩

end QAlgLib.DIAMOND
