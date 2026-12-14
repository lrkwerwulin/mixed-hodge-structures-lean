import CodexAIGCPetersSteenbrinkCh02RealSubringHodgeComplex
import CodexAIGCGeneralHodgeComplexMorphisms
import CodexAIGCNativeSheafFilteredMorphismData

/-! Definition 2.32(3) literally specifies the two coefficient maps
and the comparison-pseudomorphism square. It does not explicitly impose
F preservation. Keep that literal data separate from the filtered
refinement used by Hodge-valued cohomology. These definitions also cover
the existing pure-complex extension to all Noetherian real subrings. -/
noncomputable section
set_option autoImplicit false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData

variable {R : Subring ℝ} [IsNoetherianRing R] {w : ℤ} {X : TopCat}

namespace RealSubringHodgeComplex

structure RawHom (H G : RealSubringHodgeComplex R w) where
  source : H.source ⟶ G.source
  native : H.native.toBounded ⟶ G.native.toBounded
  comparison : PseudoMorphism.Hom H.comparison G.comparison
  comparison_source : comparison.source = source
  comparison_target : comparison.target =
    (restrictBoundedCochain (algebraMap R ℂ)).map native

/-- The filtered refinement retains the same comparison square and
requires the actual complex map to preserve F in every degree. -/
structure FilteredHom (H G : RealSubringHodgeComplex R w) extends RawHom H G where
  filtered : NativeFilteredCochain.Hom H.native G.native
  native_eq : filtered.toBounded = toRawHom.native

end RealSubringHodgeComplex

namespace RealSubringSheafHodgeComplex

structure RawHom (H G : RealSubringSheafHodgeComplex R X w) where
  source : H.source ⟶ G.source
  native : H.native.source ⟶ G.native.source
  comparison : PseudoMorphism.Hom H.comparison G.comparison
  comparison_source : comparison.source = source
  comparison_target : comparison.target =
    (restrictPlusFunctor X (algebraMap R ℂ)).map native

/-- The actual maps on every F-subcomplex commute with their monic
inclusions and induce exactly the native map of the literal triple. -/
structure FilteredHom (H G : RealSubringSheafHodgeComplex R X w) extends RawHom H G where
  filtered : SingleFilteredMap H.native G.native
  native_eq : filtered.chainMap = toRawHom.native

end RealSubringSheafHodgeComplex
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
