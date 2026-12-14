import CodexAIGCNestedOpenRestriction
import CodexAIGCInverseImageHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.NestedOpenCochain
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S : TopCat} {V O : Opens S} (h : V ≤ O)

def map (C : Complex R S) : inverseImageComplex R O.inclusion' C ⟶
    directImageComplex R (openInclusion h) (inverseImageComplex R V.inclusion' C) :=
  CochainComplex.ofHom (fun i => NestedOpenRestriction.map R h (C.X i)) (by
    intro i
    simpa only [inverseImageComplex,directImageComplex,CochainComplex.of_d] using
      (NestedOpenRestriction.naturality R h (C.d i (i+1))).symm)

theorem naturality {C D : Complex R S} (u : C ⟶ D) :
    inverseImageComplexMap R O.inclusion' u ≫ map R h D =
      map R h C ≫ directImageComplexMap R (openInclusion h) (inverseImageComplexMap R V.inclusion' u) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact NestedOpenRestriction.naturality R h (u.f n)

end CodexAIGC.NestedOpenCochain
