import CodexAIGCNativeSheafIntegerTateTensor
import Mathlib.Algebra.Homology.CochainComplexPlus

/-! Prepared and unverified: literal integral Tate tensor preserves bounded
below native sheaf complexes by its genuine rank-one basis isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafIntegerTate
open CategoryTheory
variable (R : Type) [CommRing R] (X : TopCat) (k : ℤ)

def boundedComplexFunctor : CochainComplex.Plus (SheafCategory R X) ⥤
    CochainComplex.Plus (SheafCategory R X) where
  obj C := ⟨(complexFunctor R X k).obj C.obj, by
    obtain ⟨n, hn⟩ := C.property
    letI := hn
    exact ⟨n, CochainComplex.isStrictlyGE_of_iso (basisComplexIso R X k C.obj).symm n⟩⟩
  map f := ObjectProperty.homMk ((complexFunctor R X k).map f.hom)
  map_id C := by apply ObjectProperty.hom_ext; exact (complexFunctor R X k).map_id C.obj
  map_comp f g := by apply ObjectProperty.hom_ext; exact (complexFunctor R X k).map_comp f.hom g.hom

def boundedBasisIso (C : CochainComplex.Plus (SheafCategory R X)) :
    (boundedComplexFunctor R X k).obj C ≅ C where
  hom := ObjectProperty.homMk (basisComplexIso R X k C.obj).hom
  inv := ObjectProperty.homMk (basisComplexIso R X k C.obj).inv
  hom_inv_id := by apply ObjectProperty.hom_ext; exact (basisComplexIso R X k C.obj).hom_inv_id
  inv_hom_id := by apply ObjectProperty.hom_ext; exact (basisComplexIso R X k C.obj).inv_hom_id

def boundedBasisNatIso : boundedComplexFunctor R X k ≅
    𝟭 (CochainComplex.Plus (SheafCategory R X)) :=
  NatIso.ofComponents (boundedBasisIso R X k) (by
    intro C D f
    apply ObjectProperty.hom_ext
    exact (NatIso.mapHomologicalComplex (sheafBasisNatIso R X k)
      (ComplexShape.up ℤ)).hom.naturality f.hom)

end CodexAIGC.MixedHodge.NativeSheafIntegerTate