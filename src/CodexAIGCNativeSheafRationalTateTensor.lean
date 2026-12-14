import CodexAIGCNativeModuleSheafResolutions
import CodexAIGCRationalTateTensorFunctor
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Topology.Category.TopCat.Opens

/-! Prepared: literal rational Tate tensor on native module-valued sheaves.
The sheaf property and basis are derived from the actual rational rank-one lattice,
without sheaf cohomology, RΓ, finiteness, or torsion-freeness assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafRationalTate
open CategoryTheory CategoryTheory.Functor TopologicalSpace
variable (R : Type) [Field R] [Algebra ℚ R] (X : TopCat) (k : ℤ)

abbrev SheafCategory := Sheaf (Opens.grothendieckTopology X) (ModuleCat R)

def presheafBasisIso (P : (Opens X)ᵒᵖ ⥤ ModuleCat R) :
    P ⋙ RationalTateTensor.moduleFunctor R k ≅ P :=
  isoWhiskerLeft P (RationalTateTensor.basisNatIso R k) ≪≫ Functor.rightUnitor P

instance hasSheafCompose :
    (Opens.grothendieckTopology X).HasSheafCompose (RationalTateTensor.moduleFunctor R k) where
  isSheaf P hP := (Presheaf.isSheaf_of_iso_iff (presheafBasisIso R X k P)).mpr hP

def sheafFunctor : SheafCategory R X ⥤ SheafCategory R X :=
  sheafCompose (Opens.grothendieckTopology X) (RationalTateTensor.moduleFunctor R k)

def sheafBasisIso (S : SheafCategory R X) : (sheafFunctor R X k).obj S ≅ S :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat R)).preimageIso
    (presheafBasisIso R X k S.obj)

def sheafBasisNatIso : sheafFunctor R X k ≅ 𝟭 (SheafCategory R X) :=
  NatIso.ofComponents (sheafBasisIso R X k) (by
    intro S T f
    apply (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat R)).map_injective
    apply NatTrans.ext
    funext U
    exact (RationalTateTensor.basisNatIso R k).hom.naturality (f.hom.app U))

instance sheafFunctor_additive : (sheafFunctor R X k).Additive where
  map_add := by
    intro S T f g
    apply (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat R)).map_injective
    apply NatTrans.ext
    funext U
    exact (RationalTateTensor.moduleFunctor R k).map_add (f := f.hom.app U) (g := g.hom.app U)

def complexFunctor : CochainComplex (SheafCategory R X) ℤ ⥤
    CochainComplex (SheafCategory R X) ℤ :=
  (sheafFunctor R X k).mapHomologicalComplex (ComplexShape.up ℤ)

def basisComplexIso (C : CochainComplex (SheafCategory R X) ℤ) :
    (complexFunctor R X k).obj C ≅ C :=
  (NatIso.mapHomologicalComplex (sheafBasisNatIso R X k) (ComplexShape.up ℤ)).app C

end CodexAIGC.MixedHodge.NativeSheafRationalTate