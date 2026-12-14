import CodexAIGCNativeGeneralSheafHodgeComplex
import CodexAIGCComparisonDiagramCoherence
import CodexAIGCComparisonNaturality
import CodexAIGCNativeSheafPlusCoefficientAdjunction

/-! Actual: literal Definition 2.32(3) sheaf morphisms.
The displayed source does not explicitly impose F preservation on hC.
Consequently this raw category has canonical module-valued Hn, and no
claim that every raw arrow induces a Hodge morphism. Its objects retain
the existing real-Noetherian-subring scope, including original-R finiteness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients
namespace NativeGeneralSheafHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {X : TopCat} {m : ℤ}

structure Hom (H G : NativeGeneralSheafHodgeComplex R X m) where
  source : H.source ⟶ G.source
  native : H.native.source ⟶ G.native.source
  comparison : PseudoMorphism.Hom H.comparison G.comparison
  comparison_source : comparison.source = source
  comparison_target : comparison.target =
    (restrictPlusFunctor X (algebraMap R ℂ)).map native

namespace Hom
variable {H G J : NativeGeneralSheafHodgeComplex R X m}
def id (H : NativeGeneralSheafHodgeComplex R X m) : Hom H H where
  source := 𝟙 _
  native := 𝟙 _
  comparison := PseudoMorphism.Hom.id H.comparison
  comparison_source := rfl
  comparison_target := by
    change 𝟙 _ = (restrictPlusFunctor X (algebraMap R ℂ)).map (𝟙 H.native.source)
    exact (CategoryTheory.Functor.map_id _ _).symm

def comp (f : Hom H G) (g : Hom G J) : Hom H J where
  source := f.source ≫ g.source
  native := f.native ≫ g.native
  comparison := f.comparison.comp g.comparison
  comparison_source := by
    simp only [PseudoMorphism.Hom.comp_source, f.comparison_source, g.comparison_source]
  comparison_target := by
    simp only [PseudoMorphism.Hom.comp_target, f.comparison_target, g.comparison_target]
    exact (CategoryTheory.Functor.map_comp _ _ _).symm

@[ext] theorem ext {f g : Hom H G} (hs : f.source = g.source)
    (hn : f.native = g.native) (hc : f.comparison = g.comparison) : f = g := by
  cases f; cases g; cases hs; cases hn; cases hc; rfl

def cohomologyMap (f : Hom H G) (n : ℤ) :=
  (hypercohomologyComparisonFunctor X R n).map f.source

lemma realizedComparison_square (f : Hom H G) (n : ℤ) :
    (hypercohomologyComparisonFunctor X R n).map f.source ≫
        G.comparison.realize (hypercohomologyComparisonFunctor X R n)
          (hypercohomologyComparisonFunctor_inverts X R n) =
      H.comparison.realize (hypercohomologyComparisonFunctor X R n)
        (hypercohomologyComparisonFunctor_inverts X R n) ≫
      (hypercohomologyComparisonFunctor X R n).map
        ((restrictPlusFunctor X (algebraMap R ℂ)).map f.native) := by
  simpa only [f.comparison_source, f.comparison_target] using
    f.comparison.realize_square (hypercohomologyComparisonFunctor X R n)
      (hypercohomologyComparisonFunctor_inverts X R n)
end Hom

instance : Category (NativeGeneralSheafHodgeComplex R X m) where
  Hom := Hom
  id := Hom.id
  comp f g := f.comp g
  id_comp f := by
    apply Hom.ext
    · simpa only [Hom.comp, Hom.id] using Category.id_comp f.source
    · simpa only [Hom.comp, Hom.id] using Category.id_comp f.native
    · exact PseudoMorphism.Hom.id_comp f.comparison
  comp_id f := by
    apply Hom.ext
    · simpa only [Hom.comp, Hom.id] using Category.comp_id f.source
    · simpa only [Hom.comp, Hom.id] using Category.comp_id f.native
    · exact PseudoMorphism.Hom.comp_id f.comparison
  assoc f g h := by
    apply Hom.ext
    · exact Category.assoc f.source g.source h.source
    · exact Category.assoc f.native g.native h.native
    · exact PseudoMorphism.Hom.comp_assoc f.comparison g.comparison h.comparison

def sourceFunctor : NativeGeneralSheafHodgeComplex R X m ⥤
    CochainComplex.Plus (ModuleSheaf R X) where
  obj H := H.source
  map f := f.source
  map_id H := by change (Hom.id H).source = _; rfl
  map_comp _ _ := rfl

def nativeFunctor : NativeGeneralSheafHodgeComplex R X m ⥤
    CochainComplex.Plus (ModuleSheaf ℂ X) where
  obj H := H.native.source
  map f := f.native
  map_id H := by change (Hom.id H).native = _; rfl
  map_comp _ _ := rfl

def cohomologyFunctor (n : ℤ) : NativeGeneralSheafHodgeComplex R X m ⥤ ModuleCat R :=
  sourceFunctor ⋙ hypercohomologyComparisonFunctor X R n
end NativeGeneralSheafHodgeComplex
end CodexAIGC.MixedHodge
