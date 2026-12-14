import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import CodexAIGCNativeGodementAugmentationMono
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The actual cokernel of the native Godement augmentation
is a genuine quotient functor. Its canonical sequence is short exact in
the functor category and after evaluation at every module sheaf. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def quotientFunctor : SheafCategory R X ⥤ SheafCategory R X :=
  cokernel (augmentation R X)

def quotientProjection : degreeZeroFunctor R X ⟶ quotientFunctor R X :=
  cokernel.π (augmentation R X)

instance quotientProjection_app_epi (A : SheafCategory R X) :
    Epi ((quotientProjection R X).app A) := by
  letI : Epi (quotientProjection R X) := by
    unfold quotientProjection
    infer_instance
  exact (NatTrans.epi_iff_epi_app _).mp inferInstance A
def augmentationQuotientShortComplex :
    ShortComplex (SheafCategory R X ⥤ SheafCategory R X) :=
  ShortComplex.mk (augmentation R X) (quotientProjection R X)
    (cokernel.condition (augmentation R X))

theorem augmentationQuotientShortComplex_shortExact :
    (augmentationQuotientShortComplex R X).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _
    (cokernelIsCokernel (augmentation R X))
  mono_f := augmentation_mono R X
  epi_g := by
    change Epi (cokernel.π (augmentation R X))
    infer_instance

def augmentationQuotientEvaluatedShortComplex (A : SheafCategory R X) :
    ShortComplex (SheafCategory R X) :=
  (augmentationQuotientShortComplex R X).map
    ((evaluation (SheafCategory R X) (SheafCategory R X)).obj A)

theorem augmentationQuotientEvaluatedShortComplex_shortExact
    (A : SheafCategory R X) :
    (augmentationQuotientEvaluatedShortComplex R X A).ShortExact := by
  letI : Mono (augmentationQuotientShortComplex R X).f := by
    change Mono (augmentation R X)
    infer_instance
  letI : Epi (augmentationQuotientShortComplex R X).g := by
    change Epi (cokernel.π (augmentation R X))
    infer_instance
  exact (augmentationQuotientShortComplex_shortExact R X).map
    ((evaluation (SheafCategory R X) (SheafCategory R X)).obj A)

end CodexAIGC.MixedHodge.NativeGodement
