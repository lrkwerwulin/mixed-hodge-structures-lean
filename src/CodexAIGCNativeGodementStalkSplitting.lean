import CodexAIGCNativeGodementStalkRetraction
import CodexAIGCExactPostcompositionFunctor
import CodexAIGCNativeGodementQuotientFunctor

/-! Actual: the actual stalk image of the Godement
augmentation-quotient short complex splits in the actual functor category.
Its section is therefore natural in the original sheaf. The section is
constructed from the actual short exact sequence and adjunction retraction,
not included as an output hypothesis. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
open ExactFunctorFiltrations
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance godementStalkFunctor_preservesFiniteLimits (x : X) :
    PreservesFiniteLimits (godementStalkFunctor R X x) := by
  unfold godementStalkFunctor
  infer_instance

instance godementStalkFunctor_additive (x : X) : (godementStalkFunctor R X x).Additive :=
  Functor.additive_of_preserves_binary_products _

instance godementStalkFunctor_preservesHomology (x : X) :
    (godementStalkFunctor R X x).PreservesHomology := by
  letI : (godementStalkFunctor R X x).IsLeftAdjoint :=
    (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).isLeftAdjoint
  infer_instance

def stalkAugmentationQuotientShortComplex (x : X) :
    ShortComplex (SheafCategory R X ⥤ ModuleCat.{u} R) :=
  (augmentationQuotientShortComplex R X).map
    (exactPostcompositionFunctor (SheafCategory R X) (godementStalkFunctor R X x))

theorem stalkAugmentationQuotientShortComplex_shortExact (x : X) :
    (stalkAugmentationQuotientShortComplex R X x).ShortExact := by
  let hS := augmentationQuotientShortComplex_shortExact R X
  letI := hS.mono_f
  letI := hS.epi_g
  exact hS.map (exactPostcompositionFunctor (SheafCategory R X) (godementStalkFunctor R X x))

def stalkAugmentationQuotientRetraction (x : X) :
    (stalkAugmentationQuotientShortComplex R X x).X₂ ⟶
      (stalkAugmentationQuotientShortComplex R X x).X₁ where
  app A := (stalkRetraction R X x).app A
  naturality A B f := by
    change (godementStalkFunctor R X x).map ((degreeZeroFunctor R X).map f) ≫
      (stalkRetraction R X x).app B = (stalkRetraction R X x).app A ≫
        (godementStalkFunctor R X x).map f
    exact (stalkRetraction R X x).naturality f

lemma stalkAugmentationQuotientRetraction_identity (x : X) :
    (stalkAugmentationQuotientShortComplex R X x).f ≫
      stalkAugmentationQuotientRetraction R X x = 𝟙 _ := by
  apply NatTrans.ext
  funext A
  exact stalkAugmentation_retraction R X x A

def stalkAugmentationQuotientSplitting (x : X) :
    (stalkAugmentationQuotientShortComplex R X x).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _
    (stalkAugmentationQuotientShortComplex_shortExact R X x).exact
    (stalkAugmentationQuotientRetraction R X x)
    (stalkAugmentationQuotientRetraction_identity R X x)
    (stalkAugmentationQuotientShortComplex_shortExact R X x).epi_g

end CodexAIGC.MixedHodge.NativeGodement



