import CodexAIGCContinuousCochainAugmentation
import CodexAIGCRealModuleSheafification
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify

/-! Genuine continuous cochain presheaf complex, its degreewise native
sheafification, and the actual constant-sheaf augmentation. No resolution
or quasi-isomorphism is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R] (M : Type) [TopologicalSpace M]

 def continuousCochainPresheafComplex :
    CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ where
  X n := continuousCochainDegreePresheaf R n
  d i j :=
    { app := fun U => ((continuousOpenCochainPresheaf R M).obj U).d i j
      naturality := fun _ _ f => ((continuousOpenCochainPresheaf R M).map f).comm i j }
  shape i j hij := by
    apply NatTrans.ext
    funext U
    exact ((continuousOpenCochainPresheaf R M).obj U).shape i j hij
  d_comp_d' i j k _ _ := by
    apply NatTrans.ext
    funext U
    exact ((continuousOpenCochainPresheaf R M).obj U).d_comp_d i j k

 def continuousConstantPresheafCochainAugmentation :
    (CochainComplex.single₀ (TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M))).obj
      ((Functor.const (Opens M)ᵒᵖ).obj (ModuleCat.of R R)) ⟶
        continuousCochainPresheafComplex R M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨continuousConstantPresheafAugmentation R,continuousConstantPresheafAugmentation_closed R⟩

local instance continuousSheafModuleForget₂_filteredColimits :
    PreservesFilteredColimitsOfSize.{0,0} (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := fun {F} =>
        preservesColimit_of_preserves_colimit_cocone
          (ModuleCat.FilteredColimits.colimitCoconeIsColimit F)
          (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit
            (F ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})) }
local instance continuousSheafModuleForget_filteredColimits :
    PreservesFilteredColimitsOfSize.{0,0} (forget (ModuleCat.{0} R)) :=
  Limits.comp_preservesFilteredColimits
    (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) (forget AddCommGrpCat.{0})
local instance continuousCoefficients_hasSheafify :
    HasSheafify (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} R) := inferInstance

 def continuousCochainSheafComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of M)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat R)).mapHomologicalComplex
    (.up ℕ)).obj (continuousCochainPresheafComplex R M)

 def continuousConstantSheafAugmentationZero :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat R)).obj
      (ModuleCat.of R R) ⟶ (continuousCochainSheafComplex R M).X 0 :=
  (presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat R)).map
    (continuousConstantPresheafAugmentation R)

lemma continuousConstantSheafAugmentationZero_closed :
    continuousConstantSheafAugmentationZero R M ≫ (continuousCochainSheafComplex R M).d 0 1 = 0 := by
  change (presheafToSheaf _ (ModuleCat R)).map _ ≫ (presheafToSheaf _ (ModuleCat R)).map _ = _
  rw [←Functor.map_comp]
  change (presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat R)).map
    (continuousConstantPresheafAugmentation R ≫ continuousCochainPresheafDifferential R 0) = 0
  rw [continuousConstantPresheafAugmentation_closed,Functor.map_zero]

 def continuousConstantSheafAugmentation :
    (CochainComplex.single₀ (TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of M))).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat R)).obj
        (ModuleCat.of R R)) ⟶ continuousCochainSheafComplex R M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨continuousConstantSheafAugmentationZero R M,continuousConstantSheafAugmentationZero_closed R M⟩
end CodexAIGC.MixedHodge.ContinuousSingular
