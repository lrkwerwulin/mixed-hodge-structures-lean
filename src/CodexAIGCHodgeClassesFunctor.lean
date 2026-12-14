import CodexAIGCRationalHodgeClasses
import CodexAIGCHodgeLinearCategory

/-! The actual rational Hodge-class functor, and linear rather than merely
set-theoretic representability by Q(0). -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

def MixedHodgeStructure.hodgeClassesLinearEquiv (H : MixedHodgeStructure V) :
    MixedHodgeMorphism (rationalTateMixed 0) H ≃ₗ[ℚ] H.hodgeClasses where
  __ := H.hodgeClassesEquiv
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' q f := by apply Subtype.ext; rfl

def MixedHodgeStructure.homHodgeClassesLinearEquiv (H : MixedHodgeStructure V)
    (G : MixedHodgeStructure U) : MixedHodgeMorphism H G ≃ₗ[ℚ] (H.hom G).hodgeClasses where
  __ := H.homHodgeClassesEquiv G
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' q f := by apply Subtype.ext; rfl

def hodgeClassesFunctor : MixedHodgeCat.{u} ⥤ ModuleCat.{u} ℚ where
  obj H := ModuleCat.of ℚ H.hodge.hodgeClasses
  map f := ModuleCat.ofHom f.mapHodgeClasses
  map_id H := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

end CodexAIGC.MixedHodge
