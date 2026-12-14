import CodexAIGCBoundedWeightedCochain
import CodexAIGCWeightFiltration

/-! Prepared, unverified: genuine generic weight reindexing and its actual
associated-graded chain dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace WeightedCochainComplex
variable {K : Type} [Field K]

def weightReindex (C : WeightedCochainComplex K) (s : ℤ) : WeightedCochainComplex K where
  complex := C.complex
  weight i := (C.weight i).shift s
  weight_preserves i j a := C.weight_preserves i j (a+s)

def weightReindexGradedEquiv (C : WeightedCochainComplex K) (s a i : ℤ) :
    ((C.weightReindex s).weight i).Graded a ≃ₗ[K] (C.weight i).Graded (a+s) :=
  Submodule.quotEquivOfEq _ _ (by
    change ((C.weight i).step (a-1+s)).comap _ = ((C.weight i).step (a+s-1)).comap _
    congr 2
    omega)

@[simp] theorem weightReindexGradedEquiv_class (C : WeightedCochainComplex K)
    (s a i : ℤ) (x : (C.weight i).step (a+s)) :
    C.weightReindexGradedEquiv s a i (gradedClass _ _ x) = gradedClass _ _ x :=
  Submodule.quotEquivOfEq_mk _ _ _ x

def weightReindexGradedIso (C : WeightedCochainComplex K) (s a : ℤ) :
    (C.weightReindex s).weightGraded a ≅ C.weightGraded (a+s) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (C.weightReindexGradedEquiv s a i).toModuleIso) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v,rfl⟩ := (((C.weightReindex s).weight i).gradedDenominator a).mkQ_surjective x
      change C.gradedDifferential (a+s) i j (C.weightReindexGradedEquiv s a i (gradedClass _ _ v)) =
        C.weightReindexGradedEquiv s a j ((C.weightReindex s).gradedDifferential a i j (gradedClass _ _ v))
      rw [weightReindexGradedEquiv_class,gradedDifferential_class,
        gradedDifferential_class,weightReindexGradedEquiv_class]
      rfl)

namespace Map
variable {C D : WeightedCochainComplex K}
def weightReindex (f : Map C D) (s : ℤ) : Map (C.weightReindex s) (D.weightReindex s) where
  chainMap := f.chainMap
  weight_preserves i a := f.weight_preserves i (a+s)
end Map
end WeightedCochainComplex

namespace BoundedWeightedCochain
variable {K : Type} [Field K]
def weightReindex (C : BoundedWeightedCochain K) (s : ℤ) : BoundedWeightedCochain K where
  weighted := C.weighted.weightReindex s
  boundedBelow := C.boundedBelow

def weightReindexFunctor (s : ℤ) : BoundedWeightedCochain K ⥤ BoundedWeightedCochain K where
  obj C := C.weightReindex s
  map f := f.weightReindex s
  map_id C := by apply WeightedCochainComplex.Map.ext; rfl
  map_comp f g := by apply WeightedCochainComplex.Map.ext; rfl
end BoundedWeightedCochain
end CodexAIGC.MixedHodge