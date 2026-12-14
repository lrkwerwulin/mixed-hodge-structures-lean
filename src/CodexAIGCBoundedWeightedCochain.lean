import Mathlib.Algebra.Category.ModuleCat.Abelian
import CodexAIGCWeightedComplex
import CodexAIGCBoundedCochainComparisons

/-! Actual bounded weighted complexes and their true associated quotients.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
namespace WeightedCochainComplex.Map
variable {K : Type} [Field K] {C D E : WeightedCochainComplex K}

def gradedLinear (f : Map C D) (a i : ℤ) :
    (C.weight i).Graded a →ₗ[K] (D.weight i).Graded a :=
  gradedMap ((C.weight i).step a) ((C.weight i).step (a-1))
    ((D.weight i).step a) ((D.weight i).step (a-1)) (f.chainMap.f i).hom
    (fun x hx => f.weight_preserves i a ⟨x,hx,rfl⟩)
    (fun x hx => f.weight_preserves i (a-1) ⟨x,hx,rfl⟩)

def weightGradedMap (f : Map C D) (a : ℤ) : C.weightGraded a ⟶ D.weightGraded a where
  f i := ModuleCat.ofHom (f.gradedLinear a i)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator a).mkQ_surjective x
    change gradedClass ((D.weight j).step a) ((D.weight j).step (a-1))
      ⟨(D.complex.d i j).hom ((f.chainMap.f i).hom v.val),_⟩ =
      gradedClass ((D.weight j).step a) ((D.weight j).step (a-1))
      ⟨(f.chainMap.f j).hom ((C.complex.d i j).hom v.val),_⟩
    congr 1
    apply Subtype.ext
    exact congrArg (fun t : C.complex.X i ⟶ D.complex.X j => t.hom v.val)
      (f.chainMap.comm i j)

@[simp] theorem weightGradedMap_id (C : WeightedCochainComplex K) (a : ℤ) :
    (id C).weightGradedMap a = 𝟙 (C.weightGraded a) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator a).mkQ_surjective x
  rfl

@[simp] theorem weightGradedMap_comp (f : Map C D) (g : Map D E) (a : ℤ) :
    (comp g f).weightGradedMap a = f.weightGradedMap a ≫ g.weightGradedMap a := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator a).mkQ_surjective x
  rfl
end WeightedCochainComplex.Map

structure BoundedWeightedCochain (K : Type) [Field K] where
  weighted : WeightedCochainComplex K
  boundedBelow : ∃ N, weighted.complex.IsStrictlyGE N
namespace BoundedWeightedCochain
variable {K : Type} [Field K]
instance : Category (BoundedWeightedCochain K) where
  Hom C D := WeightedCochainComplex.Map C.weighted D.weighted
  id C := WeightedCochainComplex.Map.id C.weighted
  comp f g := WeightedCochainComplex.Map.comp g f
  id_comp f := by apply WeightedCochainComplex.Map.ext; simp [WeightedCochainComplex.Map.comp,WeightedCochainComplex.Map.id]
  comp_id f := by apply WeightedCochainComplex.Map.ext; simp [WeightedCochainComplex.Map.comp,WeightedCochainComplex.Map.id]
  assoc f g h := by apply WeightedCochainComplex.Map.ext; simp [WeightedCochainComplex.Map.comp,Category.assoc]

def forget : BoundedWeightedCochain K ⥤ BoundedCochain (ModuleCat K) where
  obj C := { complex := C.weighted.complex, boundedBelow := C.boundedBelow }
  map f := f.chainMap
  map_id _ := rfl
  map_comp _ _ := rfl

theorem graded_isStrictlyGE (C : BoundedWeightedCochain K) (a N : ℤ)
    (hC : C.weighted.complex.IsStrictlyGE N) : (C.weighted.weightGraded a).IsStrictlyGE N := by
  letI := hC
  apply (C.weighted.weightGraded a).isStrictlyGE_iff N |>.mpr
  intro i hi
  letI : Subsingleton (C.weighted.complex.X i) :=
    ModuleCat.subsingleton_of_isZero (C.weighted.complex.isZero_of_isStrictlyGE N i hi)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ?_⟩
  obtain ⟨v,rfl⟩ := ((C.weighted.weight i).gradedDenominator a).mkQ_surjective x
  obtain ⟨w,rfl⟩ := ((C.weighted.weight i).gradedDenominator a).mkQ_surjective y
  rw [Subsingleton.elim v w]

def graded (C : BoundedWeightedCochain K) (a : ℤ) : BoundedCochain (ModuleCat K) where
  complex := C.weighted.weightGraded a
  boundedBelow := by obtain ⟨N,hN⟩ := C.boundedBelow; exact ⟨N,C.graded_isStrictlyGE a N hN⟩

def gradedFunctor (a : ℤ) : BoundedWeightedCochain K ⥤ BoundedCochain (ModuleCat K) where
  obj C := C.graded a
  map f := f.weightGradedMap a
  map_id C := WeightedCochainComplex.Map.weightGradedMap_id C.weighted a
  map_comp f g := WeightedCochainComplex.Map.weightGradedMap_comp f g a

def filteredQuasiIso : MorphismProperty (BoundedWeightedCochain K) :=
  fun _ _ f => ∀ a, QuasiIso (f.weightGradedMap a)
end BoundedWeightedCochain
end CodexAIGC.MixedHodge