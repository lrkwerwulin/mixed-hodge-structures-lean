import CodexAIGCNativeSheafFilteredComplexData

/-! Prepared: actual weighted sheaf-complex arrows, retaining all layer
maps. Their equality follows from monomorphic layer inclusions; their grades
are actual cokernel maps, rather than assumed comparison operations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits
variable {R : Type} [CommRing R] {X : TopCat}

structure WeightedMap (C D : BoundedFiltered R X) where
  chainMap : C.complex ⟶ D.complex
  weightMap : ∀ a : ℤ, (C.weight.step a : Complex R X) ⟶ (D.weight.step a : Complex R X)
  comm : ∀ a, weightMap a ≫ (D.weight.step a).arrow = (C.weight.step a).arrow ≫ chainMap

namespace WeightedMap
variable {C D E : BoundedFiltered R X}

theorem ext {f g : WeightedMap C D} (h : f.chainMap=g.chainMap) : f=g := by
  have hw : f.weightMap=g.weightMap := by
    funext a
    apply (cancel_mono (D.weight.step a).arrow).mp
    rw [f.comm,g.comm,h]
  cases f
  cases g
  cases h
  cases hw
  rfl

def id (C : BoundedFiltered R X) : WeightedMap C C where
  chainMap := 𝟙 _
  weightMap _ := 𝟙 _
  comm _ := by simp

def comp (g : WeightedMap D E) (f : WeightedMap C D) : WeightedMap C E where
  chainMap := f.chainMap ≫ g.chainMap
  weightMap a := f.weightMap a ≫ g.weightMap a
  comm a := by rw [Category.assoc,g.comm,← Category.assoc,f.comm,Category.assoc]

theorem gradedInclusion_square (f : WeightedMap C D) (a : ℤ) :
    C.weight.gradedInclusion a ≫ f.weightMap a =
      f.weightMap (a-1) ≫ D.weight.gradedInclusion a := by
  apply (cancel_mono (D.weight.step a).arrow).mp
  simp only [Increasing.gradedInclusion,Category.assoc,f.comm,Subobject.ofLE_arrow,
    Subobject.ofLE_arrow_assoc]

def gradedMap (f : WeightedMap C D) (a : ℤ) : C.weight.graded a ⟶ D.weight.graded a :=
  cokernel.map (C.weight.gradedInclusion a) (D.weight.gradedInclusion a)
    (f.weightMap (a-1)) (f.weightMap a) (f.gradedInclusion_square a)

end WeightedMap

instance : Category (BoundedFiltered R X) where
  Hom := WeightedMap
  id := WeightedMap.id
  comp f g := WeightedMap.comp g f
  id_comp f := by apply WeightedMap.ext; exact Category.id_comp _
  comp_id f := by apply WeightedMap.ext; exact Category.comp_id _
  assoc f g h := by apply WeightedMap.ext; exact Category.assoc _ _ _

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData