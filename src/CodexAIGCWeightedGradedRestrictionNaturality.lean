import CodexAIGCBoundedWeightedGradedRestriction
import Mathlib.CategoryTheory.Whiskering

/-! Prepared, unverified: the actual quotient/restriction dictionary is a
natural isomorphism on bounded weighted complexes. Every square is proved
on genuine numerator quotient classes, without filtration assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S]

def restrictedGradedBoundedIso (f : K →+* S) (C : BoundedWeightedCochain S) (a : ℤ) :
    (restrict f C).graded a ≅ (restrictBoundedCochain f).obj (C.graded a) where
  hom := (restrictedGradedComplexIso f C a).hom
  inv := (restrictedGradedComplexIso f C a).inv
  hom_inv_id := (restrictedGradedComplexIso f C a).hom_inv_id
  inv_hom_id := (restrictedGradedComplexIso f C a).inv_hom_id

theorem restrictedGradedBoundedIso_naturality (f : K →+* S)
    {C D : BoundedWeightedCochain S} (g : C ⟶ D) (a : ℤ) :
    ((restrictFunctor f).map g).weightGradedMap a ≫ (restrictedGradedBoundedIso f D a).hom =
      (restrictedGradedBoundedIso f C a).hom ≫
        (restrictBoundedCochain f).map (g.weightGradedMap a) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (((restrict f C).weighted.weight i).gradedDenominator a).mkQ_surjective x
  change gradedClass ((D.weighted.weight i).step a) ((D.weighted.weight i).step (a-1))
      ⟨(g.chainMap.f i).hom v.val,_⟩ =
    gradedClass ((D.weighted.weight i).step a) ((D.weighted.weight i).step (a-1))
      ⟨(g.chainMap.f i).hom v.val,_⟩
  rfl

def restrictedGradedNatIso (f : K →+* S) (a : ℤ) :
    restrictFunctor f ⋙ gradedFunctor (K:=K) a ≅
      gradedFunctor (K:=S) a ⋙ restrictBoundedCochain f :=
  NatIso.ofComponents (fun C => restrictedGradedBoundedIso f C a)
    (by intro C D g; exact restrictedGradedBoundedIso_naturality f g a)

end CodexAIGC.MixedHodge.BoundedWeightedCochain