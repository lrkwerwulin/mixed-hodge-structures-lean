import CodexAIGCGenericCohomologyMaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory
variable {K : Type} [Field K] (C : WeightedCochainComplex K)

def weightRestrictedDifferential (a i j : ℤ) :
    (C.weight i).step a →ₗ[K] (C.weight j).step a :=
  ((C.complex.d i j).hom.comp ((C.weight i).step a).subtype).codRestrict
    ((C.weight j).step a) (fun x => C.weight_preserves i j a ⟨x.val,x.property,rfl⟩)

def weightSubcomplex (a : ℤ) : CochainComplex (ModuleCat K) ℤ where
  X i := ModuleCat.of K ((C.weight i).step a)
  d i j := ModuleCat.ofHom (C.weightRestrictedDifferential a i j)
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (C.complex.d i j).hom x.val = 0
    rw [C.complex.shape i j hij]
    rfl
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f.hom x.val) (C.complex.d_comp_d i j k)

def weightRestrictedComplex (a : ℤ) : WeightedCochainComplex K where
  complex := C.weightSubcomplex a
  weight i := (C.weight i).restrict ((C.weight i).step a)
  weight_preserves := by
    intro i j b
    rintro y ⟨x,hx,rfl⟩
    exact C.weight_preserves i j b ⟨x.val,hx,rfl⟩

def weightInclusion (a : ℤ) : Map (C.weightRestrictedComplex a) C where
  chainMap := {
    f i := ModuleCat.ofHom ((C.weight i).step a).subtype
    comm' i j hij := rfl }
  weight_preserves := by
    intro i b
    rintro y ⟨x,hx,rfl⟩
    exact hx

theorem cohomologyWeight_eq_range_inclusion (a n : ℤ) :
    (C.cohomologyWeight n).step a = LinearMap.range ((C.weightInclusion a).cohomologyLinear n) := by
  let f := C.weightInclusion a
  have h := f.cohomologyLinear_projection n
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    let z : (C.weightRestrictedComplex a).cochainCycles n :=
      ⟨⟨x.val,hx⟩,by
        apply Subtype.ext
        exact x.property⟩
    refine ⟨(C.weightRestrictedComplex a).cohomologyProjection n z,?_⟩
    exact LinearMap.congr_fun h z
  · rintro y ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := (C.weightRestrictedComplex a).cohomologyProjection_surjective n x
    refine ⟨f.cochainCyclesLinear n z,?_,?_⟩
    · exact z.val.property
    · exact (LinearMap.congr_fun h z).symm

end CodexAIGC.MixedHodge.WeightedCochainComplex