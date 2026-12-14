import CodexAIGCFieldHodgeCategories
import CodexAIGCFieldMixedStrictness
import CodexAIGCIsomorphisms
noncomputable section
namespace CodexAIGC.MixedHodge
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
namespace FieldMixedHodgeMorphism

variable {V V' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

/-- The rational inverse preserves both filtrations by proved strictness. -/
def inverse (f : FieldMixedHodgeMorphism H H') (hf : Function.Bijective f.linear) :
    FieldMixedHodgeMorphism H' H where
  linear := (LinearEquiv.ofBijective f.linear hf).symm.toLinearMap
  weight_preserves := by
    intro n
    exact strict_inverse_preserves (LinearEquiv.ofBijective f.linear hf)
      (H.weight.step n) (H'.weight.step n) (f.strict_weight_step n)
  hodge_preserves := by
    intro p
    let e := (LinearEquiv.ofBijective f.linear hf).baseChange K ℂ V V'
    exact strict_inverse_preserves e (H.hodge.step p) (H'.hodge.step p)
      (f.strict_hodge_step p)

@[simp] theorem inverse_comp (f : FieldMixedHodgeMorphism H H') (hf : Function.Bijective f.linear) :
    comp (f.inverse hf) f = id H := by
  apply fieldMixedHodgeMorphism_ext
  ext x
  exact (LinearEquiv.ofBijective f.linear hf).symm_apply_apply x

@[simp] theorem comp_inverse (f : FieldMixedHodgeMorphism H H') (hf : Function.Bijective f.linear) :
    comp f (f.inverse hf) = id H' := by
  apply fieldMixedHodgeMorphism_ext
  ext x
  exact (LinearEquiv.ofBijective f.linear hf).apply_symm_apply x

end FieldMixedHodgeMorphism

namespace FieldMixedHodgeCat
open CategoryTheory

def isoOfBijective {X Y : FieldMixedHodgeCat K} (f : X ⟶ Y) (hf : Function.Bijective f.linear) :
    X ≅ Y where
  hom := f
  inv := f.inverse hf
  hom_inv_id := f.inverse_comp hf
  inv_hom_id := f.comp_inverse hf

end FieldMixedHodgeCat

end CodexAIGC.MixedHodge
