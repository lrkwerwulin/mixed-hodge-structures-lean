import CodexAIGCFieldMixedHomFiltrations
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
section HomLinearNaturality
variable {V U V' U' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup V'] [Module K V'] [AddCommGroup U'] [Module K U']

def fieldHomMap (f : V' →ₗ[K] V) (g : U →ₗ[K] U') :
    (V →ₗ[K] U) →ₗ[K] (V' →ₗ[K] U') where
  toFun a := g.comp (a.comp f)
  map_add' a b := by ext x; simp
  map_smul' z a := by ext x; simp

omit [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem fieldHomMap_apply (f : V' →ₗ[K] V) (g : U →ₗ[K] U') (a : V →ₗ[K] U) :
    fieldHomMap f g a = g.comp (a.comp f) := rfl

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldHomComplexification_homMap (f : V' →ₗ[K] V) (g : U →ₗ[K] U')
    (a : Carrier (K := K) (V →ₗ[K] U)) :
    FieldHom.homComplexification ((fieldHomMap f g).baseChange ℂ a) =
      (g.baseChange ℂ).comp ((FieldHom.homComplexification a).comp (f.baseChange ℂ)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.add_comp, LinearMap.comp_add]
  | tmul z a =>
    simp only [LinearMap.baseChange_tmul, FieldHom.homComplexification_tmul, fieldHomMap_apply,
      LinearMap.baseChange_comp, LinearMap.comp_smul, LinearMap.smul_comp]

end HomLinearNaturality

namespace FieldMixedHodgeMorphism
variable {V U V' U' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
  {H : FieldMixedHodgeStructure K V} {G : FieldMixedHodgeStructure K U}
  {H' : FieldMixedHodgeStructure K V'} {G' : FieldMixedHodgeStructure K U'}

/-- Actual precomposition and postcomposition on rational Hom spaces. -/
def homMap (f : FieldMixedHodgeMorphism H' H) (g : FieldMixedHodgeMorphism G G') :
    FieldMixedHodgeMorphism (H.hom G) (H'.hom G') where
  linear := fieldHomMap f.linear g.linear
  weight_preserves := by
    intro r
    rintro a ⟨b, hb, rfl⟩
    rw [FieldMixedHodgeStructure.hom_weight_step_iff]
    intro s x hx
    exact g.weight_preserves (s+r) ⟨b (f.linear x),
      (H.hom_weight_step_iff G r b).mp hb s (f.linear x)
        (f.weight_preserves s ⟨x,hx,rfl⟩), rfl⟩
  hodge_preserves := by
    intro r
    rintro a ⟨b, hb, rfl⟩
    rw [FieldMixedHodgeStructure.hom_hodge_step_iff]
    intro s x hx
    rw [fieldHomComplexification_homMap]
    exact g.hodge_preserves (s+r) ⟨FieldHom.homComplexification b (f.linear.baseChange ℂ x),
      (H.hom_hodge_step_iff G r b).mp hb s (f.linear.baseChange ℂ x)
        (f.hodge_preserves s ⟨x,hx,rfl⟩), rfl⟩

@[simp] theorem homMap_linear (f : FieldMixedHodgeMorphism H' H) (g : FieldMixedHodgeMorphism G G') :
    (homMap f g).linear = fieldHomMap f.linear g.linear := rfl

@[simp] theorem homMap_id (H : FieldMixedHodgeStructure K V) (G : FieldMixedHodgeStructure K U) :
    homMap (id H) (id G) = id (H.hom G) := by
  apply linear_ext
  apply LinearMap.ext
  intro a
  rfl

variable {V'' U'' : Type*} [AddCommGroup V''] [Module K V''] [FiniteDimensional K V'']
  [AddCommGroup U''] [Module K U''] [FiniteDimensional K U'']
  {H'' : FieldMixedHodgeStructure K V''} {G'' : FieldMixedHodgeStructure K U''}

@[simp] theorem homMap_comp (f : FieldMixedHodgeMorphism H' H) (f' : FieldMixedHodgeMorphism H'' H')
    (g : FieldMixedHodgeMorphism G G') (g' : FieldMixedHodgeMorphism G' G'') :
    homMap (f.comp f') (g'.comp g) = (homMap f' g').comp (homMap f g) := by
  apply linear_ext
  apply LinearMap.ext
  intro a
  rfl

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge
