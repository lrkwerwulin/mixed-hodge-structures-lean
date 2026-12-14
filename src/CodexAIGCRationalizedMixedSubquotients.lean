import CodexAIGCRationalizedMixedCategories
import CodexAIGCFieldMixedTransport
import CodexAIGCCoefficientSubquotientHelpers
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
instance rationalizedFieldFaithful (R : Subring ℝ) (K : Type*) [Field K]
    [Algebra R K] [Algebra K ℝ] [IsScalarTower R K ℝ] : FaithfulSMul R K := by
  apply (faithfulSMul_iff_algebraMap_injective R K).mpr
  intro a b h
  apply FaithfulSMul.algebraMap_injective R ℝ
  simpa only [IsScalarTower.algebraMap_apply R K ℝ] using congrArg (algebraMap K ℝ) h
end CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism
open Coefficient
variable {R : Subring ℝ} [IsNoetherianRing R]
  {K : Type*} [Field K] [Algebra R K] [Algebra K ℝ]
  [IsScalarTower R K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [IsScalarTower R K ℂ] {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {V U : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : RationalizedCoefficientMixedHodgeStructure R K e V}
  {G : RationalizedCoefficientMixedHodgeStructure R K e U}
def ofFieldMap (l : V →ₗ[R] U) (g : FieldMixedHodgeMorphism H.fieldHodge G.fieldHodge)
    (hg : g.linear=l.baseChange K) : RationalizedCoefficientMixedHodgeMorphism H G where
  linear := l
  weight_preserves := by
    simpa only [RationalizedCoefficientMixedHodgeStructure.weight,hg] using g.weight_preserves
  hodge_preserves := by simpa only [hg] using g.hodge_preserves
def kernel (f : RationalizedCoefficientMixedHodgeMorphism H G) : RationalizedCoefficientMixedHodgeStructure R K e (LinearMap.ker f.linear) where
  fieldHodge := f.fieldMorphism.kernel.transport (kernelBaseChangeEquiv (K:=K) f.linear)

def kernelInclusion (f : RationalizedCoefficientMixedHodgeMorphism H G) : RationalizedCoefficientMixedHodgeMorphism f.kernel H := by
    let g := f.fieldMorphism.kernelInclusion.comp
      (FieldMixedHodgeStructure.transportMap f.fieldMorphism.kernel (kernelBaseChangeEquiv (K:=K) f.linear))
    have he : g.linear=(LinearMap.ker f.linear).subtype.baseChange K := by
      apply LinearMap.ext
      intro x
      exact kernelBaseChangeEquiv_val f.linear x
    exact ofFieldMap (LinearMap.ker f.linear).subtype g he

def image (f : RationalizedCoefficientMixedHodgeMorphism H G) : RationalizedCoefficientMixedHodgeStructure R K e (LinearMap.range f.linear) where
  fieldHodge := f.fieldMorphism.image.transport (imageBaseChangeEquiv (K:=K) f.linear)

def imageInclusion (f : RationalizedCoefficientMixedHodgeMorphism H G) : RationalizedCoefficientMixedHodgeMorphism f.image G := by
    let g := f.fieldMorphism.imageInclusion.comp
      (FieldMixedHodgeStructure.transportMap f.fieldMorphism.image (imageBaseChangeEquiv (K:=K) f.linear))
    have he : g.linear=(LinearMap.range f.linear).subtype.baseChange K := by
      apply LinearMap.ext
      intro x
      exact imageBaseChangeEquiv_val f.linear x
    exact ofFieldMap (LinearMap.range f.linear).subtype g he

def cokernel (f : RationalizedCoefficientMixedHodgeMorphism H G) :
    RationalizedCoefficientMixedHodgeStructure R K e (U ⧸ LinearMap.range f.linear) where
  fieldHodge := f.fieldMorphism.cokernel.transport (cokernelBaseChangeEquiv (K:=K) f.linear)

def cokernelProjection (f : RationalizedCoefficientMixedHodgeMorphism H G) : RationalizedCoefficientMixedHodgeMorphism G f.cokernel := by
    let g := (FieldMixedHodgeStructure.transportInv f.fieldMorphism.cokernel
      (cokernelBaseChangeEquiv (K:=K) f.linear)).comp f.fieldMorphism.cokernelProjection
    have he : g.linear=(LinearMap.range f.linear).mkQ.baseChange K := by
      ext v
      apply (cokernelBaseChangeEquiv (K:=K) f.linear).injective
      simp [g,FieldMixedHodgeMorphism.comp,FieldMixedHodgeStructure.transportInv,
        FieldMixedHodgeMorphism.cokernelProjection]
      exact (cokernelBaseChangeEquiv (K:=K) f.linear).apply_symm_apply _
    exact ofFieldMap (LinearMap.range f.linear).mkQ g he
end CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeMorphism