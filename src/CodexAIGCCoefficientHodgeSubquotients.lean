import CodexAIGCCoefficientHodgeCategories
import CodexAIGCCoefficientSubquotientHelpers
import CodexAIGCRealHodgeEvaluationCoevaluation
import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CoefficientHodgeMorphism
open Coefficient
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ]
  [IsNoetherianRing R]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  {H : CoefficientHodgeStructure R V} {G : CoefficientHodgeStructure R U}

def kernel (f : CoefficientHodgeMorphism H G) : CoefficientHodgeStructure R (LinearMap.ker f.linear) where
  realHodge := f.realify.kernel.transport (kernelBaseChangeEquiv f.linear).symm

def kernelInclusion (f : CoefficientHodgeMorphism H G) : CoefficientHodgeMorphism f.kernel H where
  linear := (LinearMap.ker f.linear).subtype
  preserves := by
    let g := f.realify.kernelInclusion.comp
      (RealHodgeMorphism.transportInv f.realify.kernel (kernelBaseChangeEquiv f.linear).symm)
    have he : g.linear=(LinearMap.ker f.linear).subtype.baseChange ℝ := by
      apply LinearMap.ext
      intro x
      exact kernelBaseChangeEquiv_val f.linear x
    simpa only [kernel,he] using g.preserves

def image (f : CoefficientHodgeMorphism H G) : CoefficientHodgeStructure R (LinearMap.range f.linear) where
  realHodge := f.realify.image.transport (imageBaseChangeEquiv f.linear).symm

def imageInclusion (f : CoefficientHodgeMorphism H G) : CoefficientHodgeMorphism f.image G where
  linear := (LinearMap.range f.linear).subtype
  preserves := by
    let g := f.realify.imageInclusion.comp
      (RealHodgeMorphism.transportInv f.realify.image (imageBaseChangeEquiv f.linear).symm)
    have he : g.linear=(LinearMap.range f.linear).subtype.baseChange ℝ := by
      apply LinearMap.ext
      intro x
      exact imageBaseChangeEquiv_val f.linear x
    simpa only [image,he] using g.preserves

def cokernel (f : CoefficientHodgeMorphism H G) :
    CoefficientHodgeStructure R (U ⧸ LinearMap.range f.linear) where
  realHodge := f.realify.cokernel.transport (cokernelBaseChangeEquiv f.linear).symm

def cokernelProjection (f : CoefficientHodgeMorphism H G) : CoefficientHodgeMorphism G f.cokernel where
  linear := (LinearMap.range f.linear).mkQ
  preserves := by
    let g := (RealHodgeMorphism.transportMap f.realify.cokernel
      (cokernelBaseChangeEquiv f.linear).symm).comp f.realify.cokernelProjection
    have he : g.linear=(LinearMap.range f.linear).mkQ.baseChange ℝ := by
      ext v
      apply (cokernelBaseChangeEquiv f.linear).injective
      simp [g,RealHodgeMorphism.comp,RealHodgeMorphism.transportMap,
        RealHodgeMorphism.cokernelProjection]
      exact (cokernelBaseChangeEquiv f.linear).apply_symm_apply _
    simpa only [cokernel,he] using g.preserves
end CodexAIGC.MixedHodge.CoefficientHodgeMorphism