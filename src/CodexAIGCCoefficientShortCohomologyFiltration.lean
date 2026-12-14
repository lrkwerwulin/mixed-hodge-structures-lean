import CodexAIGCCoefficientSubquotientHodgeFiltrations
import CodexAIGCShortComplexScalarSubspace

/-! Prepared and unverified: actual coefficient Hodge cohomology maps to
the native complex short-complex homology with exactly its induced F.
Original finite coefficient modules and torsion are retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientHodgeMorphism
open CategoryTheory Comparison
variable {R V U T : Type} [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ]
  [Algebra R ℂ] [IsScalarTower R ℝ ℂ] [FaithfulSMul R ℂ] [IsNoetherianRing R]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]
  [AddCommGroup T] [Module R T] [Module.Finite R T]
  {A : CoefficientHodgeStructure R U} {H : CoefficientHodgeStructure R V}
  {B : CoefficientHodgeStructure R T}

def cohomologyShortComplex (f : CoefficientHodgeMorphism A H)
    (g : CoefficientHodgeMorphism H B) (hzero : g.linear.comp f.linear = 0) :
    ShortComplex (ModuleCat R) :=
  ShortComplex.mk (ModuleCat.ofHom f.linear) (ModuleCat.ofHom g.linear)
    (by apply ModuleCat.hom_ext; change g.linear.comp f.linear = 0; exact hzero)

instance shortCohomologyFinite (f : CoefficientHodgeMorphism A H)
    (g : CoefficientHodgeMorphism H B) (hzero : g.linear.comp f.linear = 0) :
    Module.Finite R (cohomologyShortComplex f g hzero).moduleCatLeftHomologyData.H := by
  change Module.Finite R
    ((LinearMap.ker g.linear) ⧸ LinearMap.range (g.kernelLift f hzero).linear)
  infer_instance
def shortCohomologyHodge (f : CoefficientHodgeMorphism A H)
    (g : CoefficientHodgeMorphism H B) (hzero : g.linear.comp f.linear = 0) :
    CoefficientHodgeStructure R
      (cohomologyShortComplex f g hzero).moduleCatLeftHomologyData.H :=
  cohomologyOf f g hzero

theorem shortCohomologyHodge_step (f : CoefficientHodgeMorphism A H)
    (g : CoefficientHodgeMorphism H B) (hzero : g.linear.comp f.linear = 0) (p : ℤ) :
    (shortCohomologyHodge f g hzero).hodge.step p =
    ((H.hodge.step p).comap
      ((cohomologyShortComplex f g hzero).moduleCatLeftHomologyData.i.hom.baseChange ℂ)).map
        ((cohomologyShortComplex f g hzero).moduleCatLeftHomologyData.π.hom.baseChange ℂ) :=
  cohomologyOf_hodge_step f g hzero p

theorem shortCohomologyHodge_native_step
    (hf : (algebraMap R ℂ).Flat) (f : CoefficientHodgeMorphism A H)
    (g : CoefficientHodgeMorphism H B) (hzero : g.linear.comp f.linear = 0) (p : ℤ) :
    letI := extendScalars_preservesHomology (algebraMap R ℂ) hf
    let C := cohomologyShortComplex f g hzero
    ((shortCohomologyHodge f g hzero).hodge.step p).map
      (ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf C).toLinearMap =
    (((H.hodge.step p).comap (NativeScalarExtension.tensorEquiv (S:=ℂ) C.X₂).toLinearMap).comap
      (C.map (ModuleCat.extendScalars (algebraMap R ℂ))).moduleCatLeftHomologyData.i.hom).map
        ((C.map (ModuleCat.extendScalars (algebraMap R ℂ))).moduleCatLeftHomologyData.π ≫
          (C.map (ModuleCat.extendScalars (algebraMap R ℂ))).moduleCatHomologyIso.inv).hom := by
  letI := extendScalars_preservesHomology (algebraMap R ℂ) hf
  rw [shortCohomologyHodge_step]
  exact ShortComplexScalarCycles.tensorQuotientHomologyEquiv_subspace hf
    (cohomologyShortComplex f g hzero) (H.hodge.step p)

end CodexAIGC.MixedHodge.CoefficientHodgeMorphism