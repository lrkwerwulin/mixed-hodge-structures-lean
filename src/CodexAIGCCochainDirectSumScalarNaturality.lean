import CodexAIGCCochainDirectSumScalar
import CodexAIGCCochainDirectSumCanonical

/-! Prepared, unverified source for canonical direct-sum scalar naturality.
No finite-dimensionality or filtration hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory
open scoped TensorProduct DirectSum
variable {I : Type} [DecidableEq I]

/-- Whole-complex scalar comparison commutes with every actual DS inclusion. -/
theorem scalarComplexIso_inclusion
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (i : I) :
    ((NativeScalarExtension.actualTensorFunctor (R:=ℚ) (S:=ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (inclusion C i) ≫ (scalarComplexIso C).hom =
      inclusion (fun j => scalarComplex (C j)) i := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact scalarTermEquiv_inclusion C n i

/-- Native dictionary comparison has the same inclusion square. -/
theorem nativeScalarComplexIso_inclusion
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (i : I) :
    ((ModuleCat.extendScalars (algebraMap ℚ ℂ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (inclusion C i) ≫ (nativeScalarComplexIso C).hom =
    (((CategoryTheory.NatIso.mapHomologicalComplex
      (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ))
      (ComplexShape.up ℤ)).app (C i)).hom) ≫
      inclusion (fun j => scalarComplex (C j)) i := by
  let η := CategoryTheory.NatIso.mapHomologicalComplex
    (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ)) (ComplexShape.up ℤ)
  change _ ≫ (η.app (complex C)).hom ≫ (scalarComplexIso C).hom = _
  have hn := congrArg (fun f => f ≫ (scalarComplexIso C).hom)
    (η.hom.naturality (inclusion C i))
  simp only [Category.assoc] at hn
  exact hn.trans (congrArg (fun f => (η.app (C i)).hom ≫ f)
    (scalarComplexIso_inclusion C i))
end CodexAIGC.MixedHodge.CochainDirectSum
