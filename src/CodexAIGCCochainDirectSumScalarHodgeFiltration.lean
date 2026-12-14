import CodexAIGCCochainDirectSumCohomScalarSquare

/-! The canonical direct-sum scalar comparison transports the actual induced
complex Hodge filtration to the sum of the actual rational cohomology Hodge
subspaces. No differential strictness or finite-dimensionality is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory Complexification
open scoped TensorProduct DirectSum
variable {I : Type} [DecidableEq I]

theorem factorScalarCohomologyIso_filtered
    (C : FilteredRationalCochainComplex.{0}) (n : ℤ) :
    (factorScalarCohomologyIso C.complex n).hom =
      ModuleCat.ofHom (ActualCohomScalarF.scalarCohomologyEquiv C n).toLinearMap := by
  have he : (((CategoryTheory.NatIso.mapHomologicalComplex
      (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ))
      (ComplexShape.up ℤ)).app C.complex).inv) =
      (ActualCohomScalarF.scalarComplexIso C).hom := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul z x =>
      change (NativeScalarExtension.tensorEquiv (C.complex.X k)).symm (z ⊗ₜ[ℚ] x) = _
      exact NativeScalarExtension.tensorEquiv_symm_tmul (C.complex.X k) z x
    | add x y hx hy => simp only [map_add,hx,hy]
  change HomologicalComplex.homologyMap
      (((CategoryTheory.NatIso.mapHomologicalComplex
        (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ))
        (ComplexShape.up ℤ)).app C.complex).inv) n ≫
      (mappedCohomologyIso dsScalarFunctor C.complex n).hom = _
  rw [he]
  rfl

/-- Actual DS complex F induces precisely the sum of scalar-extended
rational cohomology inclusions applied to each factor's actual F. -/
theorem sumScalarCohomologyIso_hodge_step
    (C : I → FilteredRationalCochainComplex.{0}) (n p : ℤ) :
    (((directSumSubspace (fun i => ((C i).hodge n).step p)).comap
      ((zeroWeighted (complex (fun i => (C i).complexifiedComplex))).cochainCycles n).subtype).map
        ((zeroWeighted (complex (fun i => (C i).complexifiedComplex))).cohomologyProjection n)).map
      (sumScalarCohomologyIso (fun i => (C i).complex) n).hom.hom =
    ⨆ i, (((C i).cohomologyHodge n).step p).map
      ((HomologicalComplex.homologyMap (inclusion (fun j => (C j).complex) i) n).hom.baseChange ℂ) := by
  refine (sumScalarCohomologyIso_induced_subspace (fun i => (C i).complex) n
    (fun i => ((C i).hodge n).step p)).trans ?_
  congr 1
  funext i
  rw [Submodule.map_comp,factorScalarCohomologyIso_filtered]
  congr 1
  exact ActualCohomScalarF.scalarCohomology_hodge_step (C i) n p
end CodexAIGC.MixedHodge.CochainDirectSum
