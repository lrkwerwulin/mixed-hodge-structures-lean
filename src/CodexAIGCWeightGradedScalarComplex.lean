import CodexAIGCAmbientGradedNaturality
import CodexAIGCBifilteredWeightGradedComplex
import CodexAIGCRationalHodgeComplex

/-! The canonical Q-to-C weight-graded comparison is an actual cochain
isomorphism and transports the induced Hodge filtration exactly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})

def weightGradedScalarTermEquiv (m i : ℤ) :
    (C.toComplexBifiltered.weightGradedFiltered m).complex.X i ≃ₗ[ℂ]
      ((C.weightGradedHodgeFiltered m).toDoubleFiltered.complexifiedComplex).X i :=
  ambientGradedComparison ((C.weight i).step m) ((C.weight i).step (m-1))
    ((C.weight i).predecessor_le m)

def weightGradedScalarComplexIso (m : ℤ) :
    (C.toComplexBifiltered.weightGradedFiltered m).complex ≅
      (C.weightGradedHodgeFiltered m).toDoubleFiltered.complexifiedComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (C.weightGradedScalarTermEquiv m i).toModuleIso)
    (by
      intro i j hij
      apply ModuleCat.hom_ext
      change ((C.gradedDifferential m i j).baseChange ℂ).comp
          (ambientGradedComparison ((C.weight i).step m) ((C.weight i).step (m-1))
            ((C.weight i).predecessor_le m)).toLinearMap =
        (ambientGradedComparison ((C.weight j).step m) ((C.weight j).step (m-1))
          ((C.weight j).predecessor_le m)).toLinearMap.comp
            (C.toComplexBifiltered.toWeightedCochainComplex.gradedDifferential m i j)
      exact (ambientGradedComparison_naturality
        ((C.weight i).step m) ((C.weight i).step (m-1))
        ((C.weight j).step m) ((C.weight j).step (m-1))
        ((C.weight i).predecessor_le m) ((C.weight j).predecessor_le m)
        (C.complex.d i j).hom
        (fun x hx => C.weight_preserves i j m ⟨x,hx,rfl⟩)
        (fun x hx => C.weight_preserves i j (m-1) ⟨x,hx,rfl⟩)
        (fun x hx => C.toComplexBifiltered.weight_preserves i j m ⟨x,hx,rfl⟩)
        (fun x hx => C.toComplexBifiltered.weight_preserves i j (m-1) ⟨x,hx,rfl⟩)))

theorem weightGradedScalarTermEquiv_hodge (m i p : ℤ) :
    (((C.toComplexBifiltered.weightGradedFiltered m).filtration i).step p).map
        (C.weightGradedScalarTermEquiv m i).toLinearMap =
      (C.gradedHodge m i).step p :=
  ambientGradedComparison_hodge (C.weight i) (C.hodge i) m p

theorem weightGradedScalarComplexIso_hom_hodge (m i p : ℤ) :
    (((C.toComplexBifiltered.weightGradedFiltered m).filtration i).step p).map
        ((C.weightGradedScalarComplexIso m).hom.f i).hom =
      (C.gradedHodge m i).step p :=
  C.weightGradedScalarTermEquiv_hodge m i p

theorem weightGradedScalarTermEquiv_symm_hodge (m i p : ℤ) :
    ((C.gradedHodge m i).step p).map
        (C.weightGradedScalarTermEquiv m i).symm.toLinearMap =
      ((C.toComplexBifiltered.weightGradedFiltered m).filtration i).step p := by
  rw [← C.weightGradedScalarTermEquiv_hodge m i p, ← Submodule.map_comp]
  simp only [LinearEquiv.symm_comp, Submodule.map_id]

theorem weightGradedScalarComplexIso_inv_hodge (m i p : ℤ) :
    ((C.gradedHodge m i).step p).map
        ((C.weightGradedScalarComplexIso m).inv.f i).hom =
      ((C.toComplexBifiltered.weightGradedFiltered m).filtration i).step p :=
  C.weightGradedScalarTermEquiv_symm_hodge m i p

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
