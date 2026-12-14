import CodexAIGCGradedSubspaceEquivalence
import CodexAIGCBifilteredWeightGradedComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
variable {K : Type v} [Field K] (C D : BifilteredCochainComplex.{u} K)
  (e : C.complex ≅ D.complex)
  (hW : ∀ n m, ((C.weight n).step m).map (e.hom.f n).hom = (D.weight n).step m)
def gradedIsoTermEquiv (m n : ℤ) :
    (C.weightGradedFiltered m).complex.X n ≃ₗ[K] (D.weightGradedFiltered m).complex.X n :=
  GradedSubspaceEquivalence.equiv (Hom.isoApp e n).toLinearEquiv
    ((C.weight n).step m) ((C.weight n).step (m-1))
    ((D.weight n).step m) ((D.weight n).step (m-1)) (hW n m) (hW n (m-1))
def weightGradedComplexIso (m : ℤ) :
    (C.weightGradedFiltered m).complex ≅ (D.weightGradedFiltered m).complex :=
  Hom.isoOfComponents (fun n => (C.gradedIsoTermEquiv D e hW m n).toModuleIso) (by
    intro i j hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := ((C.weight i).gradedDenominator m).mkQ_surjective x
    change gradedClass ((D.weight j).step m) ((D.weight j).step (m-1))
      ⟨(D.complex.d i j).hom ((e.hom.f i).hom z.val),_⟩ =
      gradedClass ((D.weight j).step m) ((D.weight j).step (m-1))
        ⟨(e.hom.f j).hom ((C.complex.d i j).hom z.val),_⟩
    apply congrArg (gradedClass ((D.weight j).step m) ((D.weight j).step (m-1)))
    apply Subtype.ext
    exact congrArg (fun f => f.hom z.val) (e.hom.comm i j))
theorem weightGradedComplexIso_hodge
    (hF : ∀ n p, ((C.filtration n).step p).map (e.hom.f n).hom = (D.filtration n).step p)
    (m n p : ℤ) :
    (((C.weightGradedFiltered m).filtration n).step p).map
      (((C.weightGradedComplexIso D e hW m).hom.f n).hom) =
    ((D.weightGradedFiltered m).filtration n).step p := by
  exact GradedSubspaceEquivalence.equiv_filtration (Hom.isoApp e n).toLinearEquiv
    ((C.weight n).step m) ((C.weight n).step (m-1))
    ((D.weight n).step m) ((D.weight n).step (m-1)) (hW n m) (hW n (m-1))
    (C.filtration n) (D.filtration n) (hF n) p
end CodexAIGC.MixedHodge.BifilteredCochainComplex