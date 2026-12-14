import CodexAIGCCochainDirectSumScalarNaturality
import CodexAIGCCochainDirectSumFiltration
import CodexAIGCActualCohomScalarCanonicalComparison

/-! Prepared, unverified canonical scalar/direct-sum cohomology square.
The induced-subspace statement applies to arbitrary degreewise subspaces;
it has no finite-support, differential-strictness or Hodge-purity premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.CochainDirectSum
open CategoryTheory Complexification
open scoped TensorProduct DirectSum
variable {I : Type} [DecidableEq I]

abbrev dsScalarFunctor := ActualCohomScalarF.scalarFunctor.{0}
private theorem inverseSquare {D : Type*} [Category D] {A B X Y : D}
    (a : A ≅ X) (b : B ≅ Y) (f : A ⟶ B) (g : X ⟶ Y)
    (h : f ≫ b.hom = a.hom ≫ g) : g ≫ b.inv = a.inv ≫ f := by
  have hh := congrArg (fun t => a.inv ≫ t ≫ b.inv) h
  simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.inv_hom_id_assoc] using hh.symm


private theorem composeSquares {D : Type*} [Category D] {A B C E J : D}
    (f : A ⟶ B) (g : B ⟶ C) (a : A ⟶ E) (b : E ⟶ C)
    (c : C ⟶ J) (d : E ⟶ J) (h : f ≫ g = a ≫ b) (h' : b ≫ c = d) :
    f ≫ g ≫ c = a ≫ d := by
  rw [← Category.assoc,h,Category.assoc,h']
def factorScalarCohomologyIso (C : CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ) :
    (scalarComplex C).homology n ≅ dsScalarFunctor.obj (C.homology n) :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n).mapIso
    ((CategoryTheory.NatIso.mapHomologicalComplex
      (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ))
      (ComplexShape.up ℤ)).app C).symm ≪≫ mappedCohomologyIso dsScalarFunctor C n

def sumScalarCohomologyIso (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ) :
    (complex (fun i => scalarComplex (C i))).homology n ≅
      dsScalarFunctor.obj ((complex C).homology n) :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n).mapIso
    (nativeScalarComplexIso C).symm ≪≫ mappedCohomologyIso dsScalarFunctor (complex C) n

theorem nativeScalarComplexIso_inv_inclusion
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (i : I) :
    inclusion (fun j => scalarComplex (C j)) i ≫ (nativeScalarComplexIso C).inv =
      (((CategoryTheory.NatIso.mapHomologicalComplex
        (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ))
        (ComplexShape.up ℤ)).app (C i)).inv) ≫
      ((dsScalarFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map (inclusion C i)) := by
  exact inverseSquare
    ((CategoryTheory.NatIso.mapHomologicalComplex
      (NativeScalarExtension.dictionaryNatIso (R:=ℚ) (S:=ℂ))
      (ComplexShape.up ℤ)).app (C i)) (nativeScalarComplexIso C) _ _
    (nativeScalarComplexIso_inclusion C i)
/-- Canonical square on each inclusion, hence on the entire arbitrary DS. -/
theorem sumScalarCohomologyIso_inclusion
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ) (i : I) :
    HomologicalComplex.homologyMap (inclusion (fun j => scalarComplex (C j)) i) n ≫
      (sumScalarCohomologyIso C n).hom =
    (factorScalarCohomologyIso (C i) n).hom ≫
      dsScalarFunctor.map (HomologicalComplex.homologyMap (inclusion C i) n) := by
  let Hn := HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n
  have hs := congrArg (fun f => Hn.map f)
    (nativeScalarComplexIso_inv_inclusion C i)
  simp only [Functor.map_comp] at hs
  change Hn.map (inclusion (fun j => scalarComplex (C j)) i) ≫
      Hn.map (nativeScalarComplexIso C).inv ≫
      (mappedCohomologyIso dsScalarFunctor (complex C) n).hom = _
  have hn := mappedCohomologyIso_naturality dsScalarFunctor (inclusion C i) n
  have hh := composeSquares _ _ _ _ _ _ hs hn
  exact hh.trans (Category.assoc _ _ _).symm
theorem sumScalarCohomologyIso_lof
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ) (i : I)
    (x : (scalarComplex (C i)).homology n) :
    (sumScalarCohomologyIso C n).hom
      (cohomologyLinearEquiv (fun j => scalarComplex (C j)) n
        (DirectSum.lof ℂ I (fun j => (scalarComplex (C j)).homology n) i x)) =
    (HomologicalComplex.homologyMap (inclusion C i) n).hom.baseChange ℂ
      ((factorScalarCohomologyIso (C i) n).hom x) := by
  rw [cohomologyLinearEquiv_lof]
  exact congrArg (fun f => f.hom x) (sumScalarCohomologyIso_inclusion C n i)

/-- Exact image equality for the actual native DS cycle/projection filtration.
The target is the sum of actual scalar-extended cohomology inclusions. -/
theorem sumScalarCohomologyIso_induced_subspace
    (C : I → CochainComplex (ModuleCat ℚ) ℤ) (n : ℤ)
    (S : ∀ i, Submodule ℂ ((scalarComplex (C i)).X n)) :
    (((directSumSubspace S).comap
      ((zeroWeighted (complex (fun i => scalarComplex (C i)))).cochainCycles n).subtype).map
        ((zeroWeighted (complex (fun i => scalarComplex (C i)))).cohomologyProjection n)).map
      (sumScalarCohomologyIso C n).hom.hom =
    ⨆ i, (((S i).comap ((zeroWeighted (scalarComplex (C i))).cochainCycles n).subtype).map
      ((zeroWeighted (scalarComplex (C i))).cohomologyProjection n)).map
      (((HomologicalComplex.homologyMap (inclusion C i) n).hom.baseChange ℂ).comp
        (factorScalarCohomologyIso (C i) n).hom.hom) := by
  rw [← cohomologyLinearEquiv_subspace,← Submodule.map_comp,
    directSumSubspace_eq_iSup,Submodule.map_iSup]
  congr 1
  funext i
  rw [← Submodule.map_comp]
  congr 1
  ext x
  exact sumScalarCohomologyIso_lof C n i x
end CodexAIGC.MixedHodge.CochainDirectSum
