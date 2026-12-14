import CodexAIGCKoszulExponentialSheaf
import CodexAIGCKoszulCohomologyDefinitions
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.KoszulRationalExponential

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold}

private abbrev sheafStalk (x : X.space) :=
  TopCat.Sheaf.forget (ModuleCat ℚ) X.space ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x

set_option maxHeartbeats 500000 in
private def exponentialArrowIso (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    Arrow.mk ((sheafStalk (X := X) x).map (exponentialRationalSheaf D)) ≅
      Arrow.mk (stalk D x) := by
  let J := Opens.grothendieckTopology X.space
  let H := presheafToSheaf J (ModuleCat ℚ)
  let G := sheafStalk (X := X) x
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℚ) x
  let A := koszulHolomorphicRational X
  let B := koszulDivisorialRational D
  let u := raw D
  let η := (sheafificationAdjunction J (ModuleCat ℚ)).unit
  haveI : IsIso (F.map (η.app A)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) A
  haveI : IsIso (F.map (η.app B)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) B
  let a := asIso (F.map (η.app A))
  let b := asIso (F.map (η.app B))
  let e := G.mapIso (holomorphicSheafIso X)
  let f := G.mapIso (divisorialSheafIso D)
  have hu : a.hom ≫ G.map (H.map u) = stalk D x ≫ b.hom := by
    change F.map (η.app A) ≫ F.map (H.map u).hom = F.map u ≫ F.map (η.app B)
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (η.naturality u).symm
  have hv : e.hom ≫ G.map (H.map u) = G.map (exponentialRationalSheaf D) ≫ f.hom := by
    change G.map (holomorphicSheafIso X).hom ≫ G.map (H.map u) =
      G.map (exponentialRationalSheaf D) ≫ G.map (divisorialSheafIso D).hom
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (sheaf_comm D)
  have w : G.map (exponentialRationalSheaf D) ≫ (f ≪≫ b.symm).hom =
      (e ≪≫ a.symm).hom ≫ stalk D x := by
    change G.map (exponentialRationalSheaf D) ≫ f.hom ≫ b.inv =
      (e.hom ≫ a.inv) ≫ stalk D x
    apply (cancel_mono b.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hu, Iso.inv_hom_id_assoc, hv]
  exact Arrow.isoMk (e ≪≫ a.symm) (f ≪≫ b.symm) w.symm

/-- The exact stalk functor identifies the original exponential kernel
with the linear kernel of the normalized exponential on germs. -/
def kernelStalkIso (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    moduleSheafStalk ℚ (kernel (exponentialRationalSheaf D)) x ≅
      ModuleCat.of ℚ (stalk D x).hom.ker := by
  let G := sheafStalk (X := X) x
  letI : PreservesFiniteLimits G := by dsimp only [G, sheafStalk]; infer_instance
  let a := exponentialArrowIso D x
  change G.obj (kernel (exponentialRationalSheaf D)) ≅ _
  exact PreservesKernel.iso G (exponentialRationalSheaf D) ≪≫
    kernel.mapIso (G.map (exponentialRationalSheaf D)) (stalk D x)
      (Arrow.leftFunc.mapIso a) (Arrow.rightFunc.mapIso a) (Arrow.w a.hom).symm ≪≫
    ModuleCat.kernelIsoKer (stalk D x)

/-- The stalk of the original exponential cokernel is the quotient by the
range of the normalized map on rational germs. -/
def cokernelStalkIso (D : SimpleNormalCrossingDivisor X) (x : X.space) :
    moduleSheafStalk ℚ (cokernel (exponentialRationalSheaf D)) x ≅
      ModuleCat.of ℚ (↑((koszulDivisorialRational D).stalk x) ⧸ (stalk D x).hom.range) := by
  let G := sheafStalk (X := X) x
  let a := exponentialArrowIso D x
  change G.obj (cokernel (exponentialRationalSheaf D)) ≅ _
  exact PreservesCokernel.iso G (exponentialRationalSheaf D) ≪≫
    cokernel.mapIso (G.map (exponentialRationalSheaf D)) (stalk D x)
      (Arrow.leftFunc.mapIso a) (Arrow.rightFunc.mapIso a) (Arrow.w a.hom).symm ≪≫
    ModuleCat.cokernelIsoRangeQuotient (stalk D x)

end CodexAIGC.KoszulRationalExponential

#print axioms CodexAIGC.KoszulRationalExponential.kernelStalkIso
#print axioms CodexAIGC.KoszulRationalExponential.cokernelStalkIso
