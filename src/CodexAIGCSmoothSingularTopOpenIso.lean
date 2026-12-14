import CodexAIGCSmoothSingularMapCochains

/-! The top open submanifold is genuinely smoothly isomorphic to the
original manifold. Native smooth chains and their dual cochains inherit
actual isomorphisms, rather than identifying the carriers definitionally. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def topOpenSmoothLift (x : M) : (⊤ : Opens M) := ⟨x,trivial⟩

lemma topOpenSmoothLift_contMDiff :
    ContMDiff I I ∞ (topOpenSmoothLift (M := M)) := by
  apply (ContMDiff.subtypeVal_comp_iff (⊤ : Opens M) _).mp
  exact contMDiff_id

def smoothSingularTopOpenIso :
    smoothSingularSet (M := M) I ≅ smoothSingularSet (M := (⊤ : Opens M)) I where
  hom := smoothSingularMap I I topOpenSmoothLift (topOpenSmoothLift_contMDiff I)
  inv := smoothSingularMap I I Subtype.val contMDiff_subtype_val
  hom_inv_id := by
    rw [←smoothSingularMap_comp]
    exact smoothSingularMap_id I
  inv_hom_id := by
    rw [←smoothSingularMap_comp]
    ext a σ
    rfl

def smoothSingularTopOpenChainIso :
    smoothSingularChainComplex (M := M) I ≅
      smoothSingularChainComplex (M := (⊤ : Opens M)) I :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).mapIso
    (smoothSingularTopOpenIso I)

def smoothSingularTopOpenCochainIso :
    smoothSingularCochainComplex (M := M) I ≅
      smoothSingularCochainComplex (M := (⊤ : Opens M)) I where
  hom := dualChainMap (smoothSingularTopOpenChainIso I).inv
  inv := dualChainMap (smoothSingularTopOpenChainIso I).hom
  hom_inv_id := by
    rw [←dualChainMap_comp,Iso.hom_inv_id,dualChainMap_id]
    rfl
  inv_hom_id := by
    rw [←dualChainMap_comp,Iso.inv_hom_id,dualChainMap_id]
    rfl

end CodexAIGC.MixedHodge.SmoothSingular
