import CodexAIGCContinuousFunctionsModule
import CodexAIGCSmoothModuleRealGammaAcyclic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace CodexAIGC.ContinuousRealSmoothModule

open CategoryTheory TopologicalSpace Opposite
  MixedHodge.ManifoldDifferentialForms

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

private def smoothToContinuous (U : Opens M) : SmoothFunction (M := U) I →+* C(U, ℝ) where
  toFun f := ⟨f, f.contMDiff.continuous⟩
  map_one' := ContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousMap.ext fun _ => rfl
  map_zero' := ContinuousMap.ext fun _ => rfl
  map_add' _ _ := ContinuousMap.ext fun _ => rfl

local instance continuousModule (U : Opens M) : Module (SmoothFunction (M := U) I) C(U, ℝ) :=
  Module.compHom C(U, ℝ) (smoothToContinuous I U)

/-- Continuous real functions form a module over smooth real functions on
all the original open sets, with their ordinary restriction maps. -/
def presheaf : PresheafOfModules (smoothFunctionRingSheaf (M := M) I).obj where
  obj U := by
    change ModuleCat (SmoothFunction (M := U.unop) I)
    exact ModuleCat.of _ C(U.unop, ℝ)
  map {U V} f := by
    let r : SmoothFunction (M := U.unop) I →+* SmoothFunction (M := V.unop) I :=
      ((smoothFunctionRingSheaf I).obj.map f).hom
    exact ModuleCat.semilinearMapAddEquiv r
      (ModuleCat.of (SmoothFunction (M := U.unop) I) C(U.unop, ℝ))
      (ModuleCat.of (SmoothFunction (M := V.unop) I) C(V.unop, ℝ))
      { toFun := fun s => s.comp (((Opens.toTopCat (TopCat.of M)).map f.unop).hom)
        map_add' := by intro a b; ext x; rfl
        map_smul' := by intro r a; ext x; rfl }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    exact ContinuousMap.ext fun _ => rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact ContinuousMap.ext fun _ => rfl

theorem isSheaf : Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of M))
    (presheaf I).presheaf := by
  let J := Opens.grothendieckTopology (TopCat.of M)
  apply (Presheaf.isSheaf_iff_isSheaf_comp J _ (forget AddCommGrpCat)).mpr
  change Presheaf.IsSheaf J (ContinuousFunctionsModule.presheaf (TopCat.of M) ℝ ⋙ forget (ModuleCat ℤ))
  exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget (ModuleCat ℤ)) _).1
    (ContinuousFunctionsModule.sheaf (TopCat.of M) ℝ).property

def sheaf : SheafOfModules (smoothFunctionRingSheaf (M := M) I) := ⟨presheaf I, isSheaf I⟩

#print axioms isSheaf

end CodexAIGC.ContinuousRealSmoothModule
