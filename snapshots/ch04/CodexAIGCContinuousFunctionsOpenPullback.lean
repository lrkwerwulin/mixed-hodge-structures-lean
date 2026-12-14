import CodexAIGCContinuousFunctionsModule
import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.ContinuousFunctionsOpenPullback

open CategoryTheory TopologicalSpace Topology Opposite

variable {A : Type} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
  {S T : TopCat} (f : S ⟶ T) (hf : IsOpenEmbedding f)

private def imageHomeomorph (U : Opens S) : U ≃ₜ (hf.functor.obj U : Opens T) :=
  hf.isEmbedding.homeomorphImage (U : Set S)

private def sectionIso (U : Opens S) :
    ModuleCat.of ℤ C((hf.functor.obj U : Opens T), A) ≅ ModuleCat.of ℤ C(U, A) := by
  let e := imageHomeomorph f hf U
  let a : C(U, hf.functor.obj U) := ⟨e, e.continuous⟩
  let b : C((hf.functor.obj U : Opens T), U) := ⟨e.symm, e.symm.continuous⟩
  exact LinearEquiv.toModuleIso {
    toFun := fun s => s.comp a
    invFun := fun s => s.comp b
    left_inv := fun s => ContinuousMap.ext (fun y => congrArg s (e.apply_symm_apply y))
    right_inv := fun s => ContinuousMap.ext (fun y => congrArg s (e.symm_apply_apply y))
    map_add' := fun _ _ => ContinuousMap.ext (fun _ => rfl)
    map_smul' := fun _ _ => ContinuousMap.ext (fun _ => rfl) }

/-- Pullback of actual sections by an open embedding is the sheaf of
continuous functions on the source, with the original section restrictions. -/
def iso :
    (TopCat.Sheaf.pullback (ModuleCat ℤ) f).obj (ContinuousFunctionsModule.sheaf T A) ≅
      ContinuousFunctionsModule.sheaf S A := by
  let Q := hf.sheafPullback (ModuleCat ℤ)
  let B := ContinuousFunctionsModule.sheaf T A
  let F := sheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat ℤ)
  refine (hf.sheafPullbackIso (ModuleCat ℤ)).app B ≪≫ F.preimageIso ?_
  change F.obj (Q.obj B) ≅ F.obj (ContinuousFunctionsModule.sheaf S A)
  refine NatIso.ofComponents (fun U => sectionIso (A := A) f hf U.unop) ?_
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply ContinuousMap.ext
  intro y
  rfl

#print axioms iso

end CodexAIGC.ContinuousFunctionsOpenPullback
