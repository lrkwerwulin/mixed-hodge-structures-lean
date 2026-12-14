import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.CokernelGermLocalLift

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves

variable (R : Type) [CommRing R] {X : TopCat} {A B : ModuleSheaf R X}

/-- If a section has zero germ in a sheaf cokernel, it is an image
of the original morphism on a neighborhood of that point. -/
theorem exists_lift (f : A ⟶ B) (V : Opens X) (b : B.obj.obj (op V)) (x : X)
    (hx : x ∈ V) (hz : TopCat.Presheaf.germ (cokernel f).obj V x hx ((cokernel.π f).hom.app (op V) b) = 0) :
    ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ ∃ a : A.obj.obj (op W),
      f.hom.app (op W) a = B.obj.map (homOfLE h).op b := by
  let p := cokernel.π f
  let E := ShortComplex.mk f p (cokernel.condition f)
  let F := TopCat.Sheaf.forget (ModuleCat R) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat R) x
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  have he : E.Exact := ShortComplex.exact_of_g_is_cokernel E (cokernelIsCokernel f)
  have hF : (E.map F).Exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact E).1 he x
  have hfun := (CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (E.map F)).1 hF
  let bₓ := TopCat.Presheaf.germ B.obj V x hx b
  have hb : F.map p bₓ = 0 :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx p.hom b).trans hz
  obtain ⟨aₓ, haₓ⟩ := (hfun bₓ).1 hb
  obtain ⟨U, hxU, a, ha⟩ := TopCat.Presheaf.exists_germ_eq A.obj aₓ
  have hn := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU f.hom a
  have hpair : TopCat.Presheaf.germ B.obj U x hxU (f.hom.app (op U) a) = TopCat.Presheaf.germ B.obj V x hx b := by
    change F.map f (TopCat.Presheaf.germ A.obj U x hxU a) = _ at hn
    exact hn.symm.trans ((congrArg (F.map f) ha).trans haₓ)
  obtain ⟨W, hxW, i, j, hw⟩ := TopCat.Presheaf.germ_eq B.obj x hxU hx _ _ hpair
  refine ⟨W, j.le, hxW, A.obj.map i.op a, ?_⟩
  have hr := ConcreteCategory.congr_hom (f.hom.naturality i.op) a
  change _ = B.obj.map j.op b
  exact hr.trans hw

#print axioms exists_lift

end CodexAIGC.CokernelGermLocalLift
