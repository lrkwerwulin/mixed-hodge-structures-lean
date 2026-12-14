import CodexAIGCRealModuleSheafification
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! A genuine neighborhood basis of component isomorphisms yields an
isomorphism on actual module-valued presheaf stalks, via germs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {M : Type} [TopologicalSpace M]

theorem isIso_stalkMap_of_iso_subneighborhood
    {F G : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)} (f : F ⟶ G) (x : M)
    (h : ∀ V : Opens M, x ∈ V →
      ∃ U : Opens M, x ∈ U ∧ U ≤ V ∧ IsIso (f.app (op U))) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map f) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro s t hst
    obtain ⟨U,hu,s,rfl⟩ := F.exists_germ_eq s
    obtain ⟨V,hv,t,rfl⟩ := F.exists_germ_eq t
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hst
    obtain ⟨W,hw,iU,iV,heq⟩ := G.germ_eq x hu hv _ _ hst
    obtain ⟨T,ht,hTW,hiso⟩ := h W hw
    letI : IsIso (f.app (op T)) := hiso
    let iT : T ⟶ W := homOfLE hTW
    have heqT := congrArg (G.map iT.op) heq
    have hinj : Function.Injective (f.app (op T)) :=
      ((ConcreteCategory.isIso_iff_bijective (f.app (op T))).mp inferInstance).1
    have he : F.map (iT ≫ iU).op s = F.map (iT ≫ iV).op t := by
      apply hinj
      simpa only [Functor.map_comp, op_comp, ConcreteCategory.comp_apply,
        ← f.naturality_apply] using heqT
    have hg := congrArg (F.germ T x ht) he
    simpa only [F.germ_res_apply] using hg
  · intro t
    obtain ⟨V,hv,t,rfl⟩ := G.exists_germ_eq t
    obtain ⟨U,hu,hUV,hiso⟩ := h V hv
    letI : IsIso (f.app (op U)) := hiso
    have hsurj : Function.Surjective (f.app (op U)) :=
      ((ConcreteCategory.isIso_iff_bijective (f.app (op U))).mp inferInstance).2
    obtain ⟨s,hs⟩ := hsurj (G.map (homOfLE hUV).op t)
    refine ⟨F.germ U x hu s,?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,hs]
    exact G.germ_res_apply (homOfLE hUV) x hu t

end CodexAIGC.MixedHodge.SmoothSingular


