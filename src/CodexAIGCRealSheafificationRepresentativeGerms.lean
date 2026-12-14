import CodexAIGCRealSheafificationFiniteGermComparison

/-! Local representatives of one actual sheafification section have equal
original presheaf germs, by injectivity of the canonical unit on stalks. -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {M : Type} [TopologicalSpace M]

lemma realSheafification_representative_germs
    (F : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) (T U V : Opens M)
    (hUT : U ≤ T) (hVT : V ≤ T) (x : M) (hxU : x ∈ U) (hxV : x ∈ V)
    (s : (sheafify (Opens.grothendieckTopology (TopCat.of M)) F).obj (op T))
    (u : F.obj (op U)) (v : F.obj (op V))
    (hu : (toSheafify _ F).app (op U) u =
      (sheafify _ F).map (homOfLE hUT).op s)
    (hv : (toSheafify _ F).app (op V) v =
      (sheafify _ F).map (homOfLE hVT).op s) :
    F.germ U x hxU u = F.germ V x hxV v := by
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (X := TopCat.of M) x (ModuleCat ℝ) F
  apply (ModuleCat.mono_iff_injective
    ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map η)).mp inferInstance
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply, hu, hv,
    TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]

end CodexAIGC.MixedHodge.SmoothSingular
