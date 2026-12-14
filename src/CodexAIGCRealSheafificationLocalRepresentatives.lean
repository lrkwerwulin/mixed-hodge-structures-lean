import CodexAIGCRealSheafificationStalkComplexIso
import Mathlib.Topology.Sheaves.LocallySurjective

/-! Actual sections of real-module sheafification have local presheaf
representatives. This is derived from the canonical stalk-unit isomorphism,
and does not assert a global presheaf representative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {M : Type} [TopologicalSpace M]

lemma realSheafificationUnit_locallySurjective
    (F : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) :
    TopCat.Presheaf.IsLocallySurjective
      (toSheafify (Opens.grothendieckTopology (TopCat.of M)) F) := by
  apply (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr
  intro x
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (X := TopCat.of M) x (ModuleCat ℝ) F
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

lemma realSheafificationSection_localRepresentative
    (F : TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) (U : Opens M)
    (s : (sheafify (Opens.grothendieckTopology (TopCat.of M)) F).obj (op U))
    (x : M) (hx : x ∈ U) :
    ∃ (V : Opens M) (hVU : V ≤ U), x ∈ V ∧
      ∃ t : F.obj (op V),
        ((toSheafify (Opens.grothendieckTopology (TopCat.of M)) F).app (op V)) t =
          (sheafify (Opens.grothendieckTopology (TopCat.of M)) F).map
            (homOfLE hVU).op s := by
  obtain ⟨V, hVU, ht, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).mp
      (realSheafificationUnit_locallySurjective F) U s x hx
  exact ⟨V, hVU, hxV, ht⟩

end CodexAIGC.MixedHodge.SmoothSingular
