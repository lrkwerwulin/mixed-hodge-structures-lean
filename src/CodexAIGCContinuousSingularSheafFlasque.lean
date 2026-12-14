import CodexAIGCContinuousNestedOpenCochainExtension
import CodexAIGCContinuousSheafificationOpenRepresentative
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.EMetricSpace.Paracompact
import CodexAIGCManifoldOpenParacompactScope

/-! Flasqueness of the actual sheafified continuous cochain terms follows
from proved assignment extension and proved local representative assembly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M]

theorem continuousSingularSheafRestriction_surjective
    [∀ U : Opens M, ParacompactSpace U] [∀ U : Opens M, NormalSpace U]
    (U V : Opens M) (h : U ≤ V) (n : ℕ) :
    Function.Surjective
      (((continuousCochainSheafComplex ℝ M).X n).obj.map (homOfLE h).op) := by
  classical
  let F := (continuousCochainPresheafComplex ℝ M).X n
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  intro s
  obtain ⟨c, hc⟩ := continuousSingularSheafificationUnit_sections_surjective U n s
  obtain ⟨d, hd⟩ := continuousSingularRawRestriction_surjective U V h n c
  refine ⟨η.app (op V) d, ?_⟩
  have hn := congrArg (fun f => f.hom d) (η.naturality (homOfLE h).op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  have hd' : (F.map (homOfLE h).op).hom d = c := hd
  exact hn.symm.trans (by rw [hd']; exact hc)

theorem continuousSingularSheaf_isFlasque
    [∀ U : Opens M, ParacompactSpace U] [∀ U : Opens M, NormalSpace U] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((continuousCochainSheafComplex ℝ M).X n) := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  exact continuousSingularSheafRestriction_surjective V.unop U.unop i.unop.le n

theorem metrizableContinuousSingularSheaf_isFlasque [MetrizableSpace M] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((continuousCochainSheafComplex ℝ M).X n) := by
  letI := TopologicalSpace.metrizableSpaceMetric M
  letI : ∀ U : Opens M, NormalSpace U := fun U => inferInstance
  letI : ∀ U : Opens M, ParacompactSpace U := fun U => by
    letI := TopologicalSpace.metrizableSpaceMetric U
    infer_instance
  exact continuousSingularSheaf_isFlasque n

end CodexAIGC.MixedHodge.ContinuousSingular
