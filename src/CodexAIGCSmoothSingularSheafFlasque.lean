import CodexAIGCSmoothSingularNestedOpenExtension
import CodexAIGCSmoothSingularSheafificationOpenRepresentative
import CodexAIGCManifoldOpenParacompactScope

/-! Flasqueness of the actual sheafified smooth cochain terms follows
from proved assignment extension and proved local representative assembly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

theorem smoothSingularSheafRestriction_surjective
    [∀ U : Opens M, ParacompactSpace U] [∀ U : Opens M, NormalSpace U]
    (U V : Opens M) (h : U ≤ V) (n : ℕ) :
    Function.Surjective
      (((smoothSingularSheafComplex (M := M) I).X n).obj.map (homOfLE h).op) := by
  classical
  let F := (smoothSingularPresheafComplex (M := M) I).X n
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  intro s
  obtain ⟨c, hc⟩ := smoothSingularSheafificationUnit_sections_surjective I U n s
  obtain ⟨d, hd⟩ := smoothSingularRawRestriction_surjective I U V h n c
  refine ⟨η.app (op V) d, ?_⟩
  have hn := congrArg (fun f => f.hom d) (η.naturality (homOfLE h).op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  have hd' : (F.map (homOfLE h).op).hom d = c := hd
  exact hn.symm.trans (by rw [hd']; exact hc)

theorem smoothSingularSheaf_isFlasque
    [∀ U : Opens M, ParacompactSpace U] [∀ U : Opens M, NormalSpace U] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((smoothSingularSheafComplex (M := M) I).X n) := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  exact smoothSingularSheafRestriction_surjective I V.unop U.unop i.unop.le n

theorem manifoldSmoothSingularSheaf_isFlasque
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((smoothSingularSheafComplex (M := M) I).X n) := by
  letI : ∀ U : Opens M, ParacompactSpace U := fun U => manifoldOpen_paracompact I U
  letI : ∀ U : Opens M, NormalSpace U := fun U => manifoldOpen_normal I U
  exact smoothSingularSheaf_isFlasque I n

end CodexAIGC.MixedHodge.SmoothSingular
