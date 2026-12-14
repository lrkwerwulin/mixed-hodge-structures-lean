import CodexAIGCChainAndLinearIterates
import CodexAIGCSmoothSubdivisionEventuallySmall
import CodexAIGCSmallSmoothSingularRelativeSubdivision
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! The actual quotient subdivision is locally nilpotent: a lift of a
quotient chain eventually becomes an actual cover-small chain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M)

lemma smallSmoothSingularRelativeSubdivision_locally_nilpotent
    (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (smallSmoothSingularRelativeComplex (M := M) I U).X n) :
    ∃ k : ℕ, ((ChainLocalNilpotence.iterate
      (smallSmoothSingularRelativeSubdivision I U) k).f n) x = 0 := by
  let π := smallSmoothSingularRelativeProjection (M := M) I U
  let S := smoothSingularSubdivision (M := M) I
  let T := smallSmoothSingularRelativeSubdivision (M := M) I U
  letI : Epi π := by
    dsimp only [π, smallSmoothSingularRelativeProjection]
    infer_instance
  letI : Epi (π.f n) := inferInstance
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (π.f n)).mp inferInstance x
  obtain ⟨k,z,hz⟩ := smoothSingularSubdivision_eventually_smallRange I U hcover n y
  refine ⟨k,?_⟩
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (ChainLocalNilpotence.iterate_naturality S T π
      (smallSmoothSingularRelativeSubdivision_fac I U) k)) y
  change ((ChainLocalNilpotence.iterate T k).f n) ((π.f n) y) =
    (π.f n) (((ChainLocalNilpotence.iterate S k).f n) y) at hnat
  have hs : ((ChainLocalNilpotence.iterate S k).f n) y =
      iteratedSmoothSingularSubdivision I n k y := by
    change ((ChainLocalNilpotence.iterate S k).f n).hom y = _
    rw [ChainLocalNilpotence.iterate_f_eq_linear_iterate]
    rfl
  have hi := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (smallSmoothSingularRelativeProjection_comp I U)) z
  change (π.f n) (((smallSmoothSingularChainInclusion I U).f n) z) = 0 at hi
  change ((ChainLocalNilpotence.iterate T k).f n) ((π.f n) y) = 0
  rw [hnat,hs,←hz]
  exact hi

end CodexAIGC.MixedHodge.SmoothSingular