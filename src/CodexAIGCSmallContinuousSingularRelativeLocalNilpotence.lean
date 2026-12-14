import CodexAIGCChainAndLinearIterates
import CodexAIGCContinuousSubdivisionEventuallySmall
import CodexAIGCSmallContinuousSingularRelativeSubdivision
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! The actual quotient subdivision is locally nilpotent: a lift of a
quotient chain eventually becomes an actual cover-small chain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

lemma smallContinuousSingularRelativeSubdivision_locally_nilpotent
    (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (smallContinuousSingularRelativeComplex (M := M) U).X n) :
    ∃ k : ℕ, ((ChainLocalNilpotence.iterate
      (smallContinuousSingularRelativeSubdivision U) k).f n) x = 0 := by
  let π := smallContinuousSingularRelativeProjection (M := M) U
  let S := continuousSingularSubdivision (M := M)
  let T := smallContinuousSingularRelativeSubdivision (M := M) U
  letI : Epi π := by
    dsimp only [π, smallContinuousSingularRelativeProjection]
    infer_instance
  letI : Epi (π.f n) := inferInstance
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (π.f n)).mp inferInstance x
  obtain ⟨k,z,hz⟩ := continuousSingularSubdivision_eventually_smallRange U hcover n y
  refine ⟨k,?_⟩
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (ChainLocalNilpotence.iterate_naturality S T π
      (smallContinuousSingularRelativeSubdivision_fac U) k)) y
  change ((ChainLocalNilpotence.iterate T k).f n) ((π.f n) y) =
    (π.f n) (((ChainLocalNilpotence.iterate S k).f n) y) at hnat
  have hs : ((ChainLocalNilpotence.iterate S k).f n) y =
      iteratedContinuousSingularSubdivision n k y := by
    change ((ChainLocalNilpotence.iterate S k).f n).hom y = _
    rw [ChainLocalNilpotence.iterate_f_eq_linear_iterate]
    rfl
  have hi := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (smallContinuousSingularRelativeProjection_comp U)) z
  change (π.f n) (((smallContinuousSingularChainInclusion U).f n) z) = 0 at hi
  change ((ChainLocalNilpotence.iterate T k).f n) ((π.f n) y) = 0
  rw [hnat,hs,←hz]
  exact hi

end CodexAIGC.MixedHodge.ContinuousSingular


