import CodexAIGCNativeSimplicialChainSupport
import CodexAIGCSmallSmoothSingularChains

/-! The native inclusion of small chains has exactly the support span of
cover-small generators as its actual linear range. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeSimplicialChainSupport

lemma chainMap_range_eq_support_range (R : Type) [CommRing R]
    {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    LinearMap.range ((SSet.chainComplexMap f (ModuleCat.of R R)).f n).hom =
      chainSupport R Y n (Set.range (f.app _)) := by
  have hg (σ : X _⦋n⦌) :
      ((SSet.chainComplexMap f (ModuleCat.of R R)).f n).hom (generator R X n σ) =
        generator R Y n (f.app _ σ) := by
    exact ConcreteCategory.congr_hom
      (SSet.ι_chainComplexMap_f X Y f (ModuleCat.of R R) σ) (1 : R)
  rw [← Submodule.map_top, ← chainSupport_univ R X n]
  change (Submodule.span R (generator R X n '' Set.univ)).map _ = _
  rw [Submodule.map_span]
  unfold chainSupport
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨σ, _, rfl⟩, rfl⟩
    exact ⟨f.app _ σ, ⟨σ,rfl⟩, (hg σ).symm⟩
  · rintro ⟨τ, ⟨σ,rfl⟩, rfl⟩
    exact ⟨generator R X n σ, ⟨σ,Set.mem_univ _,rfl⟩, hg σ⟩

end CodexAIGC.MixedHodge.NativeSimplicialChainSupport
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSimplicialChainSupport
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M)

def smallChainSupport (n : ℕ) :
    Submodule ℝ ((smoothSingularChainComplex (M := M) I).X n) :=
  chainSupport ℝ (smoothSingularSet (M := M) I) n
    {σ | IsCoverSmall I U (op (SimplexCategory.mk n)) σ}

lemma smallChainSupport_eq_range (n : ℕ) :
    smallChainSupport (M := M) I U n =
      LinearMap.range ((smallSmoothSingularChainInclusion (M := M) I U).f n).hom := by
  rw [smallSmoothSingularChainInclusion, chainMap_range_eq_support_range]
  unfold smallChainSupport
  congr 1
  ext σ
  constructor
  · intro hσ
    exact ⟨⟨σ,hσ⟩,rfl⟩
  · rintro ⟨τ,rfl⟩
    exact τ.2

end CodexAIGC.MixedHodge.SmoothSingular
