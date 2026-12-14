import CodexAIGCContinuousSingularCochainPresheaf
import CodexAIGCSimplicialCochainAssignments
import CodexAIGCRelativeOpenCoverLabels

/-! Actual continuous simplex lifting into an open subset and actual
generator formulas for continuous cochain restriction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

abbrev continuousNativeSet (M : Type) [TopologicalSpace M] := TopCat.toSSet.obj (TopCat.of M)
abbrev continuousNativeChains (M : Type) [TopologicalSpace M] :=
  (continuousNativeSet M).chainComplex (ModuleCat.of ℝ ℝ)

def openContinuousSingularMap (f : M → N) (hf : Continuous f) :
    continuousNativeSet M ⟶ continuousNativeSet N :=
  TopCat.toSSet.map (TopCat.ofHom ⟨f,hf⟩)

def openContinuousChainMap (f : M → N) (hf : Continuous f) :
    continuousNativeChains M ⟶ continuousNativeChains N :=
  (continuousChainFunctor ℝ).map (TopCat.ofHom ⟨f,hf⟩)

def openContinuousCochainPullback (f : M → N) (hf : Continuous f) :=
  NativeSingularCochains.dualChainMap (openContinuousChainMap f hf)

lemma openContinuousChainMap_generator (f : M → N) (hf : Continuous f)
    (n : ℕ) (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) :
    ((openContinuousChainMap f hf).f n).hom
      (simplexGenerator (continuousNativeSet M) n σ) =
    simplexGenerator (continuousNativeSet N) n
      ((openContinuousSingularMap f hf).app _ σ) := by
  have h := congrArg
    (fun u : ModuleCat.of ℝ ℝ ⟶ (continuousNativeChains N).X n => u.hom 1)
    (SSet.ι_chainComplexMap_f (continuousNativeSet M) (continuousNativeSet N)
      (openContinuousSingularMap f hf) (ModuleCat.of ℝ ℝ) σ)
  simpa only [simplexGenerator, ModuleCat.hom_comp, LinearMap.comp_apply] using! h

lemma openContinuousCochainPullback_comp (f : M → N) (hf : Continuous f)
    (g : N → P) (hg : Continuous g) :
    openContinuousCochainPullback (g ∘ f) (hg.comp hf) =
      openContinuousCochainPullback g hg ≫ openContinuousCochainPullback f hf := by
  change dualChainMap ((continuousChainFunctor ℝ).map
    (TopCat.ofHom ⟨f,hf⟩ ≫ TopCat.ofHom ⟨g,hg⟩)) = _
  rw [(continuousChainFunctor ℝ).map_comp, dualChainMap_comp]
  rfl

def continuousSimplexVertex {n : ℕ}
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n))) (i : Fin (n+1)) : M :=
  TopCat.toSSetObjEquiv (TopCat.of M) _ σ (stdSimplex.vertex i)

def continuousSimplexOpenLift (U : Opens M) {n : ℕ}
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n)))
    (h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M) _ σ x ∈ U) :
    (continuousNativeSet U).obj (op (SimplexCategory.mk n)) :=
  (TopCat.toSSetObjEquiv (TopCat.of U) _).symm
    ⟨fun x => ⟨TopCat.toSSetObjEquiv (TopCat.of M) _ σ x, h x⟩,
      (TopCat.toSSetObjEquiv (TopCat.of M) _ σ).continuous.subtype_mk _⟩

lemma continuousSimplexOpenLift_inclusion (U : Opens M) {n : ℕ}
    (σ : (continuousNativeSet M).obj (op (SimplexCategory.mk n)))
    (h : ∀ x, TopCat.toSSetObjEquiv (TopCat.of M) _ σ x ∈ U) :
    (openContinuousSingularMap (Subtype.val : U → M) continuous_subtype_val).app _
      (continuousSimplexOpenLift U σ h) = σ := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) _).injective
  ext x
  rfl

lemma continuousOpenInclusion_injective (U : Opens M) (n : ℕ) :
    Function.Injective ((openContinuousSingularMap (Subtype.val : U → M)
      continuous_subtype_val).app (op (SimplexCategory.mk n))) := by
  intro σ τ h
  apply (TopCat.toSSetObjEquiv (TopCat.of U) _).injective
  ext x
  exact congrArg (fun z => TopCat.toSSetObjEquiv (TopCat.of M) _ z x) h

end CodexAIGC.MixedHodge.ContinuousSingular
