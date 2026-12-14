import CodexAIGCSmoothHomotopySimplexExtensions
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! A genuine smooth real-parameter map induces a native simplicial homotopy.
Neighborhood extensions establish smoothness; the underlying simplices and
all naturality equations depend only on the continuous simplex. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Opposite MonoidalCategory Simplicial
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)

def smoothHomotopySlice (h : M × ℝ → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (a : SimplexCategoryᵒᵖ) (σ : (smoothSingularSet (M := M) I).obj a)
    (φ : (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj a) :
    (smoothSingularSet (M := N) J).obj a :=
  (σ.2.choose.homotopySlice h hh (SSet.stdSimplex.objEquiv φ).toOrderHom).smoothSimplex

theorem smoothHomotopySlice_value (h : M × ℝ → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (a : SimplexCategoryᵒᵖ) (σ : (smoothSingularSet (M := M) I).obj a)
    (φ : (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj a)
    (x : stdSimplex ℝ (Fin (a.unop.len+1))) :
    (TopCat.toSSetObjEquiv (TopCat.of N) a)
      (smoothHomotopySlice I J h hh a σ φ).1 x =
      h ((TopCat.toSSetObjEquiv (TopCat.of M) a) σ.1 x,
        simplexTimeMap (SSet.stdSimplex.objEquiv φ).toOrderHom x) := by
  change h (σ.2.choose.continuousSimplex I x, simplexTimeMap (SSet.stdSimplex.objEquiv φ).toOrderHom x) = _
  have hs := congrArg (TopCat.toSSetObjEquiv (TopCat.of M) a) σ.2.choose_spec
  exact congrArg (fun q => h (q x, simplexTimeMap (SSet.stdSimplex.objEquiv φ).toOrderHom x)) hs

def smoothHomotopyMap (h : M × ℝ → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h) :
    smoothSingularSet (M := M) I ⊗ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶
      smoothSingularSet (M := N) J where
  app a := ↾fun p => smoothHomotopySlice I J h hh a p.1 p.2
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv (TopCat.of N) b).injective
    ext x
    change (TopCat.toSSetObjEquiv (TopCat.of N) b)
      (smoothHomotopySlice I J h hh b
        ((smoothSingularSet I).map f p.1)
        ((SSet.stdSimplex.obj (SimplexCategory.mk 1)).map f p.2)).1 x =
      (TopCat.toSSetObjEquiv (TopCat.of N) b)
        ((TopCat.toSSet.obj (TopCat.of N)).map f
          (smoothHomotopySlice I J h hh a p.1 p.2).1) x
    have hn := TopCat.toSSetObjEquiv_naturality_apply f.unop
      (smoothHomotopySlice I J h hh a p.1 p.2).1 x
    simp only [Opposite.op_unop, Quiver.Hom.op_unop] at hn
    rw [smoothHomotopySlice_value, hn, smoothHomotopySlice_value]
    change h ((TopCat.toSSetObjEquiv (TopCat.of M) b)
      ((TopCat.toSSet.obj (TopCat.of M)).map f p.1.1) x, _) = _
    have hm := TopCat.toSSetObjEquiv_naturality_apply f.unop p.1.1 x
    simp only [Opposite.op_unop, Quiver.Hom.op_unop] at hm
    rw [hm]
    congr 1
    apply Prod.ext
    · rfl
    exact simplexTimeMap_comp f.unop (SSet.stdSimplex.objEquiv p.2).toOrderHom x

def smoothSingularHomotopy (h : M × ℝ → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (f g : M → N) (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (hzero : ∀ x, h (x,0) = f x) (hone : ∀ x, h (x,1) = g x) :
    SSet.Homotopy (smoothSingularMap I J f hf) (smoothSingularMap I J g hg) where
  h := smoothHomotopyMap I J h hh
  h₀ := by
    ext a σ
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv (TopCat.of N) a).injective
    ext x
    change (TopCat.toSSetObjEquiv (TopCat.of N) a)
      (smoothHomotopySlice I J h hh a σ _).1 x = _
    rw [smoothHomotopySlice_value]
    change h ((TopCat.toSSetObjEquiv (TopCat.of M) a) σ.1 x,
      simplexTimeMap (fun _ => (0 : Fin 2)) x) = f _
    rw [simplexTimeMap_zero, hzero]
    rfl
  h₁ := by
    ext a σ
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv (TopCat.of N) a).injective
    ext x
    change (TopCat.toSSetObjEquiv (TopCat.of N) a)
      (smoothHomotopySlice I J h hh a σ _).1 x = _
    rw [smoothHomotopySlice_value]
    change h ((TopCat.toSSetObjEquiv (TopCat.of M) a) σ.1 x,
      simplexTimeMap (fun _ => (1 : Fin 2)) x) = g _
    rw [simplexTimeMap_one, hone]
    rfl
  rel := by ext a x; exact x.1.2.elim

def smoothSingularChainHomotopy (h : M × ℝ → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (f g : M → N) (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (hzero : ∀ x, h (x,0) = f x) (hone : ∀ x, h (x,1) = g x) :
    _root_.Homotopy
      (SSet.chainComplexMap (smoothSingularMap I J f hf) (ModuleCat.of ℝ ℝ))
      (SSet.chainComplexMap (smoothSingularMap I J g hg) (ModuleCat.of ℝ ℝ)) :=
  (smoothSingularHomotopy I J h hh f g hf hg hzero hone).chainComplexMap
    (ModuleCat.of ℝ ℝ)

end CodexAIGC.MixedHodge.SmoothSingular



