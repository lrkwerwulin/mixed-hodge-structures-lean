import CodexAIGCOpenTimeHomotopySimplexExtensions
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! An open-time-domain smooth map induces a native simplicial homotopy.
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

def openTimeRawValue (D : TopologicalSpace.Opens (M × ℝ))
    (fallback : M → N) (h : D → N) (p : M × ℝ) : N := by
  classical
  exact if hp : p ∈ D then h ⟨p,hp⟩ else fallback p.1

omit [TopologicalSpace N] in
theorem openTimeRawValue_of_mem (D : TopologicalSpace.Opens (M × ℝ))
    (fallback : M → N) (h : D → N) (p : M × ℝ) (hp : p ∈ D) :
    openTimeRawValue D fallback h p = h ⟨p,hp⟩ := by
  simp only [openTimeRawValue, dif_pos hp]

def openTimeSmoothHomotopySlice (D : TopologicalSpace.Opens (M × ℝ))
    (hD : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → (x,t) ∈ D)
    (_fallback : M → N) (h : D → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (a : SimplexCategoryᵒᵖ) (σ : (smoothSingularSet (M := M) I).obj a)
    (φ : (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj a) :
    (smoothSingularSet (M := N) J).obj a :=
  (σ.2.choose.openTimeSlice D hD h hh (SSet.stdSimplex.objEquiv φ).toOrderHom).smoothSimplex

theorem openTimeSmoothHomotopySlice_value (D : TopologicalSpace.Opens (M × ℝ))
    (hD : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → (x,t) ∈ D)
    (fallback : M → N) (h : D → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (a : SimplexCategoryᵒᵖ) (σ : (smoothSingularSet (M := M) I).obj a)
    (φ : (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj a)
    (x : stdSimplex ℝ (Fin (a.unop.len+1))) :
    (TopCat.toSSetObjEquiv (TopCat.of N) a)
      (openTimeSmoothHomotopySlice I J D hD fallback h hh a σ φ).1 x =
      openTimeRawValue D fallback h ((TopCat.toSSetObjEquiv (TopCat.of M) a) σ.1 x,
        simplexTimeMap (SSet.stdSimplex.objEquiv φ).toOrderHom x) := by
  change h ⟨(σ.2.choose.continuousSimplex I x,
    simplexTimeMap (SSet.stdSimplex.objEquiv φ).toOrderHom x),_⟩ = _
  rw [← openTimeRawValue_of_mem D fallback h _
    (hD _ _ (simplexTimeMap_mem_Icc _ x))]
  have hs := congrArg (TopCat.toSSetObjEquiv (TopCat.of M) a) σ.2.choose_spec
  exact congrArg (fun q => openTimeRawValue D fallback h (q x, simplexTimeMap (SSet.stdSimplex.objEquiv φ).toOrderHom x)) hs

def openTimeSmoothHomotopyMap (D : TopologicalSpace.Opens (M × ℝ))
    (hD : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → (x,t) ∈ D)
    (fallback : M → N) (h : D → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h) :
    smoothSingularSet (M := M) I ⊗ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶
      smoothSingularSet (M := N) J where
  app a := ↾fun p => openTimeSmoothHomotopySlice I J D hD fallback h hh a p.1 p.2
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv (TopCat.of N) b).injective
    ext x
    change (TopCat.toSSetObjEquiv (TopCat.of N) b)
      (openTimeSmoothHomotopySlice I J D hD fallback h hh b
        ((smoothSingularSet I).map f p.1)
        ((SSet.stdSimplex.obj (SimplexCategory.mk 1)).map f p.2)).1 x =
      (TopCat.toSSetObjEquiv (TopCat.of N) b)
        ((TopCat.toSSet.obj (TopCat.of N)).map f
          (openTimeSmoothHomotopySlice I J D hD fallback h hh a p.1 p.2).1) x
    have hn := TopCat.toSSetObjEquiv_naturality_apply f.unop
      (openTimeSmoothHomotopySlice I J D hD fallback h hh a p.1 p.2).1 x
    simp only [Opposite.op_unop, Quiver.Hom.op_unop] at hn
    rw [openTimeSmoothHomotopySlice_value, hn, openTimeSmoothHomotopySlice_value]
    change openTimeRawValue D fallback h ((TopCat.toSSetObjEquiv (TopCat.of M) b)
      ((TopCat.toSSet.obj (TopCat.of M)).map f p.1.1) x, _) = _
    have hm := TopCat.toSSetObjEquiv_naturality_apply f.unop p.1.1 x
    simp only [Opposite.op_unop, Quiver.Hom.op_unop] at hm
    rw [hm]
    congr 1
    apply Prod.ext
    · rfl
    exact simplexTimeMap_comp f.unop (SSet.stdSimplex.objEquiv p.2).toOrderHom x

def openTimeSmoothSingularHomotopy (D : TopologicalSpace.Opens (M × ℝ))
    (hD : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → (x,t) ∈ D)
    (fallback : M → N) (h : D → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (f g : M → N) (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (hzero : ∀ x, openTimeRawValue D fallback h (x,0) = f x)
    (hone : ∀ x, openTimeRawValue D fallback h (x,1) = g x) :
    SSet.Homotopy (smoothSingularMap I J f hf) (smoothSingularMap I J g hg) where
  h := openTimeSmoothHomotopyMap I J D hD fallback h hh
  h₀ := by
    ext a σ
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv (TopCat.of N) a).injective
    ext x
    change (TopCat.toSSetObjEquiv (TopCat.of N) a)
      (openTimeSmoothHomotopySlice I J D hD fallback h hh a σ _).1 x = _
    rw [openTimeSmoothHomotopySlice_value]
    change openTimeRawValue D fallback h ((TopCat.toSSetObjEquiv (TopCat.of M) a) σ.1 x,
      simplexTimeMap (fun _ => (0 : Fin 2)) x) = f _
    rw [simplexTimeMap_zero, hzero]
    rfl
  h₁ := by
    ext a σ
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv (TopCat.of N) a).injective
    ext x
    change (TopCat.toSSetObjEquiv (TopCat.of N) a)
      (openTimeSmoothHomotopySlice I J D hD fallback h hh a σ _).1 x = _
    rw [openTimeSmoothHomotopySlice_value]
    change openTimeRawValue D fallback h ((TopCat.toSSetObjEquiv (TopCat.of M) a) σ.1 x,
      simplexTimeMap (fun _ => (1 : Fin 2)) x) = g _
    rw [simplexTimeMap_one, hone]
    rfl
  rel := by ext a x; exact x.1.2.elim

def openTimeSmoothSingularChainHomotopy (D : TopologicalSpace.Opens (M × ℝ))
    (hD : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → (x,t) ∈ D)
    (fallback : M → N) (h : D → N)
    (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (f g : M → N) (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (hzero : ∀ x, openTimeRawValue D fallback h (x,0) = f x)
    (hone : ∀ x, openTimeRawValue D fallback h (x,1) = g x) :
    _root_.Homotopy
      (SSet.chainComplexMap (smoothSingularMap I J f hf) (ModuleCat.of ℝ ℝ))
      (SSet.chainComplexMap (smoothSingularMap I J g hg) (ModuleCat.of ℝ ℝ)) :=
  (openTimeSmoothSingularHomotopy I J D hD fallback h hh f g hf hg hzero hone).chainComplexMap
    (ModuleCat.of ℝ ℝ)

end CodexAIGC.MixedHodge.SmoothSingular





