import CodexAIGCComplexOpenPoincare
import CodexAIGCSheafifiedLocalExactness
import CodexAIGCManifoldComplexDeRhamPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace CodexAIGC.ComplexSmoothPresheafResolution
open CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def presheaf (p : ℕ) : (Opens (TopCat.of M))ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj U := ModuleCat.of ℂ (SmoothComplexForm (M := U.unop) I p)
  map f := ModuleCat.ofHom (complexPullbackLinear I I p
    (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop)))
  map_id := by
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact complexPullback_id I a
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact complexPullback_comp I I I
      (Opens.inclusion (leOfHom g.unop)) (contMDiff_inclusion (leOfHom g.unop))
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop)) a

def differential (p : ℕ) : presheaf (M := M) I p ⟶ presheaf I (p+1) where
  app U := ModuleCat.ofHom (complexExteriorDerivativeLinear (M := U.unop) I p)
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    exact complexExteriorDerivativeLinear_comp_pullbackLinear I I p
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop))

theorem differential_squared (p : ℕ) :
    differential (M := M) I p ≫ differential I (p+1) = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact complexExteriorDerivative_squared I a

def positiveLift (n : ℕ) : presheaf (M := M) I n ⟶ kernel (differential I (n+1)) :=
  kernel.lift (differential I (n+1)) (differential I n) (differential_squared I n)

instance positiveLift_locallySurjective [FiniteDimensional ℝ E] (n : ℕ) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of M))
      (positiveLift (M := M) I n) where
  imageSieve_mem {U} a := by
    intro x hx
    let d := differential (M := M) I (n+1)
    let inc := kernel.ι d
    let alpha : SmoothComplexForm (M := U) I (n+1) := inc.app (op U) a
    have hc : complexExteriorDerivative I alpha = 0 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition d) (op U)) a
      exact h
    obtain ⟨V,hxV,hVU,b,hb⟩ := ComplexOpenPoincare.locally_exact I U x hx n alpha hc
    refine ⟨V,homOfLE hVU,?_,hxV⟩
    refine ⟨b,?_⟩
    have hinj := (ModuleCat.mono_iff_injective (inc.app (op V))).mp inferInstance
    apply hinj
    have hfac := ConcreteCategory.congr_hom
      (NatTrans.congr_app (kernel.lift_ι d (differential I n) (differential_squared I n)) (op V)) b
    have hnat := ConcreteCategory.congr_hom (inc.naturality (homOfLE hVU).op) a
    change inc.app (op V) ((kernel d).map (homOfLE hVU).op a) =
      complexPullback I I (Opens.inclusion hVU) (contMDiff_inclusion hVU) alpha at hnat
    change inc.app (op V) ((positiveLift I n).app (op V) b) = complexExteriorDerivative I b at hfac
    rw [hfac,hnat]
    exact hb

local instance sheafify_zeroMorphisms :
    (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).PreservesZeroMorphisms := by
  letI : (SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).Additive :=
    SheafifiedLocalExactness.additive ℂ (TopCat.of M)
  infer_instance

theorem sheafified_positive_exact [FiniteDimensional ℝ E] (n : ℕ) :
    (ShortComplex.mk
      ((SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (differential I n))
      ((SheafifiedLocalExactness.sheafify ℂ (TopCat.of M)).map (differential I (n+1))) (by
        rw [← CategoryTheory.Functor.map_comp, differential_squared,
          CategoryTheory.Functor.map_zero])).Exact := by
  letI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of M))
      (kernel.lift (differential I (n+1)) (differential I n) (differential_squared I n)) :=
    positiveLift_locallySurjective I n
  exact SheafifiedLocalExactness.exact_of_local_preimages ℂ (TopCat.of M)
    (differential I n) (differential I (n+1)) (differential_squared I n)

end CodexAIGC.ComplexSmoothPresheafResolution
