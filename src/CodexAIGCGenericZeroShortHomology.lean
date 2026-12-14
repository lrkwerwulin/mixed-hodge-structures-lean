import CodexAIGCGenericZeroPageRecursion
import CodexAIGCModuleShortHomologyClasses

/-! Prepared and unverified: actual homology of a zero-arrow short complex
is its middle module, naturally for genuine short-complex maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.ModuleShortHomologyClasses
open CategoryTheory
variable {K : Type*} [Field K] {T U : ShortComplex (ModuleCat K)}

theorem toCycles_eq_zero_of_f_eq_zero (T : ShortComplex (ModuleCat K))
    (hf : T.f.hom = 0) : T.moduleCatToCycles = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change T.f.hom x = 0
  rw [hf,LinearMap.zero_apply]

def zeroShortQuotientEquiv (T : ShortComplex (ModuleCat K))
    (hf : T.f.hom = 0) (hg : T.g.hom = 0) :
    T.moduleCatLeftHomologyData.H ≃ₗ[K] T.X₂ :=
  GenericZeroPage.cohomologyEquiv T.g.hom T.moduleCatToCycles hg
    (toCycles_eq_zero_of_f_eq_zero T hf)

def zeroShortHomologyEquiv (T : ShortComplex (ModuleCat K))
    (hf : T.f.hom = 0) (hg : T.g.hom = 0) : T.homology ≃ₗ[K] T.X₂ :=
  T.moduleCatHomologyIso.toLinearEquiv.trans (zeroShortQuotientEquiv T hf hg)

theorem zeroShortHomologyEquiv_projection (T : ShortComplex (ModuleCat K))
    (hf : T.f.hom = 0) (hg : T.g.hom = 0)
    (x : T.moduleCatLeftHomologyData.K) :
    zeroShortHomologyEquiv T hf hg
      ((T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom x) =
        T.moduleCatLeftHomologyData.i.hom x := by
  change GenericZeroPage.cohomologyEquiv T.g.hom T.moduleCatToCycles hg
    (toCycles_eq_zero_of_f_eq_zero T hf)
      (T.moduleCatHomologyIso.toLinearEquiv
        (T.moduleCatHomologyIso.toLinearEquiv.symm (T.moduleCatLeftHomologyData.π.hom x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (GenericZeroPage.cohomologyEquiv_projection
    T.g.hom T.moduleCatToCycles hg (toCycles_eq_zero_of_f_eq_zero T hf)) x

theorem zeroShortHomologyEquiv_natural (φ : T ⟶ U)
    (hfT : T.f.hom = 0) (hgT : T.g.hom = 0)
    (hfU : U.f.hom = 0) (hgU : U.g.hom = 0) :
    (zeroShortHomologyEquiv U hfU hgU).toLinearMap.comp
      (ShortComplex.homologyMap φ).hom =
    φ.τ₂.hom.comp (zeroShortHomologyEquiv T hfT hgT).toLinearMap := by
  apply LinearMap.ext
  intro y
  have hs : Function.Surjective
      (T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom := by
    exact T.moduleCatHomologyIso.toLinearEquiv.symm.surjective.comp
      (LinearMap.range T.moduleCatToCycles).mkQ_surjective
  obtain ⟨x,rfl⟩ := hs y
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (projection_homologyMap φ)) x
  change (ShortComplex.homologyMap φ).hom
    ((T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom x) =
    (U.moduleCatLeftHomologyData.π ≫ U.moduleCatHomologyIso.inv).hom (cyclesLinear φ x) at h
  change zeroShortHomologyEquiv U hfU hgU
    ((ShortComplex.homologyMap φ).hom
      ((T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom x)) = _
  change zeroShortHomologyEquiv U hfU hgU
    ((ShortComplex.homologyMap φ).hom
      ((T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom x)) =
      φ.τ₂.hom (zeroShortHomologyEquiv T hfT hgT
        ((T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom x))
  rw [h,zeroShortHomologyEquiv_projection,zeroShortHomologyEquiv_projection]
  rfl

end CodexAIGC.MixedHodge.ModuleShortHomologyClasses
