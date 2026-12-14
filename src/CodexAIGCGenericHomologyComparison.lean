import CodexAIGCGenericCohomologyMaps

/-! The representative-defined cohomology map agrees with mathlib's canonical
homologyMap. This connects ordinary quasi-isomorphisms to Hodge cohomology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex.Map
open CategoryTheory
variable {K : Type v} [Field K] {C D : WeightedCochainComplex.{u} K}

def shortComplexCohomologyMapData (f : Map C D) (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} K) (ComplexShape.up ℤ)
        (n-1) n (n+1)).map f.chainMap)
      (C.complex.sc' (n-1) n (n+1)).moduleCatLeftHomologyData
      (D.complex.sc' (n-1) n (n+1)).moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (f.cochainCyclesLinear n)
  φH := ModuleCat.ofHom (f.quotientCohomologyLinear n)
  commi := by
    apply ModuleCat.hom_ext
    exact f.cochainCyclesLinear_subtype n
  commf' := by
    apply ModuleCat.hom_ext
    exact f.cochainCyclesLinear_incoming n
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

theorem shortComplex_homologyMap_eq (f : Map C D) (n : ℤ) :
    ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} K) (ComplexShape.up ℤ)
        (n-1) n (n+1)).map f.chainMap)=
      (C.complex.sc' (n-1) n (n+1)).moduleCatHomologyIso.hom ≫
        ModuleCat.ofHom (f.quotientCohomologyLinear n) ≫
          (D.complex.sc' (n-1) n (n+1)).moduleCatHomologyIso.inv :=
  (f.shortComplexCohomologyMapData n).homologyMap_eq

theorem cohomologyLinear_eq_homologyMap (f : Map C D) (n : ℤ) :
    f.cohomologyLinear n=(HomologicalComplex.homologyMap f.chainMap n).hom := by
  have hn := (HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} K) (ComplexShape.up ℤ)
    (n-1) n (n+1) (by simp) (by simp)).hom.naturality f.chainMap
  change HomologicalComplex.homologyMap f.chainMap n ≫
    (D.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom=
    (C.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).hom ≫
      ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} K) (ComplexShape.up ℤ)
          (n-1) n (n+1)).map f.chainMap) at hn
  rw [f.shortComplex_homologyMap_eq n] at hn
  have he := congrArg
    (fun t => t ≫ (D.complex.homologyIsoSc' (n-1) n (n+1) (by simp) (by simp)).inv) hn
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at he
  apply ModuleCat.hom_ext_iff.mp
  change ModuleCat.ofHom (f.cohomologyLinear n)=HomologicalComplex.homologyMap f.chainMap n
  rw [he]
  rfl

end CodexAIGC.MixedHodge.WeightedCochainComplex.Map

