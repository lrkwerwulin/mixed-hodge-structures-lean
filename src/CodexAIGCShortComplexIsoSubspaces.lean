import CodexAIGCModuleShortHomologyClasses

/-! Prepared and unverified: actual induced cohomology subspaces along a
short-complex isomorphism. Only its genuine middle-component subspace image
is supplied; cycle and homology compatibility are proved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.ModuleShortHomologyClasses
open CategoryTheory
variable {K : Type*} [Field K] {T U : ShortComplex (ModuleCat K)}

def cyclesEquiv (b : T ≅ U) :
    T.moduleCatLeftHomologyData.K ≃ₗ[K] U.moduleCatLeftHomologyData.K :=
  (T.moduleCatLeftHomologyData.cyclesIso.symm ≪≫ ShortComplex.cyclesMapIso b ≪≫
    U.moduleCatLeftHomologyData.cyclesIso).toLinearEquiv

theorem cyclesEquiv_toLinearMap (b : T ≅ U) :
    (cyclesEquiv b).toLinearMap = cyclesLinear b.hom := by
  have h := (homologyMapData b.hom).cyclesMap_comm
  have h' := congrArg (fun q => T.moduleCatLeftHomologyData.cyclesIso.inv ≫ q) h
  simp only [Iso.inv_hom_id_assoc] at h'
  exact congrArg ModuleCat.Hom.hom h'

theorem cyclesEquiv_embedding (b : T ≅ U)
    (x : T.moduleCatLeftHomologyData.K) :
    U.moduleCatLeftHomologyData.i.hom (cyclesEquiv b x) =
      b.hom.τ₂.hom (T.moduleCatLeftHomologyData.i.hom x) := by
  have h := LinearMap.congr_fun (cyclesEquiv_toLinearMap b) x
  exact congrArg Subtype.val h

theorem cyclesEquiv_subspace (b : T ≅ U) (P : Submodule K T.X₂)
    (Q : Submodule K U.X₂) (hP : P.map b.hom.τ₂.hom = Q) :
    (P.comap T.moduleCatLeftHomologyData.i.hom).map (cyclesEquiv b).toLinearMap =
      Q.comap U.moduleCatLeftHomologyData.i.hom := by
  letI : IsIso b.hom := inferInstance
  let e := (asIso b.hom.τ₂).toLinearEquiv
  rw [Submodule.map_equiv_eq_comap_symm,← hP]
  change _ = (P.map e.toLinearMap).comap U.moduleCatLeftHomologyData.i.hom
  rw [Submodule.map_equiv_eq_comap_symm]
  ext y
  change T.moduleCatLeftHomologyData.i.hom ((cyclesEquiv b).symm y) ∈ P ↔
    e.symm (U.moduleCatLeftHomologyData.i.hom y) ∈ P
  have h : e.symm (U.moduleCatLeftHomologyData.i.hom y) =
      T.moduleCatLeftHomologyData.i.hom ((cyclesEquiv b).symm y) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    have hv := cyclesEquiv_embedding b ((cyclesEquiv b).symm y)
    rw [LinearEquiv.apply_symm_apply] at hv
    exact hv
  rw [h]

theorem homologyMap_subspace (b : T ≅ U) (P : Submodule K T.X₂)
    (Q : Submodule K U.X₂) (hP : P.map b.hom.τ₂.hom = Q) :
    ((P.comap T.moduleCatLeftHomologyData.i.hom).map
      (T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom).map
        (ShortComplex.homologyMap b.hom).hom =
    (Q.comap U.moduleCatLeftHomologyData.i.hom).map
      (U.moduleCatLeftHomologyData.π ≫ U.moduleCatHomologyIso.inv).hom := by
  have hq : (ShortComplex.homologyMap b.hom).hom.comp
      (T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv).hom =
    (U.moduleCatLeftHomologyData.π ≫ U.moduleCatHomologyIso.inv).hom.comp
      (cyclesEquiv b).toLinearMap := by
    rw [cyclesEquiv_toLinearMap]
    exact congrArg ModuleCat.Hom.hom (projection_homologyMap b.hom)
  rw [← Submodule.map_comp]
  have hm := congrArg (fun q => (P.comap T.moduleCatLeftHomologyData.i.hom).map q) hq
  exact hm.trans (by rw [Submodule.map_comp,cyclesEquiv_subspace b P Q hP])

end CodexAIGC.MixedHodge.ModuleShortHomologyClasses